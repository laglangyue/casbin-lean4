import Casbin

namespace Casbin.VerifiedTests

private def unwrap (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def expectError (label : String) (result : Except String α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: expected verified mode to reject input")

private def aclModel := "[request_definition]\nr = sub, obj, act\n[policy_definition]\np = sub, obj, act\n" ++
  "[policy_effect]\ne = some(where (p.eft == allow))\n" ++
  "[matchers]\nm = r.sub == p.sub && r.obj == p.obj && r.act == p.act\n"

private def rbacModel := aclModel.replace "[policy_effect]" "[role_definition]\ng = _, _\n[policy_effect]" |>.replace
  "r.sub == p.sub" "g(r.sub, p.sub)"

private def domainModel (rbac : Bool) :=
  (if rbac then rbacModel else aclModel).replace "sub, obj, act" "sub, dom, obj, act" |>.replace
    "g = _, _" "g = _, _, _" |>.replace "g(r.sub, p.sub)" "g(r.sub, p.sub, r.dom)" |>.replace
    "&& r.obj" "&& r.dom == p.dom && r.obj"

private def decisions : IO Unit := do
  let acl ← unwrap (Verified.Enforcer.fromText aclModel "p, alice, report, read\np, alice, report, read\n")
  assertEq "verified ACL allow/explanation" (← unwrap (acl.enforceEx ["alice", "report", "read"]))
    ⟨true, ["alice", "report", "read"]⟩
  assertEq "verified ACL deny" (← unwrap (acl.enforce ["alice", "report", "write"])) false
  assertEq "verified duplicate policies" acl.engine.permissions.length 1
  let empty ← unwrap (Verified.Enforcer.fromText aclModel "")
  assertEq "verified empty policy and empty values" (← unwrap (empty.enforceEx ["", "", ""])) ⟨false, []⟩
  let emptyFields ← unwrap (Verified.Enforcer.fromText aclModel "p, \"\", \"\", \"\"\n")
  assertEq "verified explicit empty-valued permission" (← unwrap (emptyFields.enforce ["", "", ""])) true
  let escaped ← unwrap (Verified.Enforcer.fromText aclModel "p, \"a,\"\"b\", \" data \" , read\n")
  assertEq "verified CSV preserved" (← unwrap (escaped.enforceEx ["a,\"b", " data ", "read"]))
    ⟨true, ["a,\"b", " data ", "read"]⟩
  let roles ← unwrap (Enforcer.fromText rbacModel "p, admin, report, read\ng, alice, reader\ng, reader, admin\ng, admin, reader\n")
  let depth0 ← unwrap (Verified.Enforcer.ofEnforcer { roles with maxHierarchyDepth := 0 })
  let depth1 ← unwrap (Verified.Enforcer.ofEnforcer { roles with maxHierarchyDepth := 1 })
  let depth2 ← unwrap (Verified.Enforcer.ofEnforcer { roles with maxHierarchyDepth := 2 })
  assertEq "verified role reflexivity at depth zero" (← unwrap (depth0.enforce ["admin", "report", "read"])) true
  assertEq "verified no traversal at depth zero" (← unwrap (depth0.enforce ["alice", "report", "read"])) false
  assertEq "verified one edge is insufficient" (← unwrap (depth1.enforce ["alice", "report", "read"])) false
  assertEq "verified transitive role" (← unwrap (depth2.enforce ["alice", "report", "read"])) true
  assertEq "verified cycles do not create missing roles" (← unwrap (depth2.enforce ["bob", "report", "read"])) false
  let ordered ← unwrap (Verified.Enforcer.fromText rbacModel "p, reader, report, read\np, alice, report, read\ng, alice, reader\n")
  assertEq "verified first matching explanation" (← unwrap (ordered.enforceEx ["alice", "report", "read"]))
    ⟨true, ["reader", "report", "read"]⟩
  for rbac in [false, true] do
    let policy := "p, admin, tenant1, report, read\np, admin, tenant2, report, write\n" ++
      if rbac then "g, alice, admin, tenant1\ng, bob, admin, tenant2\ng, alice, admin, tenant*\n" else ""
    let domains ← unwrap (Verified.Enforcer.fromText (domainModel rbac) policy)
    let subject := if rbac then "alice" else "admin"
    assertEq "verified domain allow" (← unwrap (domains.enforce [subject, "tenant1", "report", "read"])) true
    assertEq "verified domain separation" (← unwrap (domains.enforce [subject, "tenant2", "report", "read"])) false
    assertEq "verified foreign domain role separation" (← unwrap (domains.enforce [subject, "tenant2", "report", "write"])) (!rbac)
    assertEq "verified domain permission separation" (← unwrap (domains.enforce [subject, "tenant1", "report", "write"])) false
    assertEq "verified wildcard is a literal domain" (← unwrap (domains.enforce [subject, "tenant3", "report", "read"])) false
    expectError "verified domain request arity" (domains.enforce [subject, "report", "read"])
  let mixedDomains ← unwrap (Verified.Enforcer.fromText (domainModel true)
    "p, admin, tenant1, report, read\ng, alice, reader, tenant1\ng, reader, admin, tenant2\n")
  assertEq "verified cannot join paths across domains" (← unwrap (mixedDomains.enforce ["alice", "tenant1", "report", "read"])) false
  expectError "verified request arity" (acl.enforce ["alice"])
  expectError "verified excess request fields" (acl.enforce ["alice", "tenant1", "report", "read"])
  let (changed, _) ← unwrap (roles.addPolicy ["bob", "report", "read"])
  let refreshed ← unwrap (Verified.Enforcer.ofEnforcer changed)
  assertEq "verified policy snapshot immutable" (← unwrap (depth2.enforce ["bob", "report", "read"])) false
  assertEq "verified snapshot reload" (← unwrap (refreshed.enforce ["bob", "report", "read"])) true

private def rejectionBoundaries : IO Unit := do
  let source ← unwrap (Enforcer.fromText rbacModel "p, reader, report, read\ng, alice, reader\n")
  expectError "verified disabled enforcement" (Verified.Enforcer.ofEnforcer { source with enabled := false })
  expectError "verified JSON decoding" (Verified.Enforcer.ofEnforcer { source with acceptJsonRequest := true })
  expectError "verified custom string function" (Verified.Enforcer.ofEnforcer
    { source with functions := [("always", fun _ => .ok true)] })
  expectError "verified custom value function" (Verified.Enforcer.ofEnforcer
    { source with valueFunctions := [("always", fun _ => .ok (.boolean true))] })
  expectError "verified custom effect" (Verified.Enforcer.ofEnforcer
    { source with effector := some (fun _ _ => .ok ⟨true, []⟩) })
  expectError "verified role wildcard callback" (Verified.Enforcer.ofEnforcer
    { source with roleMatchers := [("g", fun _ _ => .ok true)] })
  expectError "verified domain wildcard callback" (Verified.Enforcer.ofEnforcer
    { source with domainMatchers := [("g", fun _ _ => .ok true)] })
  expectError "verified custom role manager" (Verified.Enforcer.ofEnforcer { source with
    roleManagers := [("g", {
      hasLink := fun _ _ _ _ => .ok true
      getRoles := fun _ _ _ => .ok []
      getUsers := fun _ _ _ => .ok []
    })] })
  expectError "verified conditional role" (Verified.Enforcer.ofEnforcer { source with
    conditions := [{
      ptype := "g"
      source := "alice"
      target := "reader"
      domain := none
      fn := fun _ _ => .ok true
    }] })
  expectError "verified field override" (Verified.Enforcer.ofEnforcer { source with fieldIndices := [("p", "priority", 0)] })
  expectError "verified separate role snapshot" (Verified.Enforcer.ofEnforcer { source with roleSnapshot := some [] })
  expectError "verified extra role values" (Verified.Enforcer.fromText rbacModel "g, alice, reader, extra\n")
  expectError "verified malformed policy" (Verified.Enforcer.fromText aclModel "p, alice, report\n")
  expectError "verified manually malformed snapshot" (Verified.Enforcer.ofEnforcer
    { source with rules := [⟨"p", ["alice"]⟩] })
  expectError "verified unknown type in snapshot" (Verified.Enforcer.ofEnforcer
    { source with rules := [⟨"p2", ["alice", "report", "read"]⟩] })
  expectError "verified wildcard matcher" (Verified.Enforcer.fromText
    (aclModel.replace "r.obj == p.obj" "keyMatch(r.obj, p.obj)") "")
  expectError "verified automatic wildcard domains" (Verified.Enforcer.fromText
    ((domainModel true).replace "r.dom == p.dom" "keyMatch(r.dom, p.dom)") "")
  expectError "verified root bypass" (Verified.Enforcer.fromText
    (aclModel.replace "r.act == p.act" "r.act == p.act || r.sub == 'root'") "")
  expectError "verified deny effect" (Verified.Enforcer.fromText
    (aclModel.replace "some(where (p.eft == allow))" "!some(where (p.eft == deny))") "")
  expectError "verified explicit effects" (Verified.Enforcer.fromText
    (aclModel.replace "p = sub, obj, act" "p = sub, obj, act, eft") "")
  expectError "verified conditional declaration" (Verified.Enforcer.fromText
    (rbacModel.replace "g = _, _" "g = _, _, (_, _)") "")
  expectError "verified constraints" (Verified.Enforcer.fromText
    (rbacModel ++ "[constraint_definition]\nc = sod('admin', 'reader')\n") "")
  expectError "verified named definitions" (Verified.Enforcer.fromText
    (aclModel.replace "p = sub, obj, act" "p = sub, obj, act\np2 = sub, obj, act") "")
  expectError "verified alternate field order" (Verified.Enforcer.fromText
    (aclModel.replace "sub, obj, act" "act, obj, sub") "")

/-- Exhaust all directed graphs on three names, including self edges and cycles. -/
private def graphConformance : IO Unit := do
  let names := ["alice", "reader", "admin"]
  let edges := names.flatMap fun source => names.map fun target => (source, target)
  let mut comparisons := 0
  for mask in [:512] do
    let rules := (edges.zipIdx).filterMap fun ((source, target), bit) =>
      if mask / (2 ^ bit) % 2 == 1 then some (Rule.mk "g" [source, target]) else none
    for depth in [:4] do
      let general ← unwrap (Enforcer.fromText rbacModel
        (serializePolicy (rules ++ [⟨"p", ["admin", "report", "read"]⟩])))
      let general := { general with maxHierarchyDepth := depth }
      let strict ← unwrap (Verified.Enforcer.ofEnforcer general)
      for source in names do
        for target in names do
          assertEq "verified exhaustive role traversal"
            (Verified.hasLink strict.engine.links none source target depth)
            (← unwrap (general.hasLink source target))
          comparisons := comparisons + 1
        for action in ["read", "write"] do
          assertEq "verified exhaustive decision/explanation" (← unwrap (strict.enforceEx [source, "report", action]))
            (← unwrap (general.enforceEx [source, "report", action]))
          comparisons := comparisons + 1
  IO.println s!"PASS verified graph conformance: 512 graphs, depths 0-3, {comparisons} comparisons"

def run : IO Unit := do
  decisions
  rejectionBoundaries
  graphConformance
  IO.println "PASS verified API and rejection boundaries"

end Casbin.VerifiedTests
