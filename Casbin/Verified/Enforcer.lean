import Casbin.Enforcer
import Casbin.Verified.Kernel

namespace Casbin.Verified

/-- The four supported model templates use only equality, optional `g`, and allow override. -/
structure Profile where
  mode : Mode
  withDomains : Bool
  deriving Repr, BEq

private def expectedFields (profile : Profile) : List String :=
  if profile.withDomains then ["sub", "dom", "obj", "act"] else ["sub", "obj", "act"]

private def expectedRoles (profile : Profile) : List Definition :=
  match profile.mode with
  | .acl => []
  | .rbac => [⟨"g", if profile.withDomains then ["_", "_", "_"] else ["_", "_"], 0⟩]

private def expectedMatcher (profile : Profile) : Expr :=
  let equal := fun field => Expr.eq (.variable ("r." ++ field)) (.variable ("p." ++ field))
  let subject := match profile.mode with
    | .acl => equal "sub"
    | .rbac => .call "g" ([.variable "r.sub", .variable "p.sub"] ++
        if profile.withDomains then [.variable "r.dom"] else [])
  let subject := if profile.withDomains then .and subject (equal "dom") else subject
  .and (.and subject (equal "obj")) (equal "act")

private def acceptsModel (profile : Profile) (model : Model) : Bool :=
  model.requests == [⟨"r", expectedFields profile, 0⟩] &&
  model.policies == [⟨"p", expectedFields profile, 0⟩] &&
  model.roles == expectedRoles profile &&
  model.effects == [("e", .allowOverride)] &&
  model.matchers == [("m", expectedMatcher profile)] && model.constraints.isEmpty

private def modelProfile (model : Model) : Except String Profile :=
  match ([⟨.acl, false⟩, ⟨.rbac, false⟩, ⟨.acl, true⟩, ⟨.rbac, true⟩] : List Profile).find?
      (fun profile => acceptsModel profile model) with
  | some profile => .ok profile
  | none => .error "verified mode requires a canonical exact-match ACL/RBAC model with allow override; see docs/formal-verification.md"

private def decodePermission (withDomains : Bool) (values : List String) : Except String Permission :=
  match withDomains, values with
  | false, [subject, resource, action] => .ok ⟨subject, resource, action, none⟩
  | true, [subject, domain, resource, action] => .ok ⟨subject, resource, action, some domain⟩
  | _, _ => .error "verified mode: incorrect permission field count"

private def decodeRole (withDomains : Bool) (values : List String) : Except String RoleLink :=
  match withDomains, values with
  | false, [source, target] => .ok ⟨source, target, none⟩
  | true, [source, target, domain] => .ok ⟨source, target, some domain⟩
  | _, _ => .error "verified mode: incorrect role field count (conditional parameters are unsupported)"

def decodeRequest (withDomains : Bool) (values : List String) : Except String Request :=
  match withDomains, values with
  | false, [subject, resource, action] => .ok ⟨subject, resource, action, none⟩
  | true, [subject, domain, resource, action] => .ok ⟨subject, resource, action, some domain⟩
  | _, _ => .error "verified mode: incorrect request field count"

def Result.toDecision (result : Result) : Casbin.Decision :=
  ⟨result.allow, (result.matched.map Permission.toValues).getD []⟩

/-- An immutable, validated snapshot whose decisions run the proved kernel. -/
structure Enforcer where
  engine : Engine
  withDomains : Bool

/-- Conversion is deliberately conservative; dynamic configuration must never be silently ignored. -/
def Enforcer.ofEnforcer (source : Casbin.Enforcer) : Except String Enforcer := do
  if !source.enabled then throw "verified mode: disabled enforcement is unsupported"
  if source.acceptJsonRequest then throw "verified mode: JSON request decoding is unsupported"
  if !source.functions.isEmpty || !source.valueFunctions.isEmpty || source.effector.isSome ||
      !source.roleManagers.isEmpty || !source.roleMatchers.isEmpty || !source.domainMatchers.isEmpty then
    throw "verified mode: custom functions, effects, role managers and pattern matchers are unsupported"
  if !source.conditions.isEmpty then throw "verified mode: conditional roles are unsupported"
  if !source.fieldIndices.isEmpty || source.roleSnapshot.isSome then
    throw "verified mode: field overrides and separate role snapshots are unsupported"
  let profile ← modelProfile source.model
  let mut permissions := []
  let mut links := []
  for rule in source.rules do
    if rule.ptype == "p" then
      permissions := permissions ++ [← decodePermission profile.withDomains rule.values]
    else if rule.ptype == "g" && profile.mode == .rbac then
      links := links ++ [← decodeRole profile.withDomains rule.values]
    else throw s!"verified mode: unsupported policy type {rule.ptype}"
  return {
    engine := {
      mode := profile.mode
      permissions := permissions
      links := links
      maxHierarchyDepth := source.maxHierarchyDepth
    }
    withDomains := profile.withDomains
  }

def Enforcer.fromText (modelText policyText : String) : Except String Enforcer := do
  Enforcer.ofEnforcer (← Casbin.Enforcer.fromText modelText policyText)

def Enforcer.fromFiles (modelPath policyPath : System.FilePath) : IO Enforcer := do
  let model ← IO.FS.readFile modelPath
  let policy ← IO.FS.readFile policyPath
  match Enforcer.fromText model policy with
  | .ok enforcer => return enforcer
  | .error error => throw (IO.userError error)

def Enforcer.enforceEx (enforcer : Enforcer) (values : List String) : Except String Casbin.Decision := do
  let request ← decodeRequest enforcer.withDomains values
  return (enforcer.engine.decide request).toDecision

def Enforcer.enforce (enforcer : Enforcer) (values : List String) : Except String Bool :=
  (enforcer.enforceEx values).map Casbin.Decision.allow

end Casbin.Verified
