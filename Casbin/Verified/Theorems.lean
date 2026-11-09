import Casbin.Verified.Kernel

namespace Casbin.Verified

/-- A declarative derivation using at most the given number of recorded role edges. -/
inductive RolePath (links : List RoleLink) (source : String) : Nat → String → Prop where
  | origin : RolePath links source 0 source
  | carry {depth target} : RolePath links source depth target → RolePath links source (depth + 1) target
  | step {depth} (link : RoleLink) : link ∈ links → RolePath links source depth link.source →
      RolePath links source (depth + 1) link.target

theorem mem_advance (links : List RoleLink) (known : List String) (target : String) :
    target ∈ advance links known ↔ target ∈ known ∨
      ∃ link ∈ links, link.source ∈ known ∧ link.target = target := by
  simp [advance, and_assoc, and_comm]

theorem reachable_iff_path (links : List RoleLink) (source target : String) (depth : Nat) :
    target ∈ reachable links source depth ↔ RolePath links source depth target := by
  induction depth generalizing target with
  | zero =>
    constructor
    · intro h
      have eq : target = source := by simpa [reachable] using h
      subst target
      exact .origin
    · intro h
      cases h
      simp [reachable]
  | succ depth ih =>
    rw [reachable, mem_advance]
    constructor
    · intro h
      rcases h with h | ⟨link, member, previous, eq⟩
      · exact .carry ((ih target).mp h)
      · subst target
        exact .step link member ((ih link.source).mp previous)
    · intro h
      cases h with
      | carry previous => exact Or.inl ((ih target).mpr previous)
      | step link member previous =>
        exact Or.inr ⟨link, member, (ih link.source).mpr previous, rfl⟩

theorem hasLink_iff_path (links : List RoleLink) (domain : Option String)
    (source target : String) (depth : Nat) :
    hasLink links domain source target depth = true ↔
      RolePath (domainLinks links domain) source depth target := by
  simp [hasLink, reachable_iff_path]

def Authorizes (engine : Engine) (request : Request) (permission : Permission) : Prop :=
  permission.domain = request.domain ∧ permission.resource = request.resource ∧
    permission.action = request.action ∧ permission.subject ∈ engine.subjects request

theorem allow_iff_matching_permission (engine : Engine) (request : Request) :
    (engine.decide request).allow = true ↔
      ∃ permission ∈ engine.permissions, Authorizes engine request permission := by
  simp [Engine.decide, Engine.candidates, permissionMatches, Authorizes, and_assoc]

theorem acl_allow_iff (engine : Engine) (request : Request) (mode : engine.mode = .acl) :
    (engine.decide request).allow = true ↔ ∃ permission ∈ engine.permissions,
      permission.subject = request.subject ∧ permission.resource = request.resource ∧
      permission.action = request.action ∧ permission.domain = request.domain := by
  rw [allow_iff_matching_permission]
  simp [Authorizes, Engine.subjects, mode, and_assoc, and_comm, and_left_comm]

theorem rbac_allow_iff (engine : Engine) (request : Request) (mode : engine.mode = .rbac) :
    (engine.decide request).allow = true ↔ ∃ permission ∈ engine.permissions,
      permission.domain = request.domain ∧ permission.resource = request.resource ∧
      permission.action = request.action ∧
      RolePath (domainLinks engine.links request.domain) request.subject engine.maxHierarchyDepth permission.subject := by
  rw [allow_iff_matching_permission]
  simp [Authorizes, Engine.subjects, mode, reachable_iff_path]

theorem deny_without_matching_permission (engine : Engine) (request : Request)
    (missing : ¬ ∃ permission ∈ engine.permissions, Authorizes engine request permission) :
    (engine.decide request).allow = false := by
  have h := allow_iff_matching_permission engine request
  cases result : (engine.decide request).allow
  · rfl
  · exact False.elim (missing (h.mp result))

theorem empty_policy_denies (mode : Mode) (links : List RoleLink) (depth : Nat) (request : Request) :
    ({ mode := mode, permissions := [], links := links, maxHierarchyDepth := depth } : Engine).decide request =
      ⟨false, none⟩ := by
  simp [Engine.decide, Engine.candidates]

theorem explanation_is_matching_policy (engine : Engine) (request : Request) (permission : Permission)
    (found : (engine.decide request).matched = some permission) :
    permission ∈ engine.permissions ∧ Authorizes engine request permission := by
  have member := List.mem_of_find?_eq_some found
  have matched := List.find?_some found
  simpa [Engine.candidates, permissionMatches, Authorizes, and_assoc] using And.intro member matched

theorem foreign_role_no_effect (engine : Engine) (request : Request) (link : RoleLink)
    (foreign : link.domain ≠ request.domain) :
    ({ engine with links := link :: engine.links }).decide request = engine.decide request := by
  simp [Engine.decide, Engine.candidates, Engine.subjects, domainLinks, foreign]

theorem foreign_permission_no_effect (engine : Engine) (request : Request) (permission : Permission)
    (foreign : permission.domain ≠ request.domain) :
    ({ engine with permissions := permission :: engine.permissions }).decide request = engine.decide request := by
  simp [Engine.decide, Engine.candidates, Engine.subjects, foreign]

theorem domain_noninterference (left right : Engine) (request : Request)
    (mode : left.mode = right.mode) (depth : left.maxHierarchyDepth = right.maxHierarchyDepth)
    (permissions : left.candidates request = right.candidates request)
    (roles : domainLinks left.links request.domain = domainLinks right.links request.domain) :
    left.decide request = right.decide request := by
  simp only [Engine.decide, Engine.subjects, mode, depth, permissions, roles]

/-- Keeping fewer permissions cannot create a new allowance. -/
theorem permissions_subset_no_escalation (engine : Engine) (permissions : List Permission)
    (subset : ∀ permission ∈ permissions, permission ∈ engine.permissions) (request : Request) :
    (({ engine with permissions := permissions }).decide request).allow = true →
      (engine.decide request).allow = true := by
  rw [allow_iff_matching_permission, allow_iff_matching_permission]
  rintro ⟨permission, member, authorized⟩
  exact ⟨permission, subset permission member, authorized⟩

theorem domainLinks_membership (links : List RoleLink) (domain : Option String) (link : RoleLink) :
    link ∈ domainLinks links domain ↔ link ∈ links ∧ link.domain = domain := by
  simp [domainLinks]

theorem RolePath.extend {links : List RoleLink} {source target : String} {depth : Nat}
    (path : RolePath links source depth target) (extra : Nat) :
    RolePath links source (depth + extra) target := by
  induction extra with
  | zero => exact path
  | succ extra ih => exact .carry ih

theorem RolePath.weaken {left right : List RoleLink} {source target : String} {depth : Nat}
    (path : RolePath left source depth target) (subset : ∀ link ∈ left, link ∈ right) :
    RolePath right source depth target := by
  induction path with
  | origin => exact .origin
  | carry _ ih => exact .carry ih
  | step link member _ ih => exact .step link (subset link member) ih

theorem hasLink_depth_monotone (links : List RoleLink) (domain : Option String)
    (source target : String) (depth extra : Nat) (found : hasLink links domain source target depth = true) :
    hasLink links domain source target (depth + extra) = true := by
  rw [hasLink_iff_path] at found ⊢
  exact found.extend extra

theorem roles_subset_no_escalation (engine : Engine) (links : List RoleLink)
    (subset : ∀ link ∈ links, link ∈ engine.links) (request : Request) :
    (({ engine with links := links }).decide request).allow = true →
      (engine.decide request).allow = true := by
  cases mode : engine.mode with
  | acl =>
    simp only [Engine.decide, Engine.subjects, mode, Engine.candidates]
    exact id
  | rbac =>
    rw [← mode]
    rw [rbac_allow_iff ({ engine with links := links }) request mode,
      rbac_allow_iff engine request mode]
    rintro ⟨permission, member, domain, resource, action, path⟩
    refine ⟨permission, member, domain, resource, action, path.weaken ?_⟩
    intro link member
    rw [domainLinks_membership] at member ⊢
    exact ⟨subset link member.1, member.2⟩

theorem rbac_depth_monotone (engine : Engine) (request : Request) (extra : Nat)
    (mode : engine.mode = .rbac) (allowed : (engine.decide request).allow = true) :
    (({ engine with maxHierarchyDepth := engine.maxHierarchyDepth + extra }).decide request).allow = true := by
  rw [rbac_allow_iff engine request mode] at allowed
  rw [rbac_allow_iff ({ engine with maxHierarchyDepth := engine.maxHierarchyDepth + extra }) request mode]
  rcases allowed with ⟨permission, member, domain, resource, action, path⟩
  exact ⟨permission, member, domain, resource, action, path.extend extra⟩

end Casbin.Verified
