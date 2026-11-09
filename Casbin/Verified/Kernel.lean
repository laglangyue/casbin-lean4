import Std

namespace Casbin.Verified

inductive Mode where
  | acl
  | rbac
  deriving Repr, BEq, DecidableEq

structure Request where
  subject : String
  resource : String
  action : String
  domain : Option String := none
  deriving Repr, BEq, DecidableEq

def Request.toValues (request : Request) : List String :=
  match request.domain with
  | none => [request.subject, request.resource, request.action]
  | some domain => [request.subject, domain, request.resource, request.action]

structure Permission where
  subject : String
  resource : String
  action : String
  domain : Option String := none
  deriving Repr, BEq, DecidableEq

def Permission.toValues (p : Permission) : List String :=
  match p.domain with
  | none => [p.subject, p.resource, p.action]
  | some domain => [p.subject, domain, p.resource, p.action]

structure RoleLink where
  source : String
  target : String
  domain : Option String := none
  deriving Repr, BEq, DecidableEq

def domainLinks (links : List RoleLink) (domain : Option String) : List RoleLink :=
  links.filter (fun link => link.domain == domain)

/-- One breadth-first expansion. Deduplication bounds the frontier even in cyclic graphs. -/
def advance (links : List RoleLink) (known : List String) : List String :=
  (known ++ (links.filter (fun link => known.contains link.source)).map RoleLink.target).eraseDups

/-- All subjects reachable in at most `depth` edges, including the subject itself. -/
def reachable (links : List RoleLink) (subject : String) : Nat → List String
  | 0 => [subject]
  | depth + 1 => advance links (reachable links subject depth)

def hasLink (links : List RoleLink) (domain : Option String) (source target : String)
    (depth : Nat) : Bool :=
  (reachable (domainLinks links domain) source depth).contains target

structure Result where
  allow : Bool
  matched : Option Permission
  deriving Repr, BEq

structure Engine where
  mode : Mode
  permissions : List Permission
  links : List RoleLink := []
  maxHierarchyDepth : Nat := 10

def Engine.subjects (engine : Engine) (request : Request) : List String :=
  match engine.mode with
  | .acl => [request.subject]
  | .rbac => reachable (domainLinks engine.links request.domain) request.subject engine.maxHierarchyDepth

def Engine.candidates (engine : Engine) (request : Request) : List Permission :=
  engine.permissions.filter (fun permission => permission.domain == request.domain)

def permissionMatches (subjects : List String) (request : Request) (permission : Permission) : Bool :=
  permission.resource == request.resource && permission.action == request.action &&
    subjects.contains permission.subject

/-- Default-deny, allow-only authorization. The explanation is the first matching input policy. -/
def Engine.decide (engine : Engine) (request : Request) : Result :=
  let matched := (engine.candidates request).find? (permissionMatches (engine.subjects request) request)
  ⟨matched.isSome, matched⟩

end Casbin.Verified
