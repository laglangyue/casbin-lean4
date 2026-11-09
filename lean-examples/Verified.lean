import Casbin

open Casbin

-- No matching permission means denial for every engine and every request.
example (engine : Verified.Engine) (request : Verified.Request)
    (missing : ¬ ∃ permission ∈ engine.permissions, Verified.Authorizes engine request permission) :
    (engine.decide request).allow = false := by
  exact Verified.deny_without_matching_permission engine request missing

def main : IO Unit := do
  let strict ← Verified.Enforcer.fromFiles "examples/rbac_model.conf" "examples/rbac_policy.csv"
  for request in [["alice", "data2", "write"], ["bob", "data2", "read"]] do
    match strict.enforceEx request with
    | .ok decision => IO.println s!"{request}: {repr decision}"
    | .error error => throw (IO.userError error)
