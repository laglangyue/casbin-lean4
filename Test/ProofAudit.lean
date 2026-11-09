import Casbin.Verified
import Lean

open Lean Elab Command

-- Audit transitive dependencies, including generated helper theorems in the verified namespace.
run_cmd do
  let environment ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in environment.constants.toList do
    let verified := (`Casbin.Verified).isPrefixOf (privateToUserName name)
    if verified && info.isAxiom then
      throwError "verified namespace declares an unproved axiom {name}"
    if verified && info.isTheorem then
      let axioms ← collectAxioms name
      for dependency in axioms do
        unless allowed.contains dependency do
          throwError "{name} depends on forbidden axiom {dependency}"
      count := count + 1
  if count == 0 then throwError "no verified theorems found"
  logInfo m!"PASS proof audit: {count} theorems; only standard Lean axioms allowed"
