import Casbin.Verified.Enforcer
import Casbin.Verified.Theorems

namespace Casbin.Verified

theorem decodeRequest_roundtrip (request : Request) :
    decodeRequest request.domain.isSome request.toValues = .ok request := by
  cases request with
  | mk subject resource action domain =>
    cases domain <;> rfl

/-- The public string API executes the same function as the kernel theorems. -/
theorem enforceEx_eq_kernel (enforcer : Enforcer) (values : List String) (request : Request)
    (decoded : decodeRequest enforcer.withDomains values = .ok request) :
    enforcer.enforceEx values = .ok (enforcer.engine.decide request).toDecision := by
  unfold Enforcer.enforceEx
  rw [decoded]
  rfl

theorem enforce_eq_kernel (enforcer : Enforcer) (values : List String) (request : Request)
    (decoded : decodeRequest enforcer.withDomains values = .ok request) :
    enforcer.enforce values = .ok (enforcer.engine.decide request).allow := by
  rw [Enforcer.enforce, enforceEx_eq_kernel enforcer values request decoded]
  rfl

theorem enforce_allow_iff (enforcer : Enforcer) (request : Request)
    (domainShape : enforcer.withDomains = request.domain.isSome) :
    enforcer.enforce request.toValues = .ok true ↔
      ∃ permission ∈ enforcer.engine.permissions, Authorizes enforcer.engine request permission := by
  have decoded : decodeRequest enforcer.withDomains request.toValues = .ok request := by
    rw [domainShape]
    exact decodeRequest_roundtrip request
  rw [enforce_eq_kernel enforcer request.toValues request decoded]
  simpa using allow_iff_matching_permission enforcer.engine request

theorem enforce_rejects_invalid_request (enforcer : Enforcer) (values : List String) (error : String)
    (invalid : decodeRequest enforcer.withDomains values = .error error) :
    enforcer.enforceEx values = .error error := by
  unfold Enforcer.enforceEx
  rw [invalid]
  rfl

end Casbin.Verified
