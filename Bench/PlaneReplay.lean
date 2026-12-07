import FivePointMonotone.Solutions.Orders.B02.Packed
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Orders.Batches.Planes
open Triple OrderCertificate

def Distances : Prop := ∀ (w : ℕ) (ms : Array Mask),
  Sparse.Related w (liftAll ms (hashed ms)) (distances ms)
def Equations : Prop := ∀ (w : ℕ) (m : Model), 0 ∈ m.allowed →
  Sparse.Related w (eqs m (directory m.allowed)) (equations m)
def Restrictions : Prop := ∀ (w : ℕ) (m : Model),
  Sparse.Related w (ineqs m (directory m.allowed)) (restrictions m)
def Arithmetic : Prop := ∀ {x : Witness} {js : List ℕ},
  width x.model ≤ 2^13 → arithmetic x js = true → Good x js
def Lift : Prop := ∀ {x : Witness} {js : List ℕ}, x.model.three = true →
  0 ∈ x.model.allowed → Good x js → Fast.part x js 0 x.claims.size = true → PositiveResidual x

#audit_task liftAll_ok : Distances
#audit_task eqs_ok : Equations
#audit_task ineqs_ok : Restrictions
#audit_task checked : Arithmetic
#audit_task positive : Lift
#print axioms positive

end FivePointMonotone.Solutions.Orders.Batches.Planes

namespace FivePointMonotone.Solutions.Orders.Batches
open OrderCertificate

set_option maxRecDepth 48000
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- At base 16, (-1,1) and (15,0) have the same encoding.
The first must fail the sign test and the second exceeds the allowed bound. -/
theorem borrow :
    Packed.encode 16 2 (fun i => if i = 0 then -1 else 1) =
      Packed.encode 16 2 (fun i => if i = 0 then 15 else 0) ∧
    Packed.clean 16 2 15 = false ∧
    Packed.clean 16 2 16 = true ∧
    Packed.clean 16 2 (-16) = false ∧
    Packed.clean 16 2 8 = false := by decide +kernel

/-- A large negative digit can hide a borrow if the bound is omitted. -/
theorem bound_necessary :
    Packed.encode 16 2 (fun i => if i = 0 then -16 else 1) = 0 ∧
      Packed.clean 16 2 0 = true := by decide +kernel

def TrustedPacking : Prop := ∀ {x : Witness} {js : List ℕ} {b : ℕ},
  Planes.width x.model ≤ 2^13 → Packed.test b x js = true → Planes.Good x js

#audit_task Packed.checked : TrustedPacking

theorem byTree : PositiveResidual batch14Witnesses[106]! := by
  apply Planes.positive (js := [80]) (by decide +kernel) (by decide +kernel)
  · exact Planes.checked (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem byDigits : PositiveResidual batch14Witnesses[106]! := by
  apply Planes.positive (js := [80]) (by decide +kernel) (by decide +kernel)
  · exact Packed.checked (b := 24) (by decide +kernel) (by decide +kernel)
  · decide +kernel

def Sample : Prop := PositiveResidual batch14Witnesses[106]!
#audit_task byTree : Sample
#audit_task byDigits : Sample
#print axioms byDigits

end FivePointMonotone.Solutions.Orders.Batches
