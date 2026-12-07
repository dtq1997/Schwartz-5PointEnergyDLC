import FivePointMonotone.Solutions.Orders.B02.Packed
import FivePointMonotone.Verification.TaskAudit
namespace FivePointMonotone.Solutions.Orders.Batches.Bands
open FivePointMonotone.OrderCertificate Triple Planes
set_option Elab.async false

def LiveSpec : Prop := ∀ (e : Edge) (r : Row), live (shift e r) = live r
def MoveSpec : Prop := ∀ (ms : Array Mask) (idx : Find) (z : List ℤ) (e : Edge) (d : Mask),
  quadratic ms (Fast.insert idx) z e d = shift e (quadratic ms (Fast.insert idx) z 0 d)
def RowsSpec : Prop := ∀ (ms : Array Mask) (idx : Find) (q : ℕ) (a : List Row),
  rows ms idx q a = quadratics ms (Fast.insert idx) q a
def AllSpec : Prop := ∀ m : Model, restrictions m (directory m.allowed) = ineqs m (directory m.allowed)
def VisitSpec : Prop := ∀ (b : ℕ) (x : Witness), Packed.visit b x = Packed.reference b x
#audit_task live_shift : LiveSpec
#audit_task quadratic_shift : MoveSpec
#audit_task rows_eq : RowsSpec
#audit_task restrictions_eq : AllSpec
#audit_task Packed.visit_eq : VisitSpec
#print axioms Packed.visit_eq

-- Repeated columns may or may not cancel. The shift must preserve both outcomes.
example : live (shift 7 #[(0,1),(0,-1)]) = false := by decide +kernel
example : live (shift 7 #[(0,1),(0,-1),(10,3)]) = true := by decide +kernel

end FivePointMonotone.Solutions.Orders.Batches.Bands
