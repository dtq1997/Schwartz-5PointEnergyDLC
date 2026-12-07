import FivePointMonotone.Solutions.Orders.B02.PackedCases

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

/- Split the geometric triples without a slack variable by whether the
rank order is prescribed. Filter the original arrays before counting. -/
def selected (fixed : Bool) (ws : Array Witness) : List Witness :=
  ws.toList.filter fun w =>
    w.model.three && w.model.geometry && w.model.strong.isNone && w.model.fixed.isSome == fixed

def Part (fixed : Bool) (ws : Array Witness) (n k : ℕ) : Prop :=
  (selected fixed ws).length = n ∧
  ((selected fixed ws).map fun w => w.claims.size).sum = k ∧
  ∀ w ∈ selected fixed ws, PositiveResidual w

theorem passes {fixed : Bool} {ws : Array Witness} {n k : ℕ} (h : Part fixed ws n k)
    (w : Witness) (hw : w ∈ ws.toList) (ht : w.model.three = true)
    (hg : w.model.geometry = true) (hs : w.model.strong = none)
    (hf : w.model.fixed.isSome = fixed) : PositiveResidual w :=
  h.2.2 w (List.mem_filter.mpr ⟨hw,by simp [ht,hg,hs,hf]⟩)

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
