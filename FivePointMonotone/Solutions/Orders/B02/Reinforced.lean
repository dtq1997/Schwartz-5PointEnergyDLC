import FivePointMonotone.Solutions.Orders.B02.PackedCases

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

/-- Include every value of the optional quadratic parameter, in
particular zero, which still introduces the slack coordinate. -/
def selected (ws : Array Witness) :=
  ws.toList.filter fun w => w.model.three && w.model.geometry && w.model.strong.isSome

def Part (ws : Array Witness) (n : ℕ) : Prop :=
  (selected ws).length = n ∧
  ∀ w ∈ selected ws, w.claims.size = 1 ∧ PositiveResidual w

lemma passes {ws : Array Witness} {n : ℕ} (h : Part ws n)
    (w : Witness) (hw : w ∈ ws.toList) (ht : w.model.three = true)
    (hg : w.model.geometry = true) (q : ℕ) (hq : w.model.strong = some q) :
    PositiveResidual w :=
  (h.2 w (List.mem_filter.mpr ⟨hw,by simp [ht,hg,hq]⟩)).2

end FivePointMonotone.Solutions.Orders.Batches.Reinforced
