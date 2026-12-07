import FivePointMonotone.Solutions.Orders.B02.Ordinary
import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

/-- Counts and the exact restriction of ThreeFactorResiduals to a single
registered batch. Multipliers and claims always come from the same witness. -/
def Part (ws : Array Witness) (n k : ℕ) : Prop :=
  let triples := ws.toList.filter fun w => w.model.three
  triples.length = n ∧ (triples.map fun w => w.claims.size).sum = k ∧
    ∀ w ∈ ws.toList, w.model.three = true → PositiveResidual w

theorem join {ws : Array Witness} {n k a b c d e f g : ℕ}
    (plain : Fast.Part ws a b)
    (free : Ordinary.Part false ws c d)
    (fixed : Ordinary.Part true ws e f)
    (strong : Reinforced.Part ws g)
    (count : (ws.toList.filter fun w => w.model.three).length = n)
    (size : ((ws.toList.filter fun w => w.model.three).map fun w => w.claims.size).sum = k) :
    Part ws n k := by
  refine ⟨count,size,?_⟩
  intro w hw ht
  cases hg : w.model.geometry with
  | false => exact plain.2.2 w (List.mem_filter.mpr ⟨hw,by simp [ht,hg]⟩)
  | true =>
    cases hs : w.model.strong with
    | some q => exact Reinforced.passes strong w hw ht hg q hs
    | none =>
      cases hf : w.model.fixed.isSome with
      | true => exact Ordinary.passes fixed w hw ht hg hs hf
      | false => exact Ordinary.passes free w hw ht hg hs hf

end FivePointMonotone.Solutions.Orders.Batches.Packets
