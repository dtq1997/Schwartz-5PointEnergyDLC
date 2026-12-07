import FivePointMonotone.Solutions.Main.M3.Lookup
import FivePointMonotone.Solutions.Orders.B02.Ordinary.FreeChecks

namespace FivePointMonotone.Solutions.Main.Prefixes
open OrderCertificate FivePointMonotone.Main FivePointMonotone.Solutions.Orders
open Orders.Batches

/-- The 37 models can be used on new eligible orders. A hit in either
orientation gives an actual accepting witness for the original order. -/
theorem from_prefixes (q : RankOrder) (hq : eligible q = true)
    (hit : covered tables q = true) : Certificate q :=
  lookup Ordinary.freeOnCuts q hq hit

/-- In particular all 11,311 hits have certificates, independently of
the checked claims attached to any other witness in the input. -/
theorem certificates :
    (candidateList.filter (covered tables)).length = 11311 ∧
    ∀ q ∈ candidateList.filter (covered tables), Certificate q := by
  refine ⟨reusable,?_⟩
  intro q hq
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hq
  exact from_prefixes q ((b01.2.2 q).mpr mem) hit

/-- Gram comparison and the lookup reduce the high-degree question
to 2,770 orders. Certificates for these need not come from the input. -/
theorem reduce_to_survivors :
    (candidateList.filter (leftOver tables)).length = 2770 ∧
    (Remaining → HighMinimumReduction) :=
  ⟨remainder,reduce Ordinary.freeOnCuts⟩

end FivePointMonotone.Solutions.Main.Prefixes
