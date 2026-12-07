import FivePointMonotone.Solutions.Orders.B08.Distance
import FivePointMonotone.Solutions.Orders.B08.Quadratic

namespace FivePointMonotone.Solutions.Orders.Triple
open FivePointMonotone.OrderCertificate
noncomputable section

/-! ## Reassembling the executable system -/

section
def equations (m : Model) :=
  let ms := m.allowed
  let eqs := columns ms (kernelRows ms)
  match m.fixed with
  | none => eqs
  | some rs => nearRows ms rs (faceRows ms rs eqs)

def restrictions (m : Model) :=
  let ms := m.allowed
  let rs := if m.geometry then weakRows ms (distances ms) else #[]
  match m.strong with
  | none => rs
  | some a => quadRows ms a (strongRows ms rs)

set_option maxHeartbeats 1600000 in
/-- The executable loops in Rows.lean are exactly these folds. -/
theorem program (m : Model) : threeSystem m =
    ⟨slots m.allowed m.strong, equations m, restrictions m⟩ := by
  unfold equations restrictions slots kernelRows columns kernelTerm colTerm diagonal correction
    colMasks nearRows nearRow nearTerm coeff faceRows complement labels face
    weakRows distances choices combine decode encode quadRows quadRow tally weights useVector vectors
    strongRows capRows eachPair later compareRow withSlack addRow put blocks nested table scan proper
  cases hs : m.strong <;> try (rename_i a; by_cases hq : a > 0)
  all_goals cases hf : m.fixed <;> cases hg : m.geometry
  all_goals
    simp only [threeSystem, *, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel,
      Nat.sub_zero, ← List.range_eq_range', Array.forIn_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl,
      branch, pure_bind, Id.run_pure]
    rfl

end

end
end FivePointMonotone.Solutions.Orders.Triple
