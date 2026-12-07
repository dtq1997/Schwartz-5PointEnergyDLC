import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.Solutions.Orders.Batches

open OrderCertificate

/-- The remaining arithmetic for one witness. Each claim may use a
different strictly positive coordinate of the same nonnegative residual. -/
def PositiveResidual (w : Witness) : Prop :=
  let s := buildSystem w.model
  ∃ r, replayResidual s.axes.size s.eqs s.ineqs w.multipliers = some r ∧
    (∀ z ∈ r.toList, 0 ≤ z) ∧
    ∀ p ∈ w.claims.toList, ∃ i < s.axes.size,
      0 < r[i]! ∧ axisActive (oriented p) (s.axes[i]!) = true

end FivePointMonotone.Solutions.Orders.Batches
