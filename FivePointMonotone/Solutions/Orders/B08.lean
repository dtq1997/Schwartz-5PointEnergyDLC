import FivePointMonotone.Solutions.Foundation.F5
import FivePointMonotone.Solutions.Orders.B08.Program

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone.Geometry FivePointMonotone.Foundation
open FivePointMonotone.OrderCertificate FivePointMonotone.Solutions.Geometry

namespace Triple

/-- The pointwise form only needs the contact estimate at the configuration
being lifted. The weak order need not have passed either neighbor filter. -/
theorem feasible {f : ℝ → ℝ} {X : Config} {q : RankOrder} {m : Model} {c : ℕ → ℝ}
    (L : Lift f X q m) (hf : SeriesData f c) (hp : PositiveAtLeast 7 c)
    (hm : OutsideMinimum f X) (hc : ContactBound X (1/5)) :
    ∃ y, Feasible (threeSystem m) q y := by
  have B := bounds_of hf hp hm hc
  obtain ⟨δ,hδ,room⟩ := L.margin B
  have hs : StrictAnalytic f := by
    obtain ⟨n,hn,h⟩ := hp
    exact Foundation.f2.strictness _ _ hf ⟨n,by omega,h⟩
  rw [program]
  refine ⟨L.point δ,L.supported δ hδ,?_,?_⟩
  · have eqs := L.columns_ok δ (L.kernel δ)
    change validRows (fun r => rowValue r (L.point δ) = 0) (equations m)
    unfold equations
    cases h : m.fixed with
    | none => exact eqs
    | some rs =>
      dsimp only
      rw [← L.fixed rs h]
      exact L.neighbors_ok hm.1.1 (Bisect.stationary hs hm).2 δ (L.faces_ok hm.1.1.1 δ eqs)
  · have base : L.inequalities δ (if m.geometry then weakRows m.allowed (distances m.allowed)
        else #[]) := by
      split
      · exact L.weakRows_ok B δ (L.distances_ok δ (L.raw_ok hf hp hm B))
      · simp [Lift.inequalities,validRows]
    change L.inequalities δ (restrictions m)
    unfold restrictions
    cases h : m.strong with
    | none => exact base
    | some a => exact L.quadRows_ok hm.1.1.1 δ a (L.strongRows_ok room h base)

/-- Restricted to the outside minima where the lift is used. -/
def OutsideContact : Prop :=
  ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X → ContactBound X (1/5)

end Triple

open Triple in
theorem b08_of (contact : OutsideContact) : ThreeFactorLift := by
  intro f X q c hf hp hm d hr u m ha hs _
  obtain ⟨L⟩ := makeLift d hr u ha hs
  exact feasible L hf hp hm (contact f c X hf hp hm)

theorem b08_from_bounds (h5 : ContactBounds) (h4 : FifthMomentBound) (h13 : SixthMomentBound) :
    ThreeFactorLift :=
  b08_of fun f c X hf hp hm =>
    h5.stronger h4 h13 f c X hf hp hm.1.1 (hm.1.2 tbp Foundation.f1.tbpValid)

/-- The local large-edge theorem supplies the strict contact margin
directly, without calling any global sharp moment theorem. -/
theorem b08 : ThreeFactorLift := by
  apply b08_of
  intro f c X hf hp hm i j hij
  obtain ⟨n,hn,hn'⟩ := hp
  have he := hm.1.2 tbp Foundation.f1.tbpValid
  exact (Foundation.ContactProof.local_contact hf ⟨n,by omega,hn'⟩ hm.1.1 he i j hij).trans
    (by norm_num)

end FivePointMonotone.Solutions.Orders
