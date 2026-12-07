import FivePointMonotone.Solutions.Foundation.F3
import FivePointMonotone.Solutions.Foundation.F4
import FivePointMonotone.Solutions.Orders.Integration
import FivePointMonotone.Solutions.Orders.B07
import FivePointMonotone.Solutions.Main.M1
import FivePointMonotone.Solutions.Main.M2
import FivePointMonotone.Solutions.Main.M3.Integrated
import FivePointMonotone.Verification.TaskAudit

/- Apply the submitted proofs to the shared typed inputs. -/
namespace FivePointMonotone.Solutions.Joint
open FivePointMonotone.Foundation FivePointMonotone.Main FivePointMonotone.OrderCertificate
open FivePointMonotone.Solutions.Foundation FivePointMonotone.Solutions.Main
open FivePointMonotone.Solutions.Orders Batches

set_option Elab.async false

/-- After the fixed input migration, the high-degree theorem follows
from precisely the residuals requested in B02. -/
theorem high_of_table (h : ThreeFactorResiduals) : HighMinimumReduction :=
  m3_conditional b03 b04 (Integration.three_coverage h) b08

theorem halfline_of_table (h : ThreeFactorResiduals) : PositiveHalfLineClassification :=
  m2_of (high_of_table h)

def HighTable : Prop := ThreeFactorResiduals → HighMinimumReduction
def HalfTable : Prop := ThreeFactorResiduals → PositiveHalfLineClassification
#audit_task high_of_table : HighTable
#audit_task halfline_of_table : HalfTable
#print axioms high_of_table

theorem high_of_remaining (cov : Reduction.Remaining) : HighMinimumReduction :=
  m3_of_remaining cov

theorem halfline_of_remaining (cov : Reduction.Remaining) : PositiveHalfLineClassification :=
  m2_of (high_of_remaining cov)

/-- The original integer check, restricted to one claim of the witness.
The model and all signed multipliers are unchanged. -/
def single (w : Witness) (p : Claim) : Witness := {w with «claims» := #[p]}

def Needed : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, ∀ p ∈ w.claims.toList,
    Balance.ruledOut p.ranks = false → PositiveResidual (single w p)

private def Prepared (ws : Array Witness) : Prop :=
  ∀ w ∈ ws.toList, approvedModel w.model = true ∧
    ∀ p ∈ w.claims.toList, within w.model p = true

private lemma prepare {ws : Array Witness} {n k : ℕ} (h : Inventory ws n k)
    (d : InScope ws) : Prepared ws := by
  intro w hw
  have ok := List.all_eq_true.mp ((Array.all_toList).trans h.2.2) w hw
  exact ⟨(Bool.and_eq_true_iff.mp ok).1,d w hw⟩

private theorem prepared : ∀ ws ∈ batchParts, Prepared ws := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨prepare inventory01 scope01,
    prepare inventory02 scope02,
    prepare inventory03 scope03,
    prepare inventory04 scope04,
    prepare inventory05 scope05,
    prepare inventory06 scope06,
    prepare inventory07 scope07,
    prepare inventory08 scope08,
    prepare inventory09 scope09,
    prepare inventory10 scope10,
    prepare inventory11 scope11,
    prepare inventory12 scope12,
    prepare inventory13 scope13,
    prepare inventory14 scope14⟩

/-- A full replay implies the restricted condition, with exactly the same residual. -/
theorem restrict (h : Residuals) : Needed := by
  intro ws hs w hw p hp _
  obtain ⟨r,hr,hn,hp'⟩ := h ws hs w hw
  refine ⟨r,hr,hn,?_⟩
  simpa only [single,List.toList_toArray,List.forall_mem_singleton] using hp' p hp

/-- Use the original rank to find the claim. Its orientation is retained
when passing the singleton to B05 and the geometric lifts. -/
theorem remaining (h : Needed) : Reduction.Remaining := by
  intro q hq keep
  obtain ⟨ws,hs,w,hw,p,hp,rfl⟩ :=
    every_candidate_claimed q ((b01.2.2 q).mp hq)
  obtain ⟨ok,scope⟩ := prepared ws hs w hw
  have dom : ∀ c ∈ (single w p).claims.toList, within (single w p).model c = true := by
    simpa only [single,List.toList_toArray,List.forall_mem_singleton] using scope p hp
  have hw' := (witness_iff (w := single w p) ok (by rfl) dom).mpr (h ws hs w hw p hp keep)
  exact ⟨single w p,ok,hw',p,by simp [single],rfl⟩

theorem high (h : Needed) : HighMinimumReduction :=
  high_of_remaining (remaining h)

theorem halfline (h : Needed) : PositiveHalfLineClassification :=
  m2_of (high h)

/-- A geometric use of the data only needs the surviving claims of
three-factor models. Keep the original model and every signed weight. -/
def ThreeNeeded : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    ∀ p ∈ w.claims.toList, Balance.ruledOut p.ranks = false →
      PositiveResidual (single w p)

theorem needed_iff : Needed ↔ ThreeNeeded := by
  refine ⟨fun h ws hs w hw _ => h ws hs w hw,?_⟩
  intro h ws hs w hw p hp keep
  cases e : w.model.three with
  | true => exact h ws hs w hw e p hp keep
  | false =>
    obtain ⟨r,hr,hn,ha⟩ := Two.complete ws hs w hw e
    refine ⟨r,hr,hn,?_⟩
    simpa only [single,List.toList_toArray,List.forall_mem_singleton] using ha p hp

theorem high_of_three (h : ThreeNeeded) : HighMinimumReduction :=
  high (needed_iff.mpr h)

theorem halfline_of_three (h : ThreeNeeded) : PositiveHalfLineClassification :=
  halfline (needed_iff.mpr h)

def SameNeed : Prop := Needed ↔ ThreeNeeded
def HighThree : Prop := ThreeNeeded → HighMinimumReduction
def HalfThree : Prop := ThreeNeeded → PositiveHalfLineClassification
#audit_task needed_iff : SameNeed
#audit_task high_of_three : HighThree
#audit_task halfline_of_three : HalfThree

/-- The triangular bipyramid is the unique minimizer for every nonlinear
nonnegative combination of the first five shifted moments. -/
theorem through_five {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (cut : ∀ n, 6 ≤ n → c n = 0) (hx : Valid X) :
    IsMinimizer f X ↔ Congruent X tbp := by
  apply Moments.rigid hf hp _ hx
  intro n hn hc
  have hb : ¬ 6 ≤ n := fun h => hc.ne' (cut n h)
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact f3.second
  · exact f3.third
  · exact f3.fourth
  · exact f4

theorem both (f4 : FifthMomentBound) (lo : LowMomentBounds) (six : SixthMomentBound) (h : Needed) :
    FiniteIntervalClassification ∧ PositiveHalfLineClassification := by
  have finite := m1_of lo f4 six (high h)
  exact ⟨finite,m2_from_interval finite⟩

/-- All three possible conclusions at degrees at most five, using the
original classification predicate. The high-degree premise is empty. -/
theorem classify_five {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    (cut : ∀ n, 6 ≤ n → c n = 0) : ClassificationAt f c := by
  refine ⟨fun h _ hx => Moments.constant hf h hx,fun h _ hx => Moments.affine hf h hx,?_,?_⟩
  · rintro ⟨_,n,hn,_,hp⟩ _ hx
    exact through_five hf ⟨n,hn,hp⟩ cut hx
  · rintro ⟨n,hn,hp⟩
    exact (hp.ne' (cut n (by omega))).elim

theorem both_of_three (six : SixthMomentBound) (h : ThreeNeeded) :
    FiniteIntervalClassification ∧ PositiveHalfLineClassification := by
  have finite := m1_of f3 f4 six (high_of_three h)
  exact ⟨finite,m2_from_interval finite⟩

def ThroughFive : Prop := ∀ {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}, SeriesData f c →
  PositiveAtLeast 2 c → (∀ n, 6 ≤ n → c n = 0) → Valid X →
    (IsMinimizer f X ↔ Congruent X tbp)

def HighCover : Prop := Reduction.Remaining → HighMinimumReduction
def HalfCover : Prop := Reduction.Remaining → PositiveHalfLineClassification
def Restriction : Prop := Residuals → Needed
def Cover : Prop := Needed → Reduction.Remaining
def High : Prop := Needed → HighMinimumReduction
def Half : Prop := Needed → PositiveHalfLineClassification
def Pair : Prop := FifthMomentBound → LowMomentBounds → SixthMomentBound → Needed →
  FiniteIntervalClassification ∧ PositiveHalfLineClassification

def ClassifyFive : Prop := ∀ {f : ℝ → ℝ} {c : ℕ → ℝ}, SeriesData f c →
  (∀ n, 6 ≤ n → c n = 0) → ClassificationAt f c
def PairThree : Prop := SixthMomentBound → ThreeNeeded →
  FiniteIntervalClassification ∧ PositiveHalfLineClassification

#audit_task high_of_remaining : HighCover
#audit_task halfline_of_remaining : HalfCover
#audit_task restrict : Restriction
#audit_task remaining : Cover
#audit_task high : High
#audit_task halfline : Half
#audit_task through_five : ThroughFive
#audit_task classify_five : ClassifyFive
#audit_task both : Pair
#audit_task both_of_three : PairThree
#print axioms halfline
#print axioms through_five
#print axioms classify_five
#print axioms both_of_three
#print axioms both

end FivePointMonotone.Solutions.Joint
