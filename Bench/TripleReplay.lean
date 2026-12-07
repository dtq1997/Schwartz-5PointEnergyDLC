import FivePointMonotone.Solutions.Orders.B02.Plain
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open OrderCertificate Triple
open Batches.Sparse.Tree

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The last three-factor witness of batch 14, with both replay algorithms. -/
theorem sample : PositiveResidual batch14Witnesses[117]! := by
  apply positive (i := 110) <;> decide +kernel

theorem sample_sorted : PositiveResidual batch14Witnesses[117]! := by
  apply positiveMany (js := [110]) <;> decide +kernel

theorem double : PositiveResidual batch14Witnesses[115]! := by
  apply positiveMany (js := [212]) <;> decide +kernel

theorem medium : PositiveResidual batch14Witnesses[98]! := by
  apply positiveMany (js := [84]) <;> decide +kernel


set_option maxHeartbeats 64000000

private noncomputable def tree27 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 27
private theorem step27 : Chunks.segment batch03Witnesses[11]! 0 27 .nil = some tree27 := by
  decide +kernel

private noncomputable def tree55 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 55
private theorem step55 : Chunks.segment batch03Witnesses[11]! 27 55 tree27 = some tree55 := by
  decide +kernel

private noncomputable def tree74 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 74
private theorem step74 : Chunks.segment batch03Witnesses[11]! 55 74 tree55 = some tree74 := by
  decide +kernel

private noncomputable def tree85 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 85
private theorem step85 : Chunks.segment batch03Witnesses[11]! 74 85 tree74 = some tree85 := by
  decide +kernel

private noncomputable def tree104 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 104
private theorem step104 : Chunks.segment batch03Witnesses[11]! 85 104 tree85 = some tree104 := by
  decide +kernel

private noncomputable def tree132 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 132
private theorem step132 : Chunks.segment batch03Witnesses[11]! 104 132 tree104 = some tree132 := by
  decide +kernel

private noncomputable def tree143 : Batches.Sparse.Tree := prefixTree% batch03Witnesses 11 143
private theorem step143 : Chunks.segment batch03Witnesses[11]! 132 143 tree132 = some tree143 := by
  decide +kernel

/-- Seven independent prefix comparisons certify all 143 signed multipliers. -/
theorem arithmetic03 : arithmetic batch03Witnesses[11]! [530,200,342] = true := by
  have p55 := Chunks.extend (by decide) step27 step55
  have p74 := Chunks.extend (by decide) p55 step74
  have p85 := Chunks.extend (by decide) p74 step85
  have p104 := Chunks.extend (by decide) p85 step104
  have p132 := Chunks.extend (by decide) p104 step132
  have p143 := Chunks.extend (by decide) p132 step143
  have run := Chunks.done (by decide +kernel) p143
  unfold arithmetic
  rw [run]
  decide +kernel

theorem many : PositiveResidual batch03Witnesses[11]! := by
  refine positiveMany (js := [530,200,342]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  apply assemble (k := 629) arithmetic03 (by decide +kernel)
  scan_axes 0 to 629


end FivePointMonotone.Solutions.Orders.Batches.Fast

open FivePointMonotone FivePointMonotone.OrderCertificate FivePointMonotone.Solutions.Orders
open FivePointMonotone.Solutions.Orders.Batches
def NoEmpty : Prop := ∀ {ms : Array Mask}, 0 ∈ ms →
  ∀ r ∈ Pivots.rows ms, (normalized r).isEmpty = false
def Numbering : Prop := ∀ {ms : Array Mask}, 0 ∈ ms →
  Triple.columns ms (Triple.kernelRows ms) = ((Pivots.rows ms).map normalized).toArray
def ExactRows : Prop := ∀ ms, Fast.front ms = (Pivots.rows ms).toArray
def Transfer : Prop := ∀ {w : Witness} {i : ℕ}, w.model.three = true →
  w.model.geometry = false → w.model.fixed = none → w.model.strong = none →
  0 ∈ w.model.allowed → 10 * (Triple.nested w.model.allowed).size ≤ 2^12 →
  Fast.score w i = true → PositiveResidual w
def SampleThree : Prop := PositiveResidual batch14Witnesses[117]!
#audit_task Pivots.nonempty : NoEmpty
#audit_task Pivots.numbering : Numbering
#audit_task Fast.identified : ExactRows
#audit_task Fast.positive : Transfer
#audit_task Fast.sample : SampleThree

def Forward : Prop := ∀ {d w : ℕ} {a b : Array Row} {weights : Array Entry} {out : Sparse.Tree},
  w ≤ 2^d → Sorted.walk d w a.size weights.toList 0 (a.toList ++ b.toList) .nil = some out →
    replayResidual w a b weights = some (Sparse.Tree.vector d w out)
def Several : Prop := ∀ {w : Witness} {js : List ℕ}, w.model.three = true →
  w.model.geometry = false → w.model.fixed = none → w.model.strong = none →
  0 ∈ w.model.allowed → 10 * (Triple.nested w.model.allowed).size ≤ 2^12 →
  Fast.test w js = true → PositiveResidual w
def DoubleThree : Prop := PositiveResidual batch14Witnesses[115]!
#audit_task Sorted.checked : Forward
#audit_task Fast.positiveMany : Several
#audit_task Fast.sample_sorted : SampleThree
#audit_task Fast.double : DoubleThree
def MediumThree : Prop := PositiveResidual batch14Witnesses[98]!
#audit_task Fast.medium : MediumThree
def DirectoryLaw : Prop := ∀ ps, Fast.Directory.find ps = Fast.index ps
def QuickLaw : Prop := ∀ ms, Fast.quick ms = Fast.front ms
#audit_task Fast.Directory.correct : DirectoryLaw
#audit_task Fast.quick_eq : QuickLaw

def Checkpoint : Prop := ∀ {w : Witness} {a b : ℕ} {u z : Sparse.Tree}, a ≤ b →
    Fast.Chunks.segment w 0 a .nil = some u → Fast.Chunks.segment w a b u = some z →
    Fast.Chunks.segment w 0 b .nil = some z
def FinishWalk : Prop := ∀ {w : Witness} {n : ℕ} {t : Sparse.Tree}, w.multipliers.size = n →
    Fast.Chunks.segment w 0 n .nil = some t → Fast.visit w = some t
#audit_task Fast.Chunks.extend : Checkpoint
#audit_task Fast.Chunks.done : FinishWalk
def ArithmeticThree : Prop := Fast.arithmetic batch03Witnesses[11]! [530,200,342] = true
#audit_task Fast.arithmetic03 : ArithmeticThree
def ManyThree : Prop := PositiveResidual batch03Witnesses[11]!
#audit_task Fast.many : ManyThree
