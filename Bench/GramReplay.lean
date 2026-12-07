import FivePointMonotone.Solutions.Orders.B02.Gram

namespace FivePointMonotone.Solutions.Orders.Batches.Gram
open OrderCertificate

/- A second, direct check. Use the original dense replay instead of
the binary tree, and the original checkClaim on every claim. -/
set_option maxHeartbeats 1000000 in
theorem system (m : Model) (ht : m.three = false) (hg : m.geometry = false)
    (ho : m.gramOnly = true) :
    buildSystem m = ⟨axes m.allowed,(rows m.allowed (locate m.allowed) id).map normalized,#[]⟩ := by
  rw [← mapping,← index]
  simp only [buildSystem,ht,Bool.false_eq_true,↓reduceIte,twoSystem,hg,ho,Bool.not_true]
  rfl

def check (w : Witness) : Bool := Id.run do
  let ms := w.model.allowed
  let a := axes ms
  let some r := replayResidual a.size (rows ms (locate ms) id) #[] w.multipliers | return false
  if !r.all (· >= 0) then return false
  let positive := (Array.range a.size).filterMap fun i =>
    if r[i]! > (0 : Int) then some a[i]! else none
  return w.claims.all (checkClaim w.model positive)

theorem accepted (w : Witness) (ht : w.model.three = false) (hg : w.model.geometry = false)
    (ho : w.model.gramOnly = true) (hv : validModel w.model = true)
    (hn : w.claims.isEmpty = false) (ok : check w = true) : checkWitness w = true := by
  unfold check at ok
  unfold checkWitness
  simp only [hv,hn,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte,system _ ht hg ho]
  cases hr : replayResidual (axes w.model.allowed).size
      (rows w.model.allowed (locate w.model.allowed) id) #[] w.multipliers with
  | none => simp [hr] at ok
  | some r =>
    have rep := Sparse.replay_normalized hr
    rw [Array.map_empty] at rep
    simp only [hr] at ok
    simp only [rep]
    exact ok

set_option maxRecDepth 12000
set_option maxHeartbeats 4400000
theorem small : checkWitness batch06Witnesses[116]! = true := by
  apply accepted <;> decide +kernel

#print axioms small
end FivePointMonotone.Solutions.Orders.Batches.Gram
