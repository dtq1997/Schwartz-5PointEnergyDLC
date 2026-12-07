import FivePointMonotone.Solutions.Orders.B02.Sparse
import FivePointMonotone.Solutions.Orders.B02.Data
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Orders.Batches.Gram
open Std HashMap

def locate (ms : Array Mask) (c : Mask) : ℕ :=
  (ms.foldl (fun (v,i) t => (if t == c then i else v,i+1)) (0,0)).1

theorem index (ms : Array Mask) :
    (fun c => (maskIndex ms).getD c 0) = locate ms := by
  funext c
  have step (l : List Mask) (m : HashMap Mask ℕ) (i : ℕ) :
      ((l.foldl (fun (map,n) t => (map.insert t n,n+1)) (m,i)).1).getD c 0 =
      (l.foldl (fun (v,n) t => (if t == c then n else v,n+1)) (m.getD c 0,i)).1 := by
    induction l generalizing m i with
    | nil => rfl
    | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih,getD_insert]
  simpa only [maskIndex,locate,Array.foldl_toList,getD_empty] using
    step ms.toList (∅ : HashMap Mask ℕ) 0

def rows (ms : Array Mask) (idx : Mask → ℕ) (f : Row → Row) : Array Row := Id.run do
  let x := fun c e => idx c * 10 + e
  let mut eqs := #[]
  for i in vertices do
    for j in vertices do
      let mut terms : Row := #[]
      for k in vertices do
        if k != j then
          let s := sign k j
          let e := edge k j
          terms := terms.push (x 0 e, s)
          if i != k then
            for c in ms do
              if hasEdge c (edge i k) then
                terms := terms.push (x c e, -s)
      eqs := eqs.push (f terms)
  return eqs

def axes (ms : Array Mask) : Array Axis :=
  (ms ++ ms.filter (· != full)).flatMap fun c => Array.replicate 10 {c, d := none}

set_option maxHeartbeats 3200000 in
lemma mapping (ms : Array Mask) (idx : Mask → ℕ) :
    rows ms idx normalized = (rows ms idx id).map normalized := by
  have v : vertices = [0,1,2,3,4] := by decide
  simp only [rows,v,List.forIn_cons,List.forIn_nil,Bind.bind,Pure.pure,Id.run,id,
    Array.map_push,Array.map_empty]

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
theorem small : checkWitness w06[116]! = true := by
  apply accepted <;> decide +kernel

#print axioms small
end FivePointMonotone.Solutions.Orders.Batches.Gram
