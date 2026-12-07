import FivePointMonotone.Solutions.Orders.B02.Compact

namespace FivePointMonotone.Solutions.Orders.Batches.Bands
open OrderCertificate Triple Planes

/- For each vector z, changing the edge only translates the column
indices. Compute the surviving rows for edge zero once. In particular
this shares the cancellation test, which must precede row numbering. -/

def shift (e : Edge) (r : Row) : Row :=
  r.map fun t => (t.1 + e,t.2)

theorem live_shift (e : Edge) (r : Row) : live (shift e r) = live r := by
  simp [live,shift,Batches.Sparse.coeff,List.any_map,Function.comp_def]

private lemma insert_shift (idx : Find) (c e d : ℕ) (v : ℤ) (r : Row) :
    Fast.insert idx (shift e r) c e d v = shift e (Fast.insert idx r c 0 d v) := by
  unfold Fast.insert
  cases idx (c,d) <;> simp [shift]

theorem quadratic_shift (ms : Array Mask) (idx : Find) (z : List ℤ) (e : Edge) (d : Mask) :
    quadratic ms (Fast.insert idx) z e d = shift e (quadratic ms (Fast.insert idx) z 0 d) := by
  unfold quadratic
  rw [← Array.foldl_toList,← Array.foldl_toList]
  have start : Fast.insert idx #[] 0 e d (z.sum*z.sum) =
      shift e (Fast.insert idx #[] 0 0 d (z.sum*z.sum)) :=
    by simpa [shift] using insert_shift idx 0 e d (z.sum*z.sum) #[]
  rw [start]
  apply List.foldl_hom (shift e)
  intro r c
  split
  · exact insert_shift _ _ _ _ _ _
  · rfl

def survivors (ms : Array Mask) (idx : Find) (z : List ℤ) :=
  ((proper ms).toList.map (quadratic ms (Fast.insert idx) z 0)).filter live

def rows (ms : Array Mask) (idx : Find) (q : ℕ) (a : List Row) :=
  if q > 0 then vectors.foldl (fun rs z => if useVector q z then
    let stripe := survivors ms idx z
    (List.range 10).foldl (fun rs e => stripe.foldl (fun rs r => shift e r :: rs) rs) rs
  else rs) a else a

theorem rows_eq (ms : Array Mask) (idx : Find) (q : ℕ) (a : List Row) :
    rows ms idx q a = quadratics ms (Fast.insert idx) q a := by
  unfold rows quadratics
  split
  · apply congrArg (fun f => vectors.foldl f a)
    funext rs z
    split
    · apply congrArg (fun f => (List.range 10).foldl f rs)
      funext rs e
      rw [← Array.foldl_toList]
      unfold survivors
      rw [List.foldl_filter,List.foldl_map]
      apply congrArg (fun f => (proper ms).toList.foldl f rs)
      funext rs d
      unfold trim
      rw [quadratic_shift ms idx z e d,live_shift]
    · rfl
  · rfl

def restrictions (m : Model) (idx : Find) :=
  match m.strong with
  | none => Ordinary.smaller m idx
  | some q =>
    let base := (Ordinary.smaller { m with strong := none } idx).toList.reverse
    (rows m.allowed idx q (strict m.allowed (Fast.insert idx) base)).reverse.toArray

theorem restrictions_eq (m : Model) :
    restrictions m (directory m.allowed) = ineqs m (directory m.allowed) := by
  unfold restrictions
  split
  · exact Ordinary.smaller_eq _
  · rename_i q h
    have eq := Ordinary.smaller_eq { m with strong := none }
    dsimp only at eq
    simp only [eq,rows_eq]
    simp [ineqs,h]

end FivePointMonotone.Solutions.Orders.Batches.Bands
