import FivePointMonotone.Solutions.Orders.B02.Packed

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary

open Triple OrderCertificate Planes

/- A distance row whose terms all have first mask zero uses exactly
the nested pairs. Once a nonzero coefficient is found we can traverse
that list directly. No assumption on uniqueness or sorting is needed. -/
private lemma sameFold {α β : Type} (xs : Array α) (z : β) {f g : β → α → β}
    (h : ∀ b x, x ∈ xs → f b x = g b x) : xs.foldl f z = xs.foldl g z := by
  rw [← Array.foldl_toList,← Array.foldl_toList]
  generalize he : xs.toList = l
  have he' : ∀ b x, x ∈ l → f b x = g b x := by simpa [← he] using h
  clear he h
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,List.foldl_cons,he' _ _ List.mem_cons_self]
    exact ih _ (fun b x hx => he' b x (List.mem_cons_of_mem a hx))

private def mixed (r : DistanceRow) := r.any (fun a => a.1 != 0)

private lemma lost {r : DistanceRow} {idx : Find} {c d : Mask}
    (zero : mixed r = false) (miss : idx (c,d) = none) : liftRow idx c d r = #[] := by
  unfold liftRow
  have eq : r.foldl (fun b (_ : Term) => b) (#[] : Row) = #[] := by
    rw [← Array.foldl_toList]
    induction r.toList with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine Eq.trans ?_ eq
  apply sameFold
  rintro b ⟨a,e,v⟩ ht
  have ha : a = 0 := by
    by_contra hn
    have he : mixed r = true := Array.any_eq_true'.mpr ⟨_,ht,bne_iff_ne.mpr hn⟩
    rw [zero] at he
    contradiction
  simp [Fast.insert,ha,miss]

private lemma hit_iff (ms : Array Mask) (c d : Mask) :
    (hashed ms (c,d)).isSome = true ↔ (c,d) ∈ nested ms := by
  refine ⟨found,fun hm => ?_⟩
  rw [hashed,Std.HashMap.get?_eq_getElem?]
  have h := lookup (nested ms) (c,d)
  cases hi : (table (nested ms))[(c,d)]? with
  | none =>
    simp only [hi] at h
    exact (h hm).elim
  | some _ => rfl

private def liftOne (ms : Array Mask) (idx : Find) (a : List Row) (r : DistanceRow) :=
  if pivot r && !mixed r then
    (nested ms).foldl (fun b p => liftRow idx p.1 p.2 r :: b) a
  else
    (choices ms r).foldl (fun b c => (proper ms).foldl (fun b d =>
      let row := liftRow idx c d r
      if pivot r && (idx (c,d)).isSome then row :: b else trim b row) b) a

def compact (ms : Array Mask) (idx : Find) :=
  (distanceRows ms 1 5).foldl (fun a x => liftOne ms idx a (decoded ms x)) []

lemma compact_eq (ms : Array Mask) : compact ms (hashed ms) = collect ms (hashed ms) := by
  apply sameFold
  intro a x _
  dsimp only
  generalize decoded ms x = r
  unfold liftOne
  split
  · rename_i h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    have e : choices ms r = ms := by
      change (if mixed r then #[0] else ms) = ms
      rw [ite_eq_right (by simp [h.2])]
    rw [e,nested,Array.foldl_flatMap]
    apply sameFold
    intro u c hc
    rw [Array.foldl_map,Array.foldl_filter]
    apply sameFold
    intro v d hd
    have hit : (hashed ms (c,d)).isSome = (subset c d || subset d c) := by
      apply Bool.eq_iff_iff.mpr
      rw [hit_iff,mem_nested]
      simp [hc,hd]
    cases he : hashed ms (c,d) with
    | none =>
      rw [he] at hit
      simp only [← hit,Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      rw [lost h.2 he]
      rfl
    | some i =>
      rw [he] at hit
      simp [← hit,h.1]
  · rfl

/-- The comparison row has the same support test for each of the ten
edges. Its two entries are kept even when the masks happen to agree. -/
private def comparisons (ms : Array Mask) (idx : Find) (a : List Row) :=
  Planes.pairs ms a (fun rs c d => if subset c d then
    if (idx (c,d)).isSome || (idx (d,c)).isSome then
      (List.range 10).foldl (fun rs e => Planes.compare (Fast.insert idx) c d e :: rs) rs
    else rs
  else rs)

private lemma comparisons_eq (ms : Array Mask) (idx : Find) (a : List Row) :
    comparisons ms idx a = weak ms (Fast.insert idx) a := by
  unfold comparisons weak
  apply congrArg (Planes.pairs ms a)
  funext rs c d
  by_cases h : subset c d = true
  · rw [ite_eq_left h,ite_eq_left h]
    cases hx : idx (c,d) <;> cases hy : idx (d,c) <;>
      simp [keep,Planes.compare,Fast.insert,hx,hy]
  · rw [ite_eq_right h,ite_eq_right h]

def smaller (m : Model) (idx : Find) : Array Row :=
  let ms := m.allowed
  if m.strong.isSome then ineqs m idx
  else if m.geometry then (comparisons ms idx (compact ms idx)).reverse.toArray else #[]

theorem smaller_eq (m : Model) :
    smaller m (directory m.allowed) = ineqs m (directory m.allowed) := by
  rw [directory_eq]
  unfold smaller
  dsimp only
  rw [compact_eq,comparisons_eq]
  cases h : m.strong <;> cases e : m.geometry <;> simp [ineqs,h,e]

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
