import FivePointMonotone.Solutions.Orders.B02.Compact

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary

open Triple OrderCertificate Planes

/- The stress columns may contain several hundred entries. Prepending
each entry and reversing once avoids reducing repeated List.concat.
The resulting rows are identical, including duplicates and their order. -/
def prepend (idx : Find) (r : Row) (c e d : ℕ) (v : ℤ) : Row :=
  match (idx (c,d)).map (fun i => 10*i+e) with
  | some k => ⟨(k,v) :: r.toList⟩
  | none => r

def finish (r : Row) : Row := r.toList.reverse.toArray

lemma finish_step (idx : Find) (r : Row) (c e d : ℕ) (v : ℤ) :
    finish (prepend idx r c e d v) = Fast.insert idx (finish r) c e d v := by
  unfold prepend Fast.insert
  cases idx (c,d) <;> simp [finish]

private lemma byList {α : Type} {l : List α} {a b : Row} {f g : Row → α → Row}
    (h : finish a = b) (step : ∀ r x, finish (f r x) = g (finish r) x) :
    finish (l.foldl f a) = l.foldl g b := by
  subst b
  exact (List.foldl_hom finish (fun r x => (step r x).symm)).symm

private lemma byArray {α : Type} {l : Array α} {a b : Row} {f g : Row → α → Row}
    (h : finish a = b) (step : ∀ r x, finish (f r x) = g (finish r) x) :
    finish (l.foldl f a) = l.foldl g b := by
  subst b
  exact (Array.foldl_hom finish (fun r x => (step r x).symm)).symm

private lemma flat {α : Type} {l : List α} {f g : α → List Row}
    (h : ∀ x, f x = g x) : l.flatMap f = l.flatMap g := by rw [funext h]

private lemma mapRows {α : Type} {l : List α} {f g : α → Row}
    (h : ∀ x, f x = g x) : l.map f = l.map g := by rw [funext h]

theorem linear (ms : Array Mask) (idx : Find) :
    (Fast.raw ms (prepend idx)).map finish = Fast.raw ms (Fast.insert idx) := by
  simp only [Fast.raw,List.map_append,List.map_flatMap,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply flat
    intro i
    apply flat
    intro j
    apply mapRows
    intro d
    apply byList rfl
    intro r k
    split
    · split
      · apply byArray (finish_step _ _ _ _ _ _)
        intro q c
        split
        · exact finish_step _ _ _ _ _ _
        · rfl
      · exact finish_step _ _ _ _ _ _
    · rfl
  · apply flat
    rintro ⟨i,j,k⟩
    apply flat
    intro s
    apply mapRows
    intro c
    apply byList rfl
    rintro r ⟨t,e,v⟩
    dsimp only
    split
    · apply byArray rfl
      intro q d
      split
      · exact finish_step _ _ _ _ _ _
      · rfl
    · apply byList rfl
      intro q h
      split
      · apply byArray rfl
        intro p d
        split
        · apply byArray (finish_step _ _ _ _ _ _)
          intro u a
          split
          · exact finish_step _ _ _ _ _ _
          · rfl
        · rfl
      · rfl

def equations (m : Model) (idx : Find) :=
  let ms := m.allowed
  let go := Fast.insert idx
  let init := ((Fast.raw ms (prepend idx)).map finish).reverse
  let rows := match m.fixed with
    | none => init
    | some q => neighbors ms go q (eqFaces ms go q init)
  rows.reverse.toArray

lemma equations_eq (m : Model) (idx : Find) : equations m idx = eqs m idx := by
  unfold equations
  dsimp only
  rw [linear]
  rfl

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
