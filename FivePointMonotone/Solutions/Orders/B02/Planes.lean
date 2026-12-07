import FivePointMonotone.Solutions.Orders.B02.Plain
import FivePointMonotone.Solutions.Orders.B02.Gram

namespace FivePointMonotone.Solutions.Orders.Batches.Planes
open OrderCertificate Triple Batches.Sparse
open Fast (Write)

/-! Transport the row numbers and multiplier updates of the geometric subsystem.
Changing the order of terms inside a row is harmless. Deleting the wrong
row, even one with no selected multiplier, could shift every subsequent index. -/

variable {w : ℕ} {ms : Array Mask} {c d : Mask}

private lemma permute {r s : Row} (p : r.toList.Perm s.toList) :
    (normalized r).toList.Perm (normalized s).toList := by
  have nd (a : Row) : (normalized a).toList.Nodup := by
    apply (Batches.Sparse.perm a).symm.nodup
    simp only [collapse,List.toList_toArray,List.nodup_dedup]
  rw [List.perm_ext_iff_of_nodup (nd _) (nd _)]
  rintro ⟨j,x⟩
  rw [Batches.Sparse.mem,Batches.Sparse.mem]
  have e : Batches.Sparse.coeff r.toList j = Batches.Sparse.coeff s.toList j :=
    (p.map (fun (t : Entry) => if t.1 = j then t.2 else (0 : ℤ))).sum_eq
  rw [e]

private lemma commute (k : ℤ) (a b : Entry) (z : Array ℤ) :
    add k (add k z a) b = add k (add k z b) a := by
  apply Array.ext
  · simp [add]
  intro i h g
  simp only [add, Array.getElem_modify]
  split_ifs <;> first | rfl | omega

private lemma compatible {a b : Row} (p : a.toList.Perm b.toList) :
    Compatible w a (normalized b) := by
  intro h
  refine ⟨fits (fun e he => h e (p.mem_iff.mpr he)),?_⟩
  intro k z
  rw [update]
  exact p.symm.foldl_eq' (fun x _ y _ => commute k x y) z

lemma push {a b : Array Row} {r s : Row} (h : Related w a b) (hr : Compatible w r s) :
    Related w (a.push r) (b.push s) := by
  have single : Related w #[r] #[s] := by
    refine ⟨rfl,?_⟩
    rintro (_|i)
    · exact hr
    · rw [getElem!_neg _ _ (by simp),getElem!_neg _ _ (by simp)]
      exact fun x => ⟨x,fun _ _ => rfl⟩
  simpa using h.append single

lemma copy {a b : Array Row} (h : Related w a b) (r : Row) :
    Related w (addRow a r) (addRow b r) := by
  unfold addRow
  split
  · exact push h (fun x => ⟨x,fun _ _ => rfl⟩)
  · exact h

lemma fold {α : Type} (l : List α) {f g : Array Row → α → Array Row}
    {a b : Array Row} (h : Related w a b)
    (step : ∀ u v, Related w u v → ∀ x ∈ l, Related w (f u x) (g v x)) :
    Related w (l.foldl f a) (l.foldl g b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    exact ih (step a b h x List.mem_cons_self)
      (fun u v huv y hy => step u v huv y (List.mem_cons_of_mem x hy))

lemma foldA {α : Type} (l : Array α) {f g : Array Row → α → Array Row}
    {a b : Array Row} (h : Related w a b)
    (step : ∀ u v, Related w u v → ∀ x ∈ l, Related w (f u x) (g v x)) :
    Related w (l.foldl f a) (l.foldl g b) := by
  rw [← Array.foldl_toList,← Array.foldl_toList]
  apply fold _ h
  simpa using step

/-- The unnormalized left row will only need a full cancellation test
when no pivot is available. -/
def trim (rs : Array Row) (r : Row) :=
  if !(collapse r).isEmpty then rs.push r else rs

lemma trim_ok {r s : Row} {a b : Array Row} (h : Related w a b) (p : r.toList.Perm s.toList) :
    Related w (trim a r) (addRow b (normalized s)) := by
  have eq : (normalized r).size = (normalized s).size := by simpa using (permute p).length_eq
  unfold trim addRow
  rw [← Batches.Sparse.isEmpty]
  have e : (normalized r).isEmpty = (normalized s).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [Array.isEmpty_iff_size_eq_zero,Array.isEmpty_iff_size_eq_zero,eq]
  rw [e]
  split
  · exact push h (compatible p)
  · exact h

/- The first normalization only reorders the explicitly collapsed row. -/
def decoded (ms : Array Mask) (r : DistanceRow) : DistanceRow :=
  decode ms (collapse (r.map fun (c,e,x) => (Gram.locate ms c * 10 + e,x)))

theorem decoded_perm (ms : Array Mask) (r : DistanceRow) :
    (decoded ms r).toList.Perm (decode ms (normalized (encode ms r))).toList := by
  unfold decoded
  rw [← Gram.index]
  simp only [decode,Array.toList_map]
  exact (Batches.Sparse.perm (encode ms r)).symm.map _

private lemma choices_eq {r s : DistanceRow} (p : r.toList.Perm s.toList) :
    choices ms r = choices ms s := by
  unfold choices
  have eq : r.any (fun t => t.1 != 0) = s.any (fun t => t.1 != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Array.any_eq_true']
    simpa using
      (show (∃ a ∈ r.toList, (a.1 != 0) = true) ↔ (∃ a ∈ s.toList, (a.1 != 0) = true) by
        simp only [p.mem_iff])
  rw [eq]

private def project (ms : Array Mask) (c d : Mask) (t : Term) : Option Entry :=
  ((table (nested ms)).get? (if t.1 == 0 then c else t.1,d)).map
    fun i => (10*i+t.2.1,t.2.2)

private lemma projected (ms : Array Mask) (c d : Mask) (r : DistanceRow) :
    (combine ms c d r).toList = r.toList.filterMap (project ms c d) := by
  let f := fun (b : Row) (t : Term) => put ms b (if t.1 == 0 then c else t.1) t.2.1 d t.2.2
  have aux (l : List Term) (b : Row) :
      (l.foldl f b).toList = b.toList ++ l.filterMap (project ms c d) := by
    induction l generalizing b with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih,List.filterMap_cons]
      cases h : (table (nested ms)).get? (if a.1 == 0 then c else a.1,d) <;>
        simp only [f,put,project,h,Option.map_none,Option.map_some, Array.toList_push,
          List.append_assoc,List.singleton_append]
  rw [combine,← Array.foldl_toList]
  exact (aux _ #[]).trans (by simp)

lemma combine_perm {r s : DistanceRow} (p : r.toList.Perm s.toList) :
    (combine ms c d r).toList.Perm (combine ms c d s).toList := by
  rw [projected,projected]
  exact p.filterMap _


/- At a permitted pair (c,d), an edge with nonzero coefficient in the
constant part survives both lifts. Indeed, if a nonconstant mask occurs,
c must be zero. Otherwise every mask is replaced by c. -/
def weight (e : ℕ) (t : Term) : ℤ :=
  if t.1 = 0 ∧ t.2.1 = e then t.2.2 else 0

def pivot (r : DistanceRow) : Bool :=
  (List.range 10).any fun e => (r.toList.map (weight e)).sum != 0

lemma survives {r : DistanceRow} (p : pivot r = true)
    (hc : c ∈ choices ms r) (hcd : (c,d) ∈ nested ms)
    (edges : ∀ t ∈ r.toList, t.2.1 < 10) :
    (normalized (combine ms c d r)).isEmpty = false := by
  obtain ⟨e,he,hn⟩ := List.any_eq_true.mp p
  have he' := List.mem_range.mp he
  let f := fun (b : Row) (t : Term) => put ms b (if t.1 == 0 then c else t.1) t.2.1 d t.2.2
  have step (b : Row) (t : Term) (ht : t ∈ r.toList) :
      Pivots.read ms c d e (f b t) = Pivots.read ms c d e b + weight e t := by
    unfold f
    rw [Pivots.read_put hcd he' _ _ _ _ (edges t ht)]
    by_cases hz : t.1 = 0
    · simp [weight,hz]
    have ha : r.any (fun a => a.1 != 0) = true :=
      Array.any_eq_true'.mpr ⟨t,by simpa using ht,bne_iff_ne.mpr hz⟩
    have h0 : c = 0 := by simpa [choices,ha] using hc
    simp [weight,h0,hz]
  have go (l : List Term) (hl : ∀ t ∈ l, t ∈ r.toList) (b : Row) :
      Pivots.read ms c d e (l.foldl f b) = Pivots.read ms c d e b + (l.map (weight e)).sum := by
    induction l generalizing b with
    | nil => simp
    | cons t l ih =>
      rw [List.foldl_cons,ih (fun a ha => hl a (List.mem_cons_of_mem t ha)),
        step b t (hl t List.mem_cons_self),List.map_cons,List.sum_cons,add_assoc]
  apply Pivots.survives (ms := ms) (a := c) (b := d) (E := e)
  rw [combine,← Array.foldl_toList]
  change Pivots.read ms c d e (r.toList.foldl f #[]) ≠ 0
  rw [go _ (fun _ h => h)]
  simpa [Pivots.read,Batches.Sparse.coeff] using bne_iff_ne.mp hn

abbrev Find := Mask × Mask → Option ℕ

def liftRow (idx : Find) (c d : Mask) (r : DistanceRow) : Row :=
  r.foldl (fun b (h,e,x) => Fast.insert idx b (if h == 0 then c else h) e d x) #[]

def liftAll (ms : Array Mask) (idx : Find) : Array Row :=
  (distanceRows ms 1 5).foldl (fun a x =>
    let r := decoded ms x
    let hit := pivot r
    (choices ms r).foldl (fun a c => (proper ms).foldl (fun a d =>
      let row := liftRow idx c d r
      if hit && (idx (c,d)).isSome then a.push row else trim a row) a) a) #[]

def hashed (ms : Array Mask) : Find := fun p => (table (nested ms)).get? p

lemma found (h : (hashed ms (c,d)).isSome = true) : (c,d) ∈ nested ms := by
  rw [hashed,Std.HashMap.get?_eq_getElem?] at h
  have eq := lookup (nested ms) (c,d)
  cases hi : (table (nested ms))[(c,d)]? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at eq
    rw [← eq.2,getElem!_pos _ i eq.1]
    exact Array.getElem_mem _

theorem liftAll_ok (w : ℕ) (ms : Array Mask) :
    Related w (liftAll ms (hashed ms)) (distances ms) := by
  unfold liftAll distances
  apply foldA _ (Related.identity w #[])
  intro a b hab x _
  dsimp only
  have hp := decoded_perm ms x
  rw [← choices_eq (ms := ms) hp]
  apply foldA _ hab
  intro u v huv c hc
  apply foldA _ huv
  intro y z hyz d _
  have p := combine_perm (ms := ms) (c := c) (d := d) hp
  split
  · rename_i h
    obtain ⟨hit,hd⟩ := Bool.and_eq_true_iff.mp h
    have ne := survives hit hc (found hd) (by
      simp only [decoded,decode,Array.toList_map,List.mem_map]
      rintro _ ⟨⟨i,t⟩,_,rfl⟩
      exact Nat.mod_lt _ (by decide))
    have eq : (normalized (combine ms c d (decoded ms x))).size =
        (normalized (combine ms c d (decode ms (normalized (encode ms x))))).size := by
      simpa using (permute p).length_eq
    have ne' : (normalized (combine ms c d (decode ms (normalized (encode ms x))))).isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      rw [Array.isEmpty_iff_size_eq_zero,← eq,← Array.isEmpty_iff_size_eq_zero,ne] at he
      contradiction
    rw [addRow,ne']
    exact push hyz (compatible p)
  · exact trim_ok hyz p


/- The remaining rows use the same insertion primitive. Only the near
and quadratic rows are normalized. Weak comparisons and equal faces
retain their original test for literal emptiness, including zero entries. -/

def eqFaces (ms : Array Mask) (go : Write) (q : RankOrder) (a : Array Row) :=
  (List.range 10).foldl (fun rs e => (later e 10).foldl (fun rs j =>
    if complement q e == complement q j then
      ms.foldl (fun rs c => (proper ms).foldl (fun rs d =>
        addRow rs (go (go #[] c e d 1) c j d (-1))) rs) rs
    else rs) rs) a

lemma faces_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask) (q : RankOrder) :
    Related w (eqFaces ms (put ms) q a) (faceRows ms q b) := by
  apply fold _ h
  intro r s hrs e _
  apply fold _ hrs
  intro u v huv j _
  split
  · apply foldA _ huv
    intro i k hik c _
    apply foldA _ hik
    intro x y hxy d _
    exact copy hxy _
  · exact huv

def adjacent (ms : Array Mask) (go : Write) (s i j e : ℕ) : Row :=
  ms.foldl (fun r c => if c != 0 then (proper ms).foldl (fun r d =>
    (exteriors s i j).foldl (fun r k =>
      if !hasEdge d (edge k s) then go r c e d (Triple.coeff i j k c) else r) r) r else r) #[]

def neighbors (ms : Array Mask) (go : Write) (q : RankOrder) (a : Array Row) :=
  vertices.foldl (fun rs s => edges.foldl (fun rs (i,j) =>
    if i != s && j != s && q[edge s i]! == q[edge s j]! then
      (List.range 10).foldl (fun rs e => trim rs (adjacent ms go s i j e)) rs
    else rs) rs) a

lemma neighbors_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask) (q : RankOrder) :
    Related w (neighbors ms (put ms) q a) (nearRows ms q b) := by
  apply fold _ h
  intro r t hrt s _
  apply fold _ hrt
  rintro u v huv ⟨i,j⟩ _
  dsimp only
  split
  · apply fold _ huv
    intro x y hxy e _
    exact trim_ok hxy (.refl _)
  · exact huv

lemma pairs_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask)
    {f g : Array Row → Mask → Mask → Array Row}
    (step : ∀ u v, Related w u v → ∀ c d, Related w (f u c d) (g v c d)) :
    Related w (eachPair ms a f) (eachPair ms b g) := by
  unfold eachPair
  apply fold _ h
  intro x y hxy i _
  dsimp only
  split
  · apply fold _ hxy
    intro u v huv j _
    exact step _ _ huv _ _
  · exact hxy

def compare (go : Write) (c d : Mask) (e : Edge) := go (go #[] c e d 1) d e c (-1)

def weak (ms : Array Mask) (go : Write) (a : Array Row) :=
  eachPair ms a (fun rs c d => if subset c d then
    (List.range 10).foldl (fun rs e => addRow rs (compare go c d e)) rs else rs)

lemma weak_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask) :
    Related w (weak ms (put ms) a) (weakRows ms b) := by
  apply pairs_ok h
  intro u v huv c d
  split
  · apply fold _ huv
    intro x y hxy e _
    exact copy hxy _
  · exact huv

def cap (ms : Array Mask) (go : Write) (a : Array Row) :=
  let k := 10 * (nested ms).size
  (List.range 10).foldl (fun rs e => (proper ms).foldl (fun rs d =>
    rs.push ((go (go #[] full e d 5) 0 e d (-4)).push (k,-1))) rs) a

def strict (ms : Array Mask) (go : Write) (a : Array Row) :=
  let k := 10 * (nested ms).size
  eachPair ms (cap ms go a) (fun rs c d => (List.range 10).foldl (fun rs e =>
    rs.push ((compare go c d e).push (k,-1))) rs)

lemma strict_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask) :
    Related w (strict ms (put ms) a) (strongRows ms b) := by
  unfold strict cap strongRows capRows withSlack
  simp only [size_blocks]
  apply pairs_ok
  · apply fold _ h
    intro u v huv e _
    apply foldA _ huv
    intro x y hxy d _
    exact push hxy (fun t => ⟨t,fun _ _ => rfl⟩)
  intro u v huv c d
  apply fold _ huv
  intro x y hxy e _
  exact push hxy (fun t => ⟨t,fun _ _ => rfl⟩)

def quadratic (ms : Array Mask) (go : Write) (z : List ℤ) (e : Edge) (d : Mask) :=
  ms.foldl (fun r c => if c != 0 then go r c e d (-tally (weights z) c) else r)
    (go #[] 0 e d (z.sum*z.sum))

def quadratics (ms : Array Mask) (go : Write) (quad : ℕ) (a : Array Row) :=
  if quad > 0 then vectors.foldl (fun rs z => if useVector quad z then
    (List.range 10).foldl (fun rs e => (proper ms).foldl (fun rs d =>
      trim rs (quadratic ms go z e d)) rs) rs else rs) a
  else a

lemma quad_ok {a b : Array Row} (h : Related w a b) (ms : Array Mask) (q : ℕ) :
    Related w (quadratics ms (put ms) q a) (quadRows ms q b) := by
  unfold quadratics quadRows
  split
  · apply fold _ h
    intro r s hrs z _
    split
    · apply fold _ hrs
      intro u v huv e _
      apply foldA _ huv
      intro x y hxy d _
      exact trim_ok hxy (.refl _)
    · exact hrs
  · exact h

def eqs (m : Model) (idx : Find) :=
  let ms := m.allowed
  let go := Fast.insert idx
  let init := (Fast.raw ms go).toArray
  match m.fixed with
  | none => init
  | some q => neighbors ms go q (eqFaces ms go q init)

def ineqs (m : Model) (idx : Find) :=
  let ms := m.allowed
  let go := Fast.insert idx
  let init := if m.geometry then weak ms go (liftAll ms idx) else #[]
  match m.strong with
  | none => init
  | some q => quadratics ms go q (strict ms go init)

def directory (ms : Array Mask) := Fast.Directory.find (nested ms)

lemma directory_eq (ms : Array Mask) : directory ms = hashed ms := by
  rw [directory,Fast.Directory.correct,← Fast.fast_index]
  rfl

theorem eqs_ok (w : ℕ) (m : Model) (hz : 0 ∈ m.allowed) :
    Related w (eqs m (directory m.allowed)) (equations m) := by
  rw [directory_eq]
  have h : Related w (Fast.raw m.allowed (Fast.insert (hashed m.allowed))).toArray
      (columns m.allowed (kernelRows m.allowed)) := by
    rw [Pivots.numbering hz,← List.map_toArray]
    exact Related.normalize w _
  unfold eqs equations
  cases m.fixed with
  | none => exact h
  | some q => exact neighbors_ok (faces_ok h _ _) _ _

theorem ineqs_ok (w : ℕ) (m : Model) :
    Related w (ineqs m (directory m.allowed)) (restrictions m) := by
  rw [directory_eq]
  let ms := m.allowed
  have h : Related w (if m.geometry then weak ms (Fast.insert (hashed ms)) (liftAll ms (hashed ms)) else #[])
      (if m.geometry then weakRows ms (distances ms) else #[]) := by
    split
    · exact weak_ok (liftAll_ok _ _) _
    · exact Related.identity _ _
  unfold ineqs restrictions
  cases m.strong with
  | none => exact h
  | some q => exact quad_ok (strict_ok h _) _ _


def width (m : Model) : ℕ :=
  10 * (nested m.allowed).size + if m.strong.isSome then 1 else 0

lemma width_eq (m : Model) : (slots m.allowed m.strong).size = width m := by
  unfold width slots
  cases m.strong <;> simp [size_blocks]

lemma original {m : Model} {i : ℕ} (hi : i < 10 * (nested m.allowed).size) :
    i < width m ∧ (slots m.allowed m.strong)[i]! =
      ⟨(nested m.allowed)[i/10]!.1,some (nested m.allowed)[i/10]!.2⟩ := by
  refine ⟨Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),?_⟩
  have h : i < (blocks (nested m.allowed)).size := by simpa only [size_blocks] using hi
  unfold slots
  cases m.strong with
  | none =>
    simp only
    rw [getElem!_pos (blocks (nested m.allowed)) i h,block _ _ h]
  | some q =>
    simp only
    rw [getElem!_pos _ _ (by rw [Array.size_push]; omega),Array.getElem_push_lt h,block _ _ h]

/-- The optional slack coordinate is included in the vector and its sign is
checked. It cannot serve as the positive coordinate for a claim. -/
def Good (x : Witness) (js : List ℕ) : Prop :=
  let m := x.model
  let idx := directory m.allowed
  ∃ z, replayResidual (width m) (eqs m idx) (ineqs m idx) x.multipliers = some z ∧
    (∀ v ∈ z.toList, 0 ≤ v) ∧ ∀ i ∈ js, i < 10 * (nested m.allowed).size ∧ 0 < z[i]!

theorem positive {x : Witness} {js : List ℕ} (ht : x.model.three = true)
    (hz : 0 ∈ x.model.allowed) (h : Good x js)
    (active : Fast.part x js 0 x.claims.size = true) : PositiveResidual x := by
  obtain ⟨z,run,nn,pos⟩ := h
  have ha : x.claims.all (Fast.activeHere x js) = true := active
  unfold PositiveResidual
  rw [buildSystem,ite_eq_left ht,program]
  dsimp only
  rw [width_eq]
  refine ⟨z,transport (eqs_ok _ _ hz) (ineqs_ok _ _) run,nn,?_⟩
  intro p hp
  obtain ⟨i,hi,ha'⟩ := List.any_eq_true.mp (Array.all_eq_true'.mp ha p (by simpa using hp))
  have h' := original (m := x.model) (pos i hi).1
  exact ⟨i,h'.1,(pos i hi).2,by rw [h'.2]; exact ha'⟩

open Batches.Sparse.Tree

def visit (x : Witness) :=
  let m := x.model
  let idx := directory m.allowed
  let a := eqs m idx
  let b := ineqs m idx
  Sorted.walk 13 (width m) a.size x.multipliers.toList 0 (a.toList ++ b.toList) .nil

def arithmetic (x : Witness) (js : List ℕ) : Bool :=
  (visit x).any fun t => Fast.nn t && js.all fun i =>
    i < 10 * (nested x.model.allowed).size && 0 < get 13 t i

theorem checked {x : Witness} {js : List ℕ} (bound : width x.model ≤ 2^13)
    (h : arithmetic x js = true) : Good x js := by
  unfold arithmetic at h
  cases hr : visit x with
  | none => simp [hr] at h
  | some t =>
    simp only [hr,Option.any_some,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    refine ⟨vector 13 (width x.model) t,Sorted.checked bound hr,?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp
        (show v ∈ (List.range (width x.model)).map (get 13 t) by simpa [vector] using hv)
      exact Fast.nn_get h.1 _ _
    · intro i hi
      obtain ⟨hb,hp⟩ := h.2 i hi
      rw [at_vector (original (m := x.model) hb).1]
      exact ⟨hb,hp⟩

end FivePointMonotone.Solutions.Orders.Batches.Planes
