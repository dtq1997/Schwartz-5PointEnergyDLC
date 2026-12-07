import FivePointMonotone.TaskStatements.Orders
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Dedup

namespace FivePointMonotone.Solutions.Orders.Batches.Sparse
open Std HashMap

/-! Remove hash evaluation from proofs of integer replay. The executable checker
visits every stored entry, even a zero entry at an out-of-range index. -/

def coeff (l : List Entry) (j : ℕ) : ℤ :=
  (l.map fun e => if e.1 = j then e.2 else 0).sum

@[simp] theorem cons (a : ℕ) (c : ℤ) (l : List Entry) (j : ℕ) :
    coeff ((a,c) :: l) j = (if a = j then c else 0) + coeff l j := by simp [coeff]

private def bump (m : HashMap ℕ ℤ) (e : Entry) := m.insert e.1 (m.getD e.1 0 + e.2)

private theorem get (l : List Entry) (m : HashMap ℕ ℤ) (j : ℕ) :
    (l.foldl bump m).getD j 0 = m.getD j 0 + coeff l j := by
  induction l generalizing m with
  | nil => simp [coeff]
  | cons e l ih =>
    obtain ⟨i,c⟩ := e
    rw [List.foldl_cons,ih,cons,bump,getD_insert]
    by_cases h : i = j <;> simp [h,add_assoc]

private theorem entries (r : Row) : (normalized r).toList =
    (r.toList.foldl bump (∅ : HashMap ℕ ℤ)).toList.filter (·.2 != 0) := by
  simp [normalized,Array.foldl_toList]
  rfl

/-- An exact membership test, including coefficients that cancel. -/
theorem mem (r : Row) (j : ℕ) (c : ℤ) :
    (j,c) ∈ (normalized r).toList ↔ coeff r.toList j = c ∧ c ≠ 0 := by
  rw [entries,List.mem_filter,mem_toList_iff_getElem?_eq_some]
  have h := get r.toList (∅ : HashMap ℕ ℤ) j
  rw [getD_empty,zero_add,getD_eq_getD_getElem?] at h
  rw [← h]
  cases (r.toList.foldl bump (∅ : HashMap ℕ ℤ))[j]? <;> simp
  grind

private theorem absent {l : List Entry} {j : ℕ}
    (h : ∀ e ∈ l, e.1 ≠ j) : coeff l j = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i,c⟩ := e
    rw [cons,ite_eq_right (h (i,c) List.mem_cons_self),zero_add]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem unique {l : List Entry} {j : ℕ} {c : ℤ}
    (hd : l.Pairwise fun a b => (a.1 == b.1) = false) (h : (j,c) ∈ l) :
    coeff l j = c := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨i,v⟩ := e
    obtain ⟨hn,ht⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp h with he | he
    · cases he
      rw [cons,ite_eq_left rfl,absent (fun a ha => (ne_of_beq_false (hn a ha)).symm),add_zero]
    · rw [cons,ite_eq_right (ne_of_beq_false (hn _ he)),zero_add,ih ht he]

theorem preserved (r : Row) (j : ℕ) : coeff (normalized r).toList j = coeff r.toList j := by
  by_cases h : coeff r.toList j = 0
  · rw [h]
    apply absent
    rintro ⟨i,c⟩ hc rfl
    obtain ⟨he,ne⟩ := (mem r _ _).mp hc
    exact ne (he.symm.trans h)
  · refine unique ?_ ((mem r _ _).mpr ⟨rfl,h⟩)
    rw [entries]
    exact distinct_keys_toList.filter _

def Fits (width : ℕ) (l : List Entry) := ∀ e ∈ l, e.1 < width

theorem support_iff (width : ℕ) (r : Row) :
    Fits width (normalized r).toList ↔ ∀ j ≥ width, coeff r.toList j = 0 := by
  constructor
  · intro h j hj
    by_contra hn
    exact (Nat.not_lt.mpr hj) (h _ ((mem r _ _).mpr ⟨rfl,hn⟩))
  · rintro h ⟨j,c⟩ hc
    obtain ⟨he,ne⟩ := (mem r _ _).mp hc
    exact Nat.lt_of_not_ge fun hj => ne (he.symm.trans (h j hj))

theorem fits {width : ℕ} {r : Row} (h : Fits width r.toList) :
    Fits width (normalized r).toList :=
  (support_iff _ _).mpr fun _ hj => absent fun e he => (Nat.lt_of_lt_of_le (h e he) hj).ne

def add (k : ℤ) (z : Array ℤ) (e : Entry) := z.modify e.1 (· + e.2*k)

private lemma size (l : List Entry) (k : ℤ) (z : Array ℤ) :
    (l.foldl (add k) z).size = z.size := by
  induction l generalizing z with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons,ih,add,Array.size_modify]

private lemma at_index (l : List Entry) (k : ℤ) (z : Array ℤ) (j : ℕ) (hj : j < z.size) :
    (l.foldl (add k) z)[j]! = z[j]! + coeff l j * k := by
  induction l generalizing z with
  | nil => simp [coeff]
  | cons e l ih =>
    obtain ⟨i,c⟩ := e
    have h : j < (add k z (i,c)).size := by simpa [add]
    rw [List.foldl_cons,ih _ h,getElem!_pos (add k z (i,c)) j h,getElem!_pos z j hj,cons]
    simp only [add,Array.getElem_modify]
    split <;> ring

/-- Integer accumulation ignores the order chosen by the hash table. -/
theorem update (r : Row) (k : ℤ) (z : Array ℤ) :
    (normalized r).toList.foldl (add k) z = r.toList.foldl (add k) z := by
  apply Array.ext
  · rw [size,size]
  · intro j h g
    have hj : j < z.size := by rwa [size] at h
    rw [← getElem!_pos ((normalized r).toList.foldl (add k) z) j h,
      ← getElem!_pos (r.toList.foldl (add k) z) j g,at_index _ _ _ _ hj,
      at_index _ _ _ _ hj,preserved]

/- The two loops below follow Replay.lean. As in B05, we expose the state
of an early return so the failure branch is part of the theorem. -/

private abbrev State := Option (Option (Array ℤ)) × Array ℤ

private def step (w : ℕ) (k : ℤ) (e : Entry) (s : State) : Id (ForInStep State) :=
  if e.1 ≥ w then pure (.done (some none,s.2))
  else pure (.yield (none,add k s.2 e))

private theorem run_entries (w : ℕ) (k : ℤ) (l : List Entry) (z : Array ℤ) :
    (Fits w l ∧ forIn l (none,z) (step w k) = (none,l.foldl (add k) z)) ∨
    (¬Fits w l ∧ ∃ a, forIn l (none,z) (step w k) = (some none,a)) := by
  induction l generalizing z with
  | nil => exact Or.inl ⟨by simp [Fits],rfl⟩
  | cons e l ih =>
    rw [List.forIn_cons]
    by_cases h : e.1 ≥ w
    · exact Or.inr ⟨fun hl => (Nat.not_lt.mpr h) (hl e List.mem_cons_self),
        z,by simp [step,h,Bind.bind,Pure.pure]⟩
    have he := Nat.lt_of_not_le h
    simp only [step,h,↓reduceIte,pure_bind,List.foldl_cons]
    simpa only [Fits,List.forall_mem_cons,he,true_and] using ih (add k z e)

private def run (w : ℕ) (eqs ineqs : Array Row) (l : List Entry)
    (z : Array ℤ) (s : Array Bool) : Option (Array ℤ) := Id.run do
  let mut residual := z
  let mut seen := s
  for (i,v) in l do
    if i >= seen.size || seen[i]! || v == 0 then return none
    seen := seen.set! i true
    let (row,k) ←
      if i < eqs.size then pure (eqs[i]!,v)
      else if v > 0 then pure (ineqs[i-eqs.size]!,-v)
      else return none
    for (j,c) in row do
      if j >= w then return none
      residual := residual.modify j (·+c*k)
  return some residual

private theorem from_array (w : ℕ) (eqs ineqs : Array Row) (weights : Array Entry) :
    replayResidual w eqs ineqs weights =
      run w eqs ineqs weights.toList (Array.replicate w 0)
        (Array.replicate (eqs.size+ineqs.size) false) := by
  unfold replayResidual run
  simp only [Array.forIn_toList]

private def advance (w : ℕ) (row : Row) (k : ℤ) (z : Array ℤ)
    (next : Array ℤ → Option (Array ℤ)) : Option (Array ℤ) :=
  let a := Id.run (forIn row (none,z) (step w k))
  match a.1 with
  | some r => r
  | none => next a.2

private theorem run_cons (w : ℕ) (eqs ineqs : Array Row) (i : ℕ) (v : ℤ)
    (l : List Entry) (z : Array ℤ) (s : Array Bool) :
    run w eqs ineqs ((i,v)::l) z s =
      if (decide (i ≥ s.size) || s[i]! || v == 0) then none else
      let next := fun a => run w eqs ineqs l a (s.set! i true)
      if i < eqs.size then advance w eqs[i]! v z next
      else if v > 0 then advance w ineqs[i-eqs.size]! (-v) z next
      else none := by
  unfold run
  simp only [List.forIn_cons]
  cases h : (decide (i ≥ s.size) || s[i]! || v == 0)
  · by_cases hi : i < eqs.size
    · simp only [Bool.false_eq_true,↓reduceIte,hi,Bind.bind,Pure.pure]
      unfold advance step add
      simp only [Id.run,Pure.pure]
      cases (forIn (m := Id) eqs[i]! (none,z) fun x st =>
        (if x.1 ≥ w then ForInStep.done (some none,st.2)
         else ForInStep.yield (none,st.2.modify x.1 fun t => t + x.2 * v) : Id _)).1 <;> rfl
    · by_cases hv : v > 0
      · simp only [Bool.false_eq_true,↓reduceIte,hi,hv,Bind.bind,Pure.pure]
        unfold advance step add
        simp only [Id.run,Pure.pure]
        cases (forIn (m := Id) ineqs[i-eqs.size]! (none,z) fun x st =>
          (if x.1 ≥ w then ForInStep.done (some none,st.2)
           else ForInStep.yield (none,st.2.modify x.1 fun t => t + x.2 * (-v)) : Id _)).1 <;> rfl
      · simp only [Bool.false_eq_true,↓reduceIte,hi,hv]; rfl
  · simp only [↓reduceIte]; rfl

private theorem advance_iff (w : ℕ) (r : Row) (k : ℤ) (z : Array ℤ)
    (next : Array ℤ → Option (Array ℤ)) (out : Array ℤ) :
    advance w r k z next = some out ↔
      Fits w r.toList ∧ next (r.toList.foldl (add k) z) = some out := by
  unfold advance
  rw [← Array.forIn_toList]
  rcases run_entries w k r.toList z with ⟨h,eq⟩ | ⟨h,a,eq⟩ <;> simp [eq,h,Id.run]

/-- A hash-free representative if a row must be materialized, for instance
when threeSystem drops empty rows before assigning row numbers. -/
def collapse (r : Row) : Row :=
  (((r.toList.map fun e => (e.1,coeff r.toList e.1)).filter (·.2 != 0)).dedup).toArray

theorem perm (r : Row) : (normalized r).toList.Perm (collapse r).toList := by
  have nd : (normalized r).toList.Nodup := by
    rw [entries]
    apply List.Nodup.filter
    exact distinct_keys_toList.imp fun {a b} h e => (ne_of_beq_false h) (congrArg Prod.fst e)
  rw [collapse,List.toList_toArray,List.perm_ext_iff_of_nodup nd (List.nodup_dedup _)]
  rintro ⟨j,c⟩
  rw [mem,List.mem_dedup,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨hc,ne⟩
    have ex : ∃ e ∈ r.toList, e.1 = j := by
      by_contra! h
      exact ne (hc.symm.trans (absent h))
    obtain ⟨e,he,h⟩ := ex
    exact ⟨⟨e,he,by rw [h,hc]⟩,by simpa using ne⟩
  · rintro ⟨⟨e,_,he⟩,ne⟩
    cases he
    exact ⟨rfl,by simpa using ne⟩

theorem isEmpty (r : Row) : (normalized r).isEmpty = (collapse r).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.isEmpty_iff_size_eq_zero,Array.isEmpty_iff_size_eq_zero]
  have h : (normalized r).size = (collapse r).size := by simpa using (perm r).length_eq
  rw [h]

/-- The comparison only matters when the row on the left is admissible. -/
def Refines (w : ℕ) (f g : Row → Row) : Prop :=
  ∀ r, Fits w (f r).toList → Fits w (g r).toList ∧
    ∀ k z, (g r).toList.foldl (add k) z = (f r).toList.foldl (add k) z

private lemma at_row {f : Row → Row} (hf : f #[] = #[]) (rs : Array Row) (i : ℕ) :
    (rs.map f)[i]! = f rs[i]! := by
  by_cases h : i < rs.size
  · rw [getElem!_pos (rs.map f) i (by simpa),Array.getElem_map,getElem!_pos rs i h]
  · rw [getElem!_neg (rs.map f) i (by simpa using h),getElem!_neg rs i h]
    exact hf.symm

private theorem replay_aux {w : ℕ} {f g : Row → Row} (hf : f #[] = #[]) (hg : g #[] = #[])
    (h : Refines w f g) (eqs ineqs : Array Row) (l : List Entry)
    (z : Array ℤ) (s : Array Bool) (out : Array ℤ) :
    run w (eqs.map f) (ineqs.map f) l z s = some out →
      run w (eqs.map g) (ineqs.map g) l z s = some out := by
  induction l generalizing z s with
  | nil => exact id
  | cons e l ih =>
    obtain ⟨i,v⟩ := e
    simp only [run_cons,Array.size_map,at_row hf,at_row hg]
    split
    · exact id
    have go (r : Row) (k : ℤ) :
        advance w (f r) k z (fun a => run w (eqs.map f) (ineqs.map f) l a (s.set! i true)) =
          some out →
        advance w (g r) k z (fun a => run w (eqs.map g) (ineqs.map g) l a (s.set! i true)) =
          some out := by
      rw [advance_iff,advance_iff]
      rintro ⟨hr,ht⟩
      obtain ⟨hr',he⟩ := h r hr
      rw [he]
      exact ⟨hr',ih _ _ ht⟩
    split
    · exact go _ _
    split
    · exact go _ _
    · exact id

theorem replay_map {w : ℕ} {f g : Row → Row} (hf : f #[] = #[]) (hg : g #[] = #[])
    (h : Refines w f g) (eqs ineqs : Array Row) (weights : Array Entry) (out : Array ℤ) :
    replayResidual w (eqs.map f) (ineqs.map f) weights = some out →
    replayResidual w (eqs.map g) (ineqs.map g) weights = some out := by
  simp only [from_array,Array.size_map]
  exact replay_aux hf hg h _ _ _ _ _ _

private theorem empty : normalized #[] = #[] := by
  apply Array.toList_inj.mp
  simp [entries]

/-- Replaying raw terms successfully suffices. No hypotheses on the
shape of the row, the multipliers or the active coordinates are needed. -/
theorem replay_normalized {w : ℕ} {eqs ineqs : Array Row} {weights : Array Entry}
    {out : Array ℤ} (h : replayResidual w eqs ineqs weights = some out) :
    replayResidual w (eqs.map normalized) (ineqs.map normalized) weights = some out := by
  have ref : Refines w id normalized := fun r hr => ⟨fits hr,update r⟩
  apply replay_map rfl empty ref
  simpa using h

/-- Keep every in-range term, including repetitions. Only for an out-of-range
index do we have to inspect its total coefficient. A nonzero total must still
trigger the original checker's rejection. -/
def prune (w : ℕ) (r : Row) : Row :=
  r.filter fun e => decide (e.1 < w) || coeff r.toList e.1 != 0

private theorem filter_coeff (p : ℕ → Bool) (l : List Entry) (j : ℕ) :
    coeff (l.filter fun e => p e.1) j = if p j then coeff l j else 0 := by
  induction l with
  | nil => simp [coeff]
  | cons e l ih =>
    obtain ⟨i,c⟩ := e
    by_cases hi : i = j
    · subst i
      cases h : p j <;> simp [h,ih]
    · cases h : p i <;> simp [h,ih,hi]

theorem prune_coeff (w : ℕ) (r : Row) (j : ℕ) :
    coeff (prune w r).toList j = coeff r.toList j := by
  rw [prune,Array.toList_filter,filter_coeff (fun i => decide (i < w) || coeff r.toList i != 0)]
  by_cases h : coeff r.toList j = 0 <;> simp [h]

theorem prune_fits (w : ℕ) (r : Row) :
    Fits w (prune w r).toList ↔ Fits w (normalized r).toList := by
  rw [prune,Array.toList_filter,support_iff]
  constructor
  · intro h j hj
    by_contra hc
    apply hc
    refine absent ?_
    rintro ⟨i,c⟩ he rfl
    exact (Nat.not_lt.mpr hj) (h _ (List.mem_filter.mpr ⟨he,by simp [hc]⟩))
  · intro h e he
    have keep := (List.mem_filter.mp he).2
    by_contra hn
    simp [hn,h _ (Nat.le_of_not_gt hn)] at keep

private lemma same_update (w : ℕ) (r : Row) (k : ℤ) (z : Array ℤ) :
    (normalized r).toList.foldl (add k) z = (prune w r).toList.foldl (add k) z := by
  rw [update]
  apply Array.ext
  · rw [size,size]
  · intro j h g
    have hj : j < z.size := by rwa [size] at h
    rw [← getElem!_pos (r.toList.foldl (add k) z) j h,
      ← getElem!_pos ((prune w r).toList.foldl (add k) z) j g,at_index _ _ _ _ hj,
      at_index _ _ _ _ hj,prune_coeff]

/-- Hash-free replay with *exactly* the same result, even on malformed data. -/
theorem replay_eq (w : ℕ) (eqs ineqs : Array Row) (weights : Array Entry) :
    replayResidual w (eqs.map normalized) (ineqs.map normalized) weights =
      replayResidual w (eqs.map (prune w)) (ineqs.map (prune w)) weights := by
  have emp : prune w #[] = #[] := by simp [prune]
  apply Option.ext
  intro out
  exact ⟨replay_map empty emp (fun r h =>
    ⟨(prune_fits w r).mpr h,fun k z => (same_update w r k z).symm⟩) _ _ _ _,
    replay_map emp empty (fun r h =>
      ⟨(prune_fits w r).mp h,same_update w r⟩) _ _ _ _⟩

/-- Width one. Two opposite entries at index one cancel exactly. Raw
replay rejects the first one before reaching the cancellation. -/
theorem cancellation :
    let rows : Array Row := #[#[(1,1),(1,-1)]]
    replayResidual 1 rows #[] #[(0,1)] = none ∧
      replayResidual 1 (rows.map normalized) #[] #[(0,1)] = some #[0] := by
  dsimp only
  constructor
  · decide +kernel
  · rw [show (#[] : Array Row) = #[].map normalized by simp,replay_eq]
    decide +kernel

end FivePointMonotone.Solutions.Orders.Batches.Sparse
