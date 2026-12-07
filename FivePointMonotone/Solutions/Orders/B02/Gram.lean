import FivePointMonotone.Solutions.Orders.B02.Sparse
import FivePointMonotone.Solutions.Orders.B02.Core
import FivePointMonotone.Solutions.Orders.Cuts

namespace FivePointMonotone.Solutions.Orders.Batches.Gram
open Std HashMap OrderCertificate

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

/-- The four transpositions of edges under reversal of the five vertices.
The two remaining edges are fixed. -/
def swaps : List (Fin 10 × Fin 10) := [(0,9),(1,8),(2,6),(4,7)]

def asymmetric (q : RankOrder) : Bool :=
  swaps.any fun (i,j) => q[i.val]! != q[j.val]!

def broken (m : Mask) : Bool :=
  swaps.any fun (i,j) => m.testBit i != m.testBit j

/-- An unequal pair of ranks separates at the cut immediately after
the smaller rank. Only one such cut is needed for the whole claim. -/
theorem separating {q : RankOrder} (hs : q.size = 10) (h : asymmetric q = true) :
    ∃ c ∈ chain q, broken c = true := by
  obtain ⟨⟨i,j⟩,hij,ne⟩ := List.any_eq_true.mp h
  change (q[i.val]! != q[j.val]!) = true at ne
  have uneq := bne_iff_ne.mp ne
  let n := min q[i.val]! q[j.val]! + 1
  have upper : q[i.val]! ≤ q.foldl max 0 := by
    have hn : q ≠ #[] := by intro e; simp [e] at hs
    rw [Array.foldl_max_eq_max hn,getElem!_pos q i.val (by omega)]
    exact Array.le_max_of_mem (Array.getElem_mem _)
  refine ⟨Rank.cut q n,?_,List.any_eq_true.mpr ⟨(i,j),hij,?_⟩⟩
  · rw [Rank.chain_eq]
    exact List.mem_toArray.mpr (List.mem_map.mpr ⟨n,List.mem_range.mpr (by unfold n; omega),rfl⟩)
  · apply bne_iff_ne.mpr
    intro e
    have same : ((Rank.cut q n).testBit i = true ↔ (Rank.cut q n).testBit j = true) :=
      by rw [show (Rank.cut q n).testBit i = (Rank.cut q n).testBit j from e]
    rw [Rank.cut_bit,Rank.cut_bit] at same
    unfold n at same
    omega

theorem invariant (p : Claim) : asymmetric (oriented p) = asymmetric p.ranks := by
  rcases p with ⟨q,b⟩
  cases b
  · rfl
  have e : oriented ⟨q,true⟩ =
      #[q[9]!,q[8]!,q[6]!,q[3]!,q[7]!,q[5]!,q[2]!,q[4]!,q[1]!,q[0]!] := by
    have rev : (edges.map fun (i,j) => edge (4-i) (4-j)) = [9,8,6,3,7,5,2,4,1,0] := by decide
    have eq := congrArg (List.map (fun i => q[i]!)) rev
    simpa [oriented,List.map_map,Function.comp_def] using congrArg List.toArray eq
  rw [e]
  simp [asymmetric,swaps]
  grind

def diff (w : Witness) (a b : ℕ) : Bool :=
  w.claims.all (fun p => asymmetric p.ranks) a b

lemma combine {w : Witness} {a b c : ℕ} (x : diff w a b = true) (y : diff w b c = true) :
    diff w a c = true := by
  unfold diff at *
  rw [Array.all_iff_forall] at *
  intro i hi h
  by_cases e : i < b
  · exact x i hi ⟨h.1,e⟩
  · exact y i hi ⟨le_of_not_gt e,h.2⟩

theorem different {w : Witness} {n : ℕ} (h : w.claims.size = n) (d : diff w 0 n = true) :
    w.claims.all (fun p => asymmetric (oriented p)) = true := by
  rw [← h] at d
  simp only [invariant]
  exact d

/-- The remaining equations may be arbitrary. Their only relevant property
is that they are appended after the Gram block. -/
def afterGram (m : Model) (start : Array Row) : Array Row := Id.run do
  let ms := m.allowed
  let ds := ms.filter (· != full)
  let x := fun c e => (maskIndex ms).getD c 0 * 10 + e
  let z := fun d e => ms.size * 10 + x d e
  let mut eqs := start
  if !m.gramOnly then
    for (i,j,k) in triples do
      for s in exteriors i j k do
        let mut terms := #[]
        for (t,e,sgn) in variants i j k do
          for d in ds do
            if !hasEdge d (edge t s) then
              terms := terms.push (z d e,sgn)
        eqs := eqs.push (normalized terms)
    for e in [0:10] do
      eqs := eqs.push ((#[(x 0 e,-1)] : Row) ++ ds.map (fun c => (z c e,1)))
  return eqs

set_option maxHeartbeats 1500000 in
theorem equations (m : Model) : (twoSystem m).eqs =
    afterGram m ((rows m.allowed (locate m.allowed) id).map normalized) := by
  rw [← mapping,← index]
  cases h : m.gramOnly <;> simp only [twoSystem,afterGram,h,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem extend {α : Type} (l : List α) (f : Array Row → α → Id (Array Row))
    (start : Array Row) (h : ∀ z a, ∃ tail, Id.run (f z a) = z ++ tail) :
    ∃ tail, Id.run (l.foldlM f start) = start ++ tail := by
  induction l generalizing start with
  | nil => exact ⟨#[],by simp⟩
  | cons a l ih =>
    obtain ⟨t,he⟩ := h start a
    obtain ⟨u,hu⟩ := ih (start ++ t)
    refine ⟨t ++ u,?_⟩
    change Id.run (l.foldlM f (Id.run (f start a))) = _
    rw [he,hu,Array.append_assoc]

private theorem last {x y : Array Row} (z : Array Row)
    (h : ∃ t, x = y ++ t) : ∃ t, x ++ z = y ++ t := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t ++ z,Array.append_assoc⟩

private theorem one (x : Array Row) (r : Row) : ∃ t, x.push r = x ++ t := ⟨#[r],rfl⟩

theorem later (m : Model) (start : Array Row) :
    ∃ tail, afterGram m start = start ++ tail := by
  cases h : m.gramOnly
  · simp [afterGram,h]
    apply last
    apply extend
    intro z a
    apply extend
    intro y b
    exact one y _
  · exact ⟨#[],by simp [afterGram,h]⟩

/-- The witness may come from the larger two-factor system. The prefix
lemma ensures that all coefficients and original guard conditions agree. -/
lemma from_prefix {m : Model} {weights : Array Entry} {out : Array ℤ} (ht : m.three = false)
    (used : weights.all (fun e => e.1 < 25) = true)
    (h : replayResidual (axes m.allowed).size (rows m.allowed (locate m.allowed) id) #[]
      weights = some out) :
    replayResidual (buildSystem m).axes.size (buildSystem m).eqs (buildSystem m).ineqs
      weights = some out := by
  have size : (rows m.allowed (locate m.allowed) id).size = 25 := by
    have v : vertices = [0,1,2,3,4] := by decide
    simp only [rows,v,List.forIn_cons,List.forIn_nil,Bind.bind,Pure.pure,Id.run,
      Array.size_push,Array.size_empty]
  have ha : (twoSystem m).axes = axes m.allowed := by
    cases ho : m.gramOnly <;> simp only [twoSystem,ho,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] <;> rfl
  rw [buildSystem,ite_eq_right (by simp [ht]),ha,equations]
  let front := (rows m.allowed (locate m.allowed) id).map normalized
  have hs : front.size = 25 := by simpa only [front,Array.size_map] using size
  obtain ⟨tail,he⟩ := later m front
  have h' := Sparse.replay_normalized h
  rw [Array.map_empty] at h'
  rw [he]
  refine Eq.trans (Sparse.replay_prefix (n := 25) _ _ ?_ ?_ ?_ ?_) h'
  · simp only [Array.size_append,hs]; omega
  · exact hs.ge
  · intro i hi
    have hx : i < front.size := by omega
    rw [getElem!_pos (front ++ tail) i (by simp; omega),Array.getElem_append_left hx,
      getElem!_pos front i hx]
  · simpa only [← Array.all_toList,List.all_eq_true,decide_eq_true_eq] using used

open Sparse.Tree

def positiveAxes (ms : Array Mask) (t : Sparse.Tree) : List Axis :=
  (List.range (axes ms).size).filterMap fun i =>
    if 0 < get 9 t i then some (axes ms)[i]! else none

/-- Test every asymmetric mask once. For the two exceptional witnesses
the signed combination is different and we can test their sole claims directly. -/
def covers (w : Witness) (t : Sparse.Tree) : Bool :=
  let ms := w.model.allowed
  let pos := positiveAxes ms t
  ((List.range (axes ms).size).all fun i => 0 ≤ get 9 t i) &&
    ((ms.all fun c => !broken c || pos.any fun a => a.c == c && a.d.isNone) ||
      w.claims.all fun p => pos.any (axisActive (oriented p)))

def score (w : Witness) : Bool :=
  let ms := w.model.allowed
  match replay 9 (axes ms).size (rows ms (locate ms) id) #[] w.multipliers with
  | none => false
  | some t => covers w t

theorem positive {w : Witness} (ht : w.model.three = false)
    (bound : (axes w.model.allowed).size ≤ 2^9)
    (used : w.multipliers.all (fun e => e.1 < 25) = true)
    (ok : score w = true) (hd : w.claims.all (fun p => asymmetric (oriented p)) = true)
    (scope : ∀ p ∈ w.claims.toList, within w.model p = true) : PositiveResidual w := by
  let ms := w.model.allowed
  unfold score at ok
  dsimp only at ok
  generalize hr : replay 9 (axes w.model.allowed).size
    (rows w.model.allowed (locate w.model.allowed) id) #[] w.multipliers = o at ok
  cases o with
  | none => contradiction
  | some t =>
    have raw := replay_eq bound (rows ms (locate ms) id) #[] w.multipliers
    rw [hr,Option.map_some] at raw
    refine ⟨_,from_prefix ht used raw,?_,?_⟩
    change covers w t = true at ok
    obtain ⟨hn,_⟩ := Bool.and_eq_true_iff.mp ok
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show z ∈ (List.range (axes ms).size).map (get 9 t) by
        simpa [vector,ms] using hz)
      exact of_decide_eq_true (List.all_eq_true.mp hn i hi)
    · intro p hp
      change covers w t = true at ok
      have act : (positiveAxes ms t).any (axisActive (oriented p)) = true := by
        rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with hl|hp'
        · have d := Array.all_eq_true'.mp hd p (by simpa using hp)
          have h := scope p hp
          simp only [within,supportedClaim,validRank,Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨c,hc,br⟩ := separating h.2.1.1.1.1 d
          have mem := Array.all_eq_true'.mp h.2.1.2 c hc
          have good := Array.all_eq_true'.mp hl c (Array.contains_iff_mem.mp mem)
          simp only [br,Bool.not_true,Bool.false_or] at good
          obtain ⟨a,ha,ea⟩ := List.any_eq_true.mp good
          simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ea
          exact List.any_eq_true.mpr ⟨a,ha,by simp [axisActive,ea.1,ea.2,hc]⟩
        · exact Array.all_eq_true'.mp hp' p (by simpa using hp)
      obtain ⟨a,ha,ok'⟩ := List.any_eq_true.mp act
      obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp ha
      have haxes : (buildSystem w.model).axes = axes ms := by
        cases ho : w.model.gramOnly <;> simp only [buildSystem,ht,twoSystem,ho,Bool.not_false,
          Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> rfl
      split at he
      · rename_i pos
        obtain rfl := Option.some.inj he
        have lt := List.mem_range.mp hi
        refine ⟨i,by rw [haxes]; exact lt,?_,by rw [haxes]; exact ok'⟩
        rwa [at_vector lt]
      · contradiction

end FivePointMonotone.Solutions.Orders.Batches.Gram
