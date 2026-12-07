import FivePointMonotone.Solutions.Main.M3.Counting
import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Main.Prefixes
open OrderCertificate FivePointMonotone.Solutions.Orders
open Enumeration Enumeration.Bitmap

/- In a weak order every proper prefix is the set of edges strictly below
some edge. This description only uses pairwise comparisons, so the same
test can be run on all orders at once. Equal ranks are never separated. -/

def recognizes (q : RankOrder) (e : Fin 10) (c : Mask) : Bool :=
  c < 2^10 && (List.finRange 10).all fun i =>
    c.testBit i.val == decide (q[i.val]! < q[e.val]!)

lemma recognizes_iff (q : RankOrder) (e : Fin 10) (c : Mask) :
    recognizes q e c = true ↔ Rank.cut q q[e.val]! = c := by
  simp only [recognizes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies,beq_iff_eq]
  constructor
  · rintro ⟨bound,h⟩
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Rank.cut_bit]
    by_cases hi : i < 10
    · rw [h ⟨i,hi⟩,decide_eq_true_eq]
      simp [hi]
    · rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hi]
  · rintro rfl
    constructor
    · by_contra! h
      obtain ⟨i,hi,yes⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
      exact (Nat.not_lt_of_ge hi) ((Rank.cut_bit _ _ _).mp yes).1
    · intro i
      apply Bool.eq_iff_iff.mpr
      rw [Rank.cut_bit,decide_eq_true_eq]
      simp [i.isLt]

def fits (ms : List Mask) (q : RankOrder) : Bool :=
  ms.contains full && (List.finRange 10).all fun e => ms.any (recognizes q e)

/-- The test is exact, even for gaps in the ranks. -/
theorem fits_iff (ms : List Mask) (q : RankOrder) :
    fits ms q = true ↔ ∀ c ∈ chain q, c ∈ ms := by
  simp only [fits,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,List.mem_finRange,
    true_implies,List.any_eq_true,recognizes_iff]
  constructor
  · rintro ⟨last,h⟩ c hc
    obtain ⟨n,_,rfl⟩ := Triple.active.mp hc
    by_cases ex : ∃ i : Fin 10, n ≤ q[i.val]!
    · let S := (Finset.univ : Finset (Fin 10)).filter fun i => n ≤ q[i.val]!
      have ne : S.Nonempty := by simpa [S,Finset.Nonempty] using ex
      obtain ⟨e,he,least⟩ := Finset.exists_min_image S (fun i => q[i.val]!) ne
      have hn := (Finset.mem_filter.mp he).2
      have eq : Rank.cut q n = Rank.cut q q[e.val]! := by
        apply Nat.eq_of_testBit_eq
        intro i
        apply Bool.eq_iff_iff.mpr
        rw [Rank.cut_bit,Rank.cut_bit]
        refine ⟨fun h => ⟨h.1,h.2.trans_le hn⟩,fun h => ⟨h.1,?_⟩⟩
        exact lt_of_not_ge fun ge =>
          (not_le_of_gt h.2) (least ⟨i,h.1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩))
      obtain ⟨_,mem,rfl⟩ := h e
      rwa [eq]
    · have eq : Rank.cut q n = full := by
        apply Nat.eq_of_testBit_eq
        intro i
        change _ = (2^10-1 : ℕ).testBit i
        apply Bool.eq_iff_iff.mpr
        rw [Rank.cut_bit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
        exact ⟨And.left,fun hi => ⟨hi,lt_of_not_ge fun ge => ex ⟨⟨i,hi⟩,ge⟩⟩⟩
      rwa [eq]
  · intro h
    refine ⟨h _ (Batches.Endpoints.top q),fun e => ⟨_,h _ ?_,rfl⟩⟩
    obtain ⟨n,hn,eq⟩ := Triple.active.mp (Batches.Endpoints.top q)
    have lt : q[e.val]! < n := by
      have bit : (Rank.cut q n).testBit e.val = true := by
        rw [eq]
        change (2^10-1 : ℕ).testBit e.val = true
        simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using e.isLt
      exact ((Rank.cut_bit _ _ _).mp bit).2
    exact Triple.active.mpr ⟨_,lt.trans hn,rfl⟩

def atEdge (b : Bool) (e : Fin 10) := if b then Rank.revEdge e else e

def word (b : Bool) (e : Fin 10) (c : Mask) :=
  if c < 2^10 then allOf (List.finRange 10) fun i =>
    let col := packed.lt (atEdge b i) (atEdge b e)
    if c.testBit i.val then col else wide ^^^ col
  else 0

def supported (ms : List Mask) (b : Bool) :=
  if ms.contains full then allOf (List.finRange 10) fun e => anyOf ms (word b e)
  else 0

def covered (tables : List (List Mask)) (q : RankOrder) : Bool :=
  tables.any fun ms => fits ms q || fits ms (opposite q)

def hits (tables : List (List Mask)) :=
  anyOf tables fun ms => supported ms false ||| supported ms true

variable {k : ℕ}

lemma get_oriented (b : Bool) (q : RankOrder) (i : Fin 10) :
    (oriented ⟨q,b⟩)[i.val]! = q[(atEdge b i).val]! := by
  cases b
  · rfl
  · exact Rank.op_get q i

lemma word_bit (hk : k < raw.length) (b : Bool) (e : Fin 10) (c : Mask) :
    (word b e c).testBit k = recognizes (oriented ⟨raw[k],b⟩) e c := by
  unfold word recognizes
  split
  · rename_i h
    simp only [h,decide_true,Bool.true_and]
    apply all_bit hk
    intro i _
    simp only [get_oriented]
    cases c.testBit i.val <;>
      simp [Nat.testBit_xor,wide_bit hk,lt_bit hk (atEdge b i).isLt (atEdge b e).isLt]
  · rename_i h
    simp only [h,decide_false,Bool.false_and,Nat.zero_testBit]

lemma supported_bit (hk : k < raw.length) (ms : List Mask) (b : Bool) :
    (supported ms b).testBit k = fits ms (oriented ⟨raw[k],b⟩) := by
  unfold supported fits
  split
  · rename_i h
    rw [h,Bool.true_and]
    exact all_bit hk fun e _ => any_bit fun c _ => word_bit hk b e c
  · rename_i h
    rw [Bool.eq_false_iff.mpr h,Bool.false_and,Nat.zero_testBit]

theorem hits_bit (hk : k < raw.length) (tables : List (List Mask)) :
    (hits tables).testBit k = covered tables raw[k] := by
  apply any_bit
  intro ms _
  rw [Nat.testBit_or,supported_bit hk,supported_bit hk]
  rfl

def leftOver (tables : List (List Mask)) (q : RankOrder) :=
  !(covered tables q || Balance.ruledOut q)

theorem leftOver_bit (hk : k < raw.length) (tables : List (List Mask)) :
    (wide ^^^ (hits tables ||| anyOf Balance.choices Balance.rejected)).testBit k =
      leftOver tables raw[k] := by
  rw [Nat.testBit_xor,wide_bit hk,Nat.testBit_or,hits_bit hk,
    any_bit (g := Balance.obstruction raw[k]) (fun a _ => Balance.rejected_bit hk a)]
  simp [leftOver,Balance.ruledOut]

end FivePointMonotone.Solutions.Main.Prefixes
