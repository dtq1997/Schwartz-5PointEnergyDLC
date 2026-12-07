import FivePointMonotone.Solutions.Main.M3.Balance
import FivePointMonotone.Solutions.Orders.B01
import FivePointMonotone.Solutions.Orders.B03

namespace FivePointMonotone.Solutions.Main.Balance

open FivePointMonotone.Geometry OrderCertificate FivePointMonotone.Solutions.Orders
open Enumeration Enumeration.Bitmap

/-! Count the two exclusions on B01's typed input. Evaluate all orders at once,
then transport each bit to its proposition before counting. -/

def column (i j k l : Vertex) : ℕ :=
  if k = l then wide else if i = j then 0 else wide ^^^ packed.lt (edge k l) (edge i j)

def domination := matchRows (· &&& ·) (· ||| ·) column

def rejected (a : Choice) : ℕ :=
  (allOf pairs fun (i,j) => domination a i j) ^^^
    (allOf pairs fun (i,j) => domination a j i)

variable {k : ℕ}

lemma column_bit (hk : k < raw.length) (i j a b : Vertex) :
    (column i j a b).testBit k = le raw[k] i j a b := by
  by_cases hab : a = b
  · simp [column,le,hab,wide_bit hk]
  by_cases hij : i = j
  · simp [column,le,hab,hij]
  simp [column,le,hab,hij,Nat.testBit_xor,wide_bit hk,
    lt_bit hk (Rank.edge_ok a b hab) (Rank.edge_ok i j hij)]

lemma domination_bit (hk : k < raw.length) (a : Choice) (i j : Vertex) :
    (domination a i j).testBit k = dominates raw[k] a i j := by
  simp only [domination,dominates,matchRows,Nat.testBit_or,Nat.testBit_and,column_bit hk]

lemma rejected_bit (hk : k < raw.length) (a : Choice) :
    (rejected a).testBit k = obstruction raw[k] a := by
  rw [rejected,Nat.testBit_xor,obstruction]
  exact congrArg₂ (· ^^ ·) (all_bit hk fun ⟨i,j⟩ _ => domination_bit hk a i j)
    (all_bit hk fun ⟨i,j⟩ _ => domination_bit hk a j i)

lemma in_file {m : ℕ} {p : RankOrder → Bool}
    (h : ∀ n (hn : n < raw.length), m.testBit n = p raw[n]) :
    (Decimal.registered.filter p).length = pop 16 (accepted &&& m) := by
  have he := Decimal.listed.trans (List.mergeSort_perm _ _)
  rw [(he.filter p).length_eq,List.filter_filter]
  have le' : raw.length ≤ 2^16 := by rw [raw_length]; decide
  have htail : ((List.range (2^16 - raw.length)).map (raw.length + ·)).countP
      (accepted &&& m).testBit = 0 := by
    rw [List.countP_eq_zero]
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have no : wide.testBit (raw.length + i) = false := by simp [wide,packed_spec.len]
    simp only [accepted,Nat.testBit_and,no,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  rw [pop_eq,← Nat.add_sub_of_le le',List.range_add,List.countP_append,htail,Nat.add_zero,
    ← List.countP_eq_length_filter]
  have vals : (List.range raw.length).map (fun i => raw[i]!) = raw := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [hi]
  conv_lhs => arg 2; rw [← vals]
  rw [List.countP_map]
  apply List.countP_congr
  intro i hi
  have lt := List.mem_range.mp hi
  simp only [Function.comp_apply,getElem!_pos raw i lt,Nat.testBit_and,accepted_bit lt,h i lt]
  rw [Bool.and_comm]

end FivePointMonotone.Solutions.Main.Balance
