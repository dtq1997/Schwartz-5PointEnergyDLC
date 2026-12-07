import FivePointMonotone.TaskStatements.Coverage

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate

/-- Pack a 10-digit rank list (`0..9`) into a single `Nat` literal so kernel sorting uses
Lean's primitive `Nat.ble` on `Literal.natVal` (keeping peak RSS well under GitHub CI limits). -/
def pack10 : List Nat → Option Nat
  | [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] =>
      if Nat.ble d0 9 && Nat.ble d1 9 && Nat.ble d2 9 && Nat.ble d3 9 && Nat.ble d4 9 &&
         Nat.ble d5 9 && Nat.ble d6 9 && Nat.ble d7 9 && Nat.ble d8 9 && Nat.ble d9 9 then
        some (((((((((d0 * 10 + d1) * 10 + d2) * 10 + d3) * 10 + d4) * 10 + d5) * 10 + d6) * 10 + d7) * 10 + d8) * 10 + d9)
      else none
  | _ => none

private lemma nat_ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private lemma pack10_inj {xs ys : List Nat} {code : Nat}
    (hx : pack10 xs = some code) (hy : pack10 ys = some code) : xs = ys := by
  match xs, ys with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] =>
      dsimp only [pack10] at hx hy
      split at hx <;> try cases hx
      rename_i ha
      split at hy <;> try cases hy
      rename_i hb
      simp only [Bool.and_eq_true] at ha hb
      rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩, ha9⟩
      rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hb9⟩
      have := nat_ble_le ha0; have := nat_ble_le ha1; have := nat_ble_le ha2; have := nat_ble_le ha3; have := nat_ble_le ha4
      have := nat_ble_le ha5; have := nat_ble_le ha6; have := nat_ble_le ha7; have := nat_ble_le ha8; have := nat_ble_le ha9
      have := nat_ble_le hb0; have := nat_ble_le hb1; have := nat_ble_le hb2; have := nat_ble_le hb3; have := nat_ble_le hb4
      have := nat_ble_le hb5; have := nat_ble_le hb6; have := nat_ble_le hb7; have := nat_ble_le hb8; have := nat_ble_le hb9
      have hval := Option.some.inj hy
      have : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧
             a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
  | [], _ => simp [pack10] at hx
  | [_], _ => simp [pack10] at hx
  | [_, _], _ => simp [pack10] at hx
  | [_, _, _], _ => simp [pack10] at hx
  | [_, _, _, _], _ => simp [pack10] at hx
  | [_, _, _, _, _], _ => simp [pack10] at hx
  | [_, _, _, _, _, _], _ => simp [pack10] at hx
  | [_, _, _, _, _, _, _], _ => simp [pack10] at hx
  | [_, _, _, _, _, _, _, _], _ => simp [pack10] at hx
  | [_, _, _, _, _, _, _, _, _], _ => simp [pack10] at hx
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => simp [pack10] at hx
  | [_, _, _, _, _, _, _, _, _, _], [] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _] => simp [pack10] at hy
  | [_, _, _, _, _, _, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [pack10] at hy

/-- Structural-recursion merge step (avoids `@[irreducible] WellFounded.fix` in kernel `rfl`). -/
def fuelMerge {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if le x y then x :: fuelMerge le fuel xs (y :: ys)
      else y :: fuelMerge le fuel (x :: xs) ys

/-- Structural-recursion list halving. -/
def splitAlternating {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let p := splitAlternating rest
      (x :: p.1, y :: p.2)

private def mergeBudget : Nat → Nat
  | 0 => 4
  | d + 1 => mergeBudget d + mergeBudget d

/-- Pure structural-recursion merge sort for fast kernel reduction. -/
def fuelSort {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | depth + 1, xs =>
      let p := splitAlternating xs
      fuelMerge le (mergeBudget depth) (fuelSort le depth p.1) (fuelSort le depth p.2)

private lemma mem_splitAlternating {α : Type} {z : α} :
    ∀ (xs : List α), (z ∈ (splitAlternating xs).1 ∨ z ∈ (splitAlternating xs).2) → z ∈ xs
  | [], h => by simp [splitAlternating] at h
  | [x], h => by simpa [splitAlternating] using h
  | x :: y :: rest, h => by
      dsimp only [splitAlternating] at h
      simp only [List.mem_cons] at h ⊢
      rcases h with (rfl | hl) | (rfl | hr)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_splitAlternating rest (Or.inl hl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_splitAlternating rest (Or.inr hr)))

private lemma mem_fuelMerge {α : Type} (le : α → α → Bool) {z : α} :
    ∀ (fuel : Nat) (xs ys : List α), z ∈ fuelMerge le fuel xs ys → z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, h => List.mem_append.mp h
  | _ + 1, [], ys, h => Or.inr h
  | _ + 1, x :: xs, [], h => Or.inl h
  | fuel + 1, x :: xs, y :: ys, h => by
      dsimp only [fuelMerge] at h
      by_cases hle : le x y = true
      · rw [ite_eq_left hle] at h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inl (.head _)
        · rcases mem_fuelMerge le fuel xs (y :: ys) hrest with hx | hy
          · exact Or.inl (.tail _ hx)
          · exact Or.inr hy
      · rw [ite_eq_right hle] at h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inr (.head _)
        · rcases mem_fuelMerge le fuel (x :: xs) ys hrest with hx | hy
          · exact Or.inl hx
          · exact Or.inr (.tail _ hy)

private lemma mem_fuelSort {α : Type} (le : α → α → Bool) {z : α} :
    ∀ (depth : Nat) (xs : List α), z ∈ fuelSort le depth xs → z ∈ xs
  | 0, xs, h => h
  | _ + 1, [], h => h
  | _ + 1, [x], h => h
  | depth + 1, x :: y :: rest, h => by
      dsimp only [fuelSort] at h
      rcases mem_fuelMerge le (mergeBudget depth) _ _ h with hl | hr
      · exact mem_splitAlternating (x :: y :: rest) (Or.inl (mem_fuelSort le depth _ hl))
      · exact mem_splitAlternating (x :: y :: rest) (Or.inr (mem_fuelSort le depth _ hr))

/-- Flat list of canonical (unflipped) rank sequences claimed across a list of witness batches. -/
def allClaimsRanks (parts : List (Array Witness)) : List (List Nat) :=
  parts.flatMap fun ws => ws.toList.flatMap fun w => w.claims.toList.map fun c => c.ranks.toList

private def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && listEqNat as bs
  | _, _ => false

private lemma listEqNat_eq {xs ys : List Nat} (h : listEqNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
  | cons a as ih =>
      cases ys with
      | nil => cases h
      | cons b bs =>
          rcases Bool.and_eq_true_iff.mp h with ⟨hab, hrest⟩
          rw [beq_iff_eq.mp hab, ih hrest]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 65536 in
private theorem candidates_pack10_ok :
    (candidateList.all fun q => (pack10 q.toList).isSome) = true := by rfl

/- Integration-only memory bound. Quote only intermediate integer lists.
Each identification below is a separate kernel reduction. -/
section
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

open Lean Meta in
private def readCodes : MetaM (List Nat) := do
  let array (e : Expr) : MetaM (Array Expr) := do
    let list (l : Expr) : MetaM (Array Expr) := do
      let some a ← getListLit? l | throwError "expected a list of entries"
      return a
    let_expr Array.mk _ l := e | throwError "expected an array"
    let_expr List.flatten _ blocks := l | list l
    return (← (← list blocks).mapM list).flatten
  let some parts := (← getConstInfo ``batchParts).value? | throwError "missing batchParts"
  let some names ← getListLit? parts | throwError "expected the batch list"
  let mut xs := #[]
  for name in names do
    let some batch := (← getConstInfo name.constName!).value? | throwError "missing batch"
    for w in ← array batch do
      let_expr Witness.mk _ _ _ cs := w | throwError "expected a witness"
      for c in ← array cs do
        let_expr Claim.mk q _ := c | throwError "expected a claim"
        let some ds ← getListLitOf? q.appArg! getNatValue? | throwError "expected ranks"
        let some code := pack10 ds.toList | throwError "invalid claim ranks"
        xs := xs.push code
  return xs.toList

open Lean in
elab "claimCodes% " k:num : term => do
  let xs ← readCodes
  let p := splitAlternating xs
  let ys := match k.getNat with
    | 0 => xs
    | 1 => fuelSort Nat.ble 14 p.1
    | _ => fuelSort Nat.ble 14 p.2
  let a := ys.toArray
  let groups := (List.range ((a.size+127)/128)).map fun i =>
    (a.extract (i*128) ((i+1)*128)).toList
  return mkApp2 (mkConst ``List.flatten [.zero]) (toTypeExpr Nat) (toExpr groups)

private noncomputable def unsortedCodes : List ℕ := claimCodes% 0
private noncomputable def firstHalf : List ℕ := claimCodes% 1
private noncomputable def secondHalf : List ℕ := claimCodes% 2

private theorem raw_codes : (allClaimsRanks batchParts).filterMap pack10 = unsortedCodes :=
  listEqNat_eq (by decide +kernel)

private theorem first_half :
    fuelSort Nat.ble 14 (splitAlternating unsortedCodes).1 = firstHalf :=
  listEqNat_eq (by decide +kernel)

private theorem second_half :
    fuelSort Nat.ble 14 (splitAlternating unsortedCodes).2 = secondHalf :=
  listEqNat_eq (by decide +kernel)

private theorem step (xs : List Nat) (h : 2 ≤ xs.length) :
    fuelSort Nat.ble 15 xs =
      fuelMerge Nat.ble (mergeBudget 14)
        (fuelSort Nat.ble 14 (splitAlternating xs).1)
        (fuelSort Nat.ble 14 (splitAlternating xs).2) := by
  match xs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => rfl

private theorem merged_codes :
    listEqNat (fuelMerge Nat.ble (mergeBudget 14) firstHalf secondHalf)
      (candidateList.filterMap fun q => pack10 q.toList) = true := by decide +kernel

private theorem sorted_claim_codes_bool :
    listEqNat
      (fuelSort Nat.ble 15 ((allClaimsRanks batchParts).filterMap pack10))
      (candidateList.filterMap fun q => pack10 q.toList) = true := by
  have n : 2 ≤ unsortedCodes.length := by decide +kernel
  rw [raw_codes,step _ n,first_half,second_half]
  exact merged_codes

end

/-- Sorting all 15,850 packed claim codes across the 14 batches reproduces the 15,850-row canonical table. -/
theorem sorted_claim_codes_eq_candidates :
    fuelSort Nat.ble 15 ((allClaimsRanks batchParts).filterMap pack10) =
      candidateList.filterMap (fun q => pack10 q.toList) :=
  listEqNat_eq sorted_claim_codes_bool

/-- Every canonical rank order in `candidateList` appears as `c.ranks` in one of the 14 batches. -/
theorem every_candidate_claimed :
    ∀ q ∈ candidateList,
      ∃ ws ∈ batchParts, ∃ w ∈ ws.toList, ∃ c ∈ w.claims.toList, c.ranks = q := by
  intro q hq
  have hsome : (pack10 q.toList).isSome = true := List.all_eq_true.mp candidates_pack10_ok q hq
  obtain ⟨code, hcode⟩ := Option.isSome_iff_exists.mp hsome
  have hmem_cand : code ∈ candidateList.filterMap (fun r => pack10 r.toList) :=
    List.mem_filterMap.mpr ⟨q, hq, hcode⟩
  rw [← sorted_claim_codes_eq_candidates] at hmem_cand
  have hmem_claims : code ∈ (allClaimsRanks batchParts).filterMap pack10 :=
    mem_fuelSort Nat.ble 15 _ hmem_cand
  obtain ⟨rl, hmem_raw, hrl_code⟩ := List.mem_filterMap.mp hmem_claims
  have hrl_eq : rl = q.toList := pack10_inj hrl_code hcode
  rw [hrl_eq] at hmem_raw
  unfold allClaimsRanks at hmem_raw
  rcases List.mem_flatMap.mp hmem_raw with ⟨ws, hws, hmem_ws⟩
  rcases List.mem_flatMap.mp hmem_ws with ⟨w, hw, hmem_w⟩
  rcases List.mem_map.mp hmem_w with ⟨c, hc, hcr⟩
  have h_arr_eq : c.ranks = q := by
    rcases c with ⟨⟨cl⟩, _⟩
    rcases q with ⟨ql⟩
    dsimp only at hcr
    rw [hcr]
  exact ⟨ws, hws, w, hw, c, hc, h_arr_eq⟩

lemma accepted_witnesses (hb : AllBatchesAccepted) :
    ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hws
  dsimp only [batchParts] at hws
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hb.accepted01.2.2
  · exact hb.accepted02.2.2
  · exact hb.accepted03.2.2
  · exact hb.accepted04.2.2
  · exact hb.accepted05.2.2
  · exact hb.accepted06.2.2
  · exact hb.accepted07.2.2
  · exact hb.accepted08.2.2
  · exact hb.accepted09.2.2
  · exact hb.accepted10.2.2
  · exact hb.accepted11.2.2
  · exact hb.accepted12.2.2
  · exact hb.accepted13.2.2
  · exact hb.accepted14.2.2

/-- Pure mathematical coverage theorem from the decoded `B01` and `B02` specifications. -/
theorem b06_conditional (h_idx : EnumerationComplete) (h_batches : AllBatchesAccepted) :
    CoverageComplete := by
  intro q h_elig
  have hq_mem : q ∈ candidateList := (h_idx.2.2 q).mp h_elig
  obtain ⟨ws, hws, w, hw, c, hc, hcr⟩ := every_candidate_claimed q hq_mem
  obtain ⟨happ, hchk⟩ := accepted_witnesses h_batches ws hws w hw
  exact ⟨ws, hws, w, hw, happ, hchk, c, hc, hcr⟩

end FivePointMonotone.Solutions.Orders
