import FivePointMonotone.Solutions.Orders.B02.Packed

namespace FivePointMonotone.Solutions.Orders.Batches.Packed
open OrderCertificate

/- The leading bit of every base-2^b digit can be tested in one operation.
For b = 4 and n = 3 the mask is 0x888. The bound on the sum of the
absolute contributions still has to be checked independently. -/

private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => B * ones B n + 1

private lemma geometric (x n : ℕ) : ones (x+1) n * x + 1 = (x+1)^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [ones,pow_succ,← ih]; ring

private lemma quotient {B : ℕ} (h : 1 < B) (n : ℕ) :
    (B^n - 1) / (B - 1) = ones B n := by
  cases B with
  | zero => omega
  | succ x =>
    rw [← geometric,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_left _ (by omega)]

def signMask (k n : ℕ) := 2^k * (((2^(k+1))^n - 1) / (2^(k+1) - 1))

lemma signMask_succ (k n : ℕ) :
    signMask k (n+1) = 2^(k+1) * signMask k n + 2^k := by
  have two : 1 < 2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
  unfold signMask
  rw [quotient two,quotient two,ones]
  ring

/-- Exact for every nonnegative packed integer, even if there are more
digits above the given width. -/
theorem clean_iff_signMask (k n x : ℕ) :
    clean (base (k+1)) n x = true ↔ x &&& signMask k n = 0 := by
  have small : 2^k < 2^(k+1) := by
    have := Nat.two_pow_pos k
    rw [pow_succ]
    omega
  have cast : base (k+1) = (↑(2^(k+1) : ℕ) : ℤ) := by simp [base]
  induction n generalizing x with
  | zero => simp [clean,signMask]
  | succ n ih =>
    rw [clean,Bool.and_eq_true,decide_eq_true_eq,cast,← Int.natCast_ediv,
      ← Int.natCast_emod,← cast,signMask_succ]
    simp only [ih]
    have head : 2 * (↑(x % 2^(k+1)) : ℤ) < base (k+1) ↔ x.testBit k = false := by
      rw [cast]
      norm_cast
      have bit : (x % 2^(k+1)).testBit k = x.testBit k := by
        simp [Nat.testBit_mod_two_pow]
      rw [← bit]
      have hi := Nat.mod_lt x (Nat.two_pow_pos (k+1))
      by_cases h : x % 2^(k+1) < 2^k
      · rw [Nat.testBit_lt_two_pow h]
        simp only [iff_true]
        rw [show 2^(k+1) = 2 * 2^k from pow_succ' 2 k] at *
        omega
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt h) hi]
        simp only [Bool.true_eq_false,iff_false]
        rw [show 2^(k+1) = 2 * 2^k from pow_succ' 2 k] at *
        omega
    rw [head]
    constructor
    · rintro ⟨hx,ht⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ small]
      split
      · rename_i il
        by_cases eq : i = k
        · subst i; simp [hx]
        · simp [Ne.symm eq]
      · rename_i il
        have h := congrArg (fun t : ℕ => t.testBit (i-(k+1))) ht
        simpa only [Nat.testBit_and,Nat.testBit_div_two_pow,
          Nat.sub_add_cancel (Nat.le_of_not_lt il),Nat.zero_testBit] using h
    · intro h
      constructor
      · have ht := congrArg (fun t : ℕ => t.testBit k) h
        simpa [Nat.testBit_two_pow_mul_add _ small] using ht
      · have ht := congrArg (fun t : ℕ => t >>> (k+1)) h
        simp only [Nat.shiftRight_and_distrib] at ht
        simpa only [Nat.shiftRight_eq_div_pow,
          Nat.mul_add_div (Nat.two_pow_pos (k+1)),Nat.div_eq_of_lt small,
          Nat.add_zero,Nat.zero_div] using ht

def bitClean (b n : ℕ) (v : ℤ) : Bool :=
  match b with
  | 0 => clean 1 n v
  | k+1 => decide (0 ≤ v) && (v.toNat &&& signMask k n == 0)

lemma bitClean_ok {b n : ℕ} {v : ℤ} (ok : bitClean b n v = true) : clean (base b) n v = true := by
  cases b with
  | zero => simpa [base,bitClean] using ok
  | succ k =>
    simp only [bitClean,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have h := (clean_iff_signMask k n v.toNat).mpr ok.2
    rwa [Int.toNat_of_nonneg ok.1] at h

def bitValid (b : ℕ) (x : Witness) (js : List ℕ) (s : Total) : Bool :=
  let B := base b
  2 * (s.mass : ℤ) < B && bitClean b (Planes.width x.model) s.net &&
    js.all fun i => i < 10 * (Triple.nested x.model.allowed).size && 0 < digit B s.net i

def bitTest (b : ℕ) (x : Witness) (js : List ℕ) := (visit b x).any (bitValid b x js)

lemma bitTest_ok {b : ℕ} {x : Witness} {js : List ℕ} (ok : bitTest b x js = true) :
    test b x js = true := by
  unfold bitTest at ok
  unfold test
  cases h : visit b x with
  | none => simp [h] at ok
  | some s =>
    simp only [h,Option.any_some,bitValid,valid,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1.1,bitClean_ok ok.1.2⟩,ok.2⟩

end FivePointMonotone.Solutions.Orders.Batches.Packed
