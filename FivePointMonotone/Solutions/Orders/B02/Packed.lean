import FivePointMonotone.Solutions.Orders.B02.Linear
import FivePointMonotone.Solutions.Orders.B02.Bands

namespace FivePointMonotone.Solutions.Orders.Batches.Packed
open OrderCertificate Triple Batches.Sparse.Tree

/-! Signed Kronecker substitution. A packed integer alone is not a
certificate of coordinatewise positivity. We also compute an absolute
bound and reject the upper half of every digit before dividing it away.
This rules out borrowing even at a coordinate which should be zero. -/

def encode (B : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + B * encode B n (fun i => f (i+1))

def clean (B : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, v => 2 * (v % B) < B && clean B n (v / B)

def digit (B v : ℤ) (j : ℕ) := v / B^j % B

lemma decode {B : ℤ} (hb : 0 < B) (n : ℕ) (f : ℕ → ℤ)
    (hs : ∀ i < n, 2 * (f i).natAbs < B)
    (ok : clean B n (encode B n f) = true) :
    ∀ i < n, 0 ≤ f i ∧ digit B (encode B n f) i = f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [encode,clean,Bool.and_eq_true,decide_eq_true_eq,Int.add_mul_emod_self_left] at ok
    have small := hs 0 (Nat.zero_lt_succ _)
    have nn : 0 ≤ f 0 := by
      by_contra! hn
      have e : f 0 % B = f 0 + B := by
        rw [← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e] at ok
      omega
    have lt : f 0 < B := by omega
    have q := ok.2
    rw [Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt nn lt,zero_add] at q
    rintro (_|i) hi
    · exact ⟨nn,by simp [digit,encode,Int.emod_eq_of_lt nn lt]⟩
    have h := ih _ (fun j hj => hs (j+1) (Nat.succ_lt_succ hj)) q i (Nat.lt_of_succ_lt_succ hi)
    refine ⟨h.1,?_⟩
    rw [digit,pow_succ',← Int.ediv_ediv_of_nonneg hb.le,encode,
      Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt nn lt,zero_add]
    exact h.2


lemma changed {B : ℤ} {n i : ℕ} (h : i < n) (v : ℤ) (f g : ℕ → ℤ)
    (e : ∀ j < n, g j = f j + if i = j then v else 0) :
    encode B n g = encode B n f + v * B^i := by
  induction n generalizing i f g with
  | zero => omega
  | succ n ih =>
    rw [encode,encode,e 0 (Nat.zero_lt_succ _)]
    cases i with
    | zero =>
      have rest : encode B n (fun j => g (j+1)) = encode B n (fun j => f (j+1)) := by
        have congruence (m : ℕ) (a b : ℕ → ℤ) (agree : ∀ j < m, a j = b j) :
            encode B m a = encode B m b := by
          induction m generalizing a b with
          | zero => rfl
          | succ m hi =>
            rw [encode,encode,agree 0 (Nat.zero_lt_succ _),
              hi _ _ (fun j hj => agree _ (Nat.succ_lt_succ hj))]
        apply congruence
        intro j hj
        simpa using e _ (Nat.succ_lt_succ hj)
      simp [rest,add_right_comm]
    | succ i =>
      have val := ih (Nat.lt_of_succ_lt_succ h) (fun j => f (j+1)) (fun j => g (j+1))
        (by intro j hj; simpa using e _ (Nat.succ_lt_succ hj))
      simp only [val, Nat.succ_ne_zero,↓reduceIte,add_zero,pow_succ]
      ring

structure Total where
  net : ℤ
  mass : ℕ
  deriving Inhabited, DecidableEq, Lean.ToExpr

def start : Total := ⟨0,0⟩

def base (b : ℕ) : ℤ := (2:ℤ)^b

def deposit (b : ℕ) (k : ℤ) (p : Total) (e : Entry) : Total :=
  let v := e.2 * k
  ⟨p.net + v * (↑((1 : ℕ) <<< (b * e.1)) : ℤ),p.mass + v.natAbs⟩

def Tracks (b d w : ℕ) (t : Batches.Sparse.Tree) (p : Total) : Prop :=
  encode (base b) w (get d t) = p.net ∧ ∀ i < w, (get d t i).natAbs ≤ p.mass

lemma blank (b d w : ℕ) : Tracks b d w .nil start := by
  constructor
  · have h (n : ℕ) (f : ℕ → ℤ) (g : ∀ i, f i = 0) : encode (base b) n f = 0 := by
      induction n generalizing f with
      | zero => rfl
      | succ n ih => rw [encode,g,ih _ (fun i => g (i+1)),mul_zero,add_zero]
    exact h w _ (fun i => zero d i)
  · simp [start]

lemma deposit_ok {b d w : ℕ} {t : Batches.Sparse.Tree} {p : Total}
    (bound : w ≤ 2^d) (h : Tracks b d w t p)
    (k : ℤ) (e : Entry) (he : e.1 < w) :
    Tracks b d w (push d k t e) (deposit b k p e) := by
  have step (i : ℕ) (hi : i < w) :
      get d (push d k t e) i = get d t i + if e.1 = i then e.2*k else 0 :=
    by
      rw [push,lookup t _ (Nat.lt_of_lt_of_le he bound) (Nat.lt_of_lt_of_le hi bound)]
      split <;> simp
  constructor
  · rw [changed he _ _ _ step,h.1]
    simp [deposit,base,Nat.shiftLeft_eq,pow_mul]
  · intro i hi
    rw [step i hi]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add (h.2 i hi)
    split <;> simp

lemma accumulate {b d w : ℕ} {t : Batches.Sparse.Tree} {p : Total}
    (bound : w ≤ 2^d) (h : Tracks b d w t p)
    (k : ℤ) (l : List Entry) (safe : l.all (fun e => decide (e.1 < w)) = true) :
    Tracks b d w (l.foldl (push d k) t) (l.foldl (deposit b k) p) := by
  induction l generalizing p t with
  | nil => exact h
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at safe
    exact ih (deposit_ok bound h k e safe.1) safe.2


/-- Visit the same entries and make the same rejection decisions as the
sparse-tree replay, changing only the accumulator. -/
def walk (b w n : ℕ) : List Entry → ℕ → List Row → Total → Option Total
  | [], _, _, s => some s
  | (i,v)::l, lo, rows, s =>
    if i < lo || v == 0 then none else
    match rows.drop (i-lo) with
    | [] => none
    | r::rs =>
      if r.toList.all (fun e => decide (e.1 < w)) then
        if i < n then walk b w n l (i+1) rs (r.toList.foldl (deposit b v) s)
        else if v > 0 then walk b w n l (i+1) rs (r.toList.foldl (deposit b (-v)) s)
        else none
      else none

lemma follow {b d w n : ℕ} (bound : w ≤ 2^d)
    (l : List Entry) (lo : ℕ) (rows : List Row)
    {t : Batches.Sparse.Tree} {s u : Total} (h : Tracks b d w t s)
    (ok : walk b w n l lo rows s = some u) :
    ∃ z, Sorted.walk d w n l lo rows t = some z ∧ Tracks b d w z u := by
  induction l generalizing lo rows s t with
  | nil =>
    rw [walk,Option.some.injEq] at ok
    exact ⟨t,rfl,ok ▸ h⟩
  | cons a l ih =>
    obtain ⟨i,v⟩ := a
    rw [walk] at ok
    rw [Sorted.walk]
    split at ok
    · contradiction
    rename_i good
    rw [ite_eq_right good]
    cases e : rows.drop (i-lo) with
    | nil => simp [e] at ok
    | cons r rs =>
      rw [e] at ok
      dsimp only at ok ⊢
      split at ok
      · rename_i safe
        rw [ite_eq_left safe]
        split at ok
        · rename_i eq
          rw [ite_eq_left eq]
          exact ih _ _ (accumulate bound h v _ safe) ok
        · rename_i ne
          rw [ite_eq_right ne]
          split at ok
          · rename_i pos
            rw [ite_eq_left pos]
            exact ih _ _ (accumulate bound h (-v) _ safe) ok
          · contradiction
      · contradiction

def reference (b : ℕ) (x : Witness) :=
  let m := x.model
  let idx := Planes.directory m.allowed
  let a := Planes.eqs m idx
  let c := Planes.ineqs m idx
  walk b (Planes.width m) a.size x.multipliers.toList 0 (a.toList ++ c.toList) start

def visit (b : ℕ) (x : Witness) :=
  let m := x.model
  let idx := Planes.directory m.allowed
  let a := Ordinary.equations m idx
  let c := Bands.restrictions m idx
  walk b (Planes.width m) a.size x.multipliers.toList 0 (a.toList ++ c.toList) start

/-- Computing the support once per quadratic and constructing stress
columns backwards changes neither row numbers nor the integer sum. -/
theorem visit_eq (b : ℕ) (x : Witness) : visit b x = reference b x := by
  simp only [visit,reference,Ordinary.equations_eq,Bands.restrictions_eq]

def valid (b : ℕ) (x : Witness) (js : List ℕ) (s : Total) : Bool :=
  let B := base b
  2 * (s.mass : ℤ) < B && clean B (Planes.width x.model) s.net &&
    js.all fun i => i < 10 * (nested x.model.allowed).size && 0 < digit B s.net i

def test (b : ℕ) (x : Witness) (js : List ℕ) := (visit b x).any (valid b x js)

theorem checked {x : Witness} {js : List ℕ} {b : ℕ} (bound : Planes.width x.model ≤ 2^13)
    (h : test b x js = true) : Planes.Good x js := by
  unfold test at h
  cases hv : visit b x with
  | none => simp [hv] at h
  | some s =>
    simp only [hv,Option.any_some,valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨size,ok⟩,pos⟩ := h
    rw [visit_eq] at hv
    unfold reference at hv
    obtain ⟨t,run,eq,limit⟩ := follow bound _ _ _ (blank b 13 _) hv
    rw [← eq] at ok pos
    have hb : 0 < base b := by omega
    have dec := decode hb _ _ (fun i hi => by have := limit i hi; omega) ok
    refine ⟨vector 13 (Planes.width x.model) t,Sorted.checked bound run,?_,?_⟩
    · intro v hv'
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp
        (show v ∈ (List.range (Planes.width x.model)).map (get 13 t) by simpa [vector] using hv')
      exact (dec i (List.mem_range.mp hi)).1
    · intro i hi
      obtain ⟨lt,strict⟩ := pos i hi
      have hw := (Planes.original (m := x.model) lt).1
      rw [(dec i hw).2] at strict
      rw [at_vector hw]
      exact ⟨lt,strict⟩

end FivePointMonotone.Solutions.Orders.Batches.Packed
