import FivePointMonotone.Solutions.Orders.B02.Packed

namespace FivePointMonotone.Solutions.Orders.Batches.Endpoints
open Triple OrderCertificate

private lemma rank_le (q : RankOrder) (i : ℕ) : q[i]! ≤ q.foldl max 0 := by
  by_cases h : i < q.size
  · have hn : q ≠ #[] := by rintro rfl; simp at h
    rw [getElem!_pos q i h,Array.foldl_max_eq_max hn]
    exact (Array.le_max_of_mem (Array.getElem_mem _)).trans (le_max_right _ _)
  · rw [getElem!_neg q i h]
    exact Nat.zero_le _

/-- Both endpoints belong to every rank chain, even with gaps, repetitions
or an atypical array length. The rank accessor defaults to zero. -/
lemma top (q : RankOrder) : full ∈ chain q := by
  refine active.mpr ⟨q.foldl max 0 + 1,by omega,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^10-1 : ℕ).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [Rank.cut_bit,decide_eq_true_eq]
  refine ⟨And.left,fun hi => ⟨hi,Nat.lt_succ_of_le ?_⟩⟩
  exact rank_le q i

def endpoint (m : Model) (i : ℕ) :=
  let p := (nested m.allowed)[i/10]!
  (p.1 == 0 || p.1 == full) && p.2 == 0

theorem active_at {m : Model} {i : ℕ} (h : endpoint m i = true) (q : RankOrder) :
    axisActive q ⟨(nested m.allowed)[i/10]!.1,some (nested m.allowed)[i/10]!.2⟩ = true := by
  simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ⟨h|h,e⟩ <;> simp [axisActive,h,e,top,zero_mem]

/-- Only the residual is independent of the claims. All separate rank,
domain and model checks still apply to the submitted data. -/
theorem any_claims {w : Witness} {js : List ℕ} (ht : w.model.three = true)
    (hz : 0 ∈ w.model.allowed) (good : Planes.Good w js)
    (hit : js.any (endpoint w.model) = true) (cs : Array Claim) :
    PositiveResidual { w with «claims» := cs } := by
  refine Planes.positive (js := js) ht hz good ?_
  obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp hit
  apply Array.all_eq_true'.mpr
  intro p _
  exact List.any_eq_true.mpr ⟨i,hi,active_at ok (oriented p)⟩

/-- A nonempty proper prefix, belonging to the witness's allowed list. -/
def HasCut (m : Model) (q : RankOrder) : Prop :=
  ∃ c ∈ m.allowed, c ∈ chain q ∧ c ≠ 0 ∧ c ≠ full

lemma hasCut_of_lt {m : Model} {q : RankOrder} (hs : supportedClaim m q = true)
    {i j : ℕ} (hi : i < 10) (hj : j < 10) (lt : q[i]! < q[j]!) : HasCut m q := by
  let c := Rank.cut q q[j]!
  have mem : c ∈ chain q := active.mpr ⟨q[j]!,by have := rank_le q j; omega,rfl⟩
  have sub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).2
  refine ⟨c,by simpa using Array.all_eq_true'.mp sub c mem,mem,?_,?_⟩
  · have h : c.testBit i = true := (Rank.cut_bit _ _ _).mpr ⟨hi,lt⟩
    intro eq
    simp [eq] at h
  · intro eq
    have h : c.testBit j = true := by
      rw [eq]
      change (2^10-1 : ℕ).testBit j = true
      simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hj
    exact lt_irrefl _ ((Rank.cut_bit _ _ _).mp h).2

def coversCut (m : Model) (c : Mask) (i : ℕ) : Bool :=
  let p := (nested m.allowed)[i/10]!
  (p.1 == 0 || p.1 == c || p.1 == full) && (p.2 == 0 || p.2 == c)

def coversAll (m : Model) (js : List ℕ) : Bool :=
  m.allowed.all fun c => c == 0 || c == full || js.any (coversCut m c)

lemma usable {m : Model} {js : List ℕ} (ok : coversAll m js = true)
    {q : RankOrder} (h : HasCut m q) :
    ∃ i ∈ js, axisActive q ⟨(nested m.allowed)[i/10]!.1,some (nested m.allowed)[i/10]!.2⟩ = true := by
  obtain ⟨c,hc,mem,lo,hi⟩ := h
  have hit := Array.all_eq_true'.mp ok c hc
  simp only [Bool.or_eq_true,beq_iff_eq,lo,hi,false_or] at hit
  obtain ⟨i,hin,here⟩ := List.any_eq_true.mp hit
  refine ⟨i,hin,?_⟩
  simp only [coversCut,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at here
  rcases here with ⟨(h|h)|h,e|e⟩ <;> simp [axisActive,h,e,top,zero_mem,mem]

/-- This statement places no restriction on the other prefixes or the
number of claims. In particular it applies to every supported order
with at least two distinct ranks among the ten edges. -/
def OnCuts (w : Witness) : Prop :=
  ∀ cs : Array Claim, (∀ p ∈ cs.toList, HasCut w.model (oriented p)) →
    PositiveResidual { w with «claims» := cs }

theorem onCuts {w : Witness} {js : List ℕ} (ht : w.model.three = true)
    (hz : 0 ∈ w.model.allowed) (good : Planes.Good w js)
    (cover : coversAll w.model js = true) : OnCuts w := by
  intro cs h
  refine Planes.positive (js := js) ht hz good ?_
  apply Array.all_eq_true'.mpr
  intro p hp
  exact List.any_eq_true.mpr (usable cover (h p (by simpa using hp)))

end FivePointMonotone.Solutions.Orders.Batches.Endpoints
