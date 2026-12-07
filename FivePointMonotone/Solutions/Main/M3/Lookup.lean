import FivePointMonotone.Solutions.Main.M3.Families
import FivePointMonotone.Solutions.Main.M3.Integrated

namespace FivePointMonotone.Solutions.Main.Prefixes
open OrderCertificate FivePointMonotone.Solutions.Orders
open Orders.Batches
open FivePointMonotone.Main

private lemma consecutive {q : RankOrder} (h : validRank q = true) : Rank.Consecutive q := by
  have ok := h
  simp only [validRank,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1,?_,fun _ hi _ hn => Enumeration.no_gaps h hi hn⟩
  intro i hi
  have hlt : i < q.size := by rw [ok.1.1]; exact hi
  rw [getElem!_pos q i hlt]
  exact of_decide_eq_true (Array.all_eq_true'.mp ok.1.2 _ (Array.getElem_mem hlt))

private lemma direction {q : RankOrder} (h : eligible q = true) (b : Bool) :
    validRank (oriented ⟨q,b⟩) = true ∧
    ∃ i < 10, ∃ j < 10, (oriented ⟨q,b⟩)[i]! < (oriented ⟨q,b⟩)[j]! := by
  simp only [eligible,Bool.and_eq_true] at h
  have hv := h.1.1.1.1
  have lt : q[0]! < q[1]! := (Enumeration.compares q).mp h.1.1.1.2 0 1 (by decide)
  cases b with
  | false => exact ⟨hv,0,by decide,1,by decide,lt⟩
  | true =>
    have r := consecutive hv
    have flipped : Rank.Consecutive (opposite q) := by
      refine ⟨Rank.op_size q,?_,?_⟩
      · intro i hi
        rw [Rank.op_get q ⟨i,hi⟩]
        exact r.bound _ (Rank.revEdge _).isLt
      · intro i hi n hn
        rw [Rank.op_get q ⟨i,hi⟩] at hn
        obtain ⟨k,hk,hkn⟩ := r.covers _ (Rank.revEdge ⟨i,hi⟩).isLt n hn
        refine ⟨_,(Rank.revEdge ⟨k,hk⟩).isLt,?_⟩
        rw [Rank.op_get,Rank.rev_rev]
        exact hkn
    refine ⟨flipped.valid,9,by decide,8,by decide,?_⟩
    change (opposite q)[9]! < (opposite q)[8]!
    rw [Rank.op_get q ⟨9,by decide⟩,Rank.op_get q ⟨8,by decide⟩]
    exact lt

def Certificate (q : RankOrder) : Prop :=
  ∃ w : Witness, approvedModel w.model = true ∧
    checkWitness w = true ∧ ∃ a ∈ w.claims.toList, a.ranks = q

/-- A lookup can use a new order without changing any coefficient or
multiplier. Only the claim field is replaced, by a singleton. -/
theorem lookup (proofs : ∀ ws ∈ batchParts, ∀ w ∈ Ordinary.selected false ws, Endpoints.OnCuts w)
    (q : RankOrder) (hq : eligible q = true) (hc : covered tables q = true) : Certificate q := by
  obtain ⟨ms,hm,hit⟩ := List.any_eq_true.mp hc
  rw [← tables_eq] at hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ws,hs,sel⟩ := List.mem_flatMap.mp hw
  obtain ⟨mem,flag⟩ := List.mem_filter.mp sel
  have unfixed : w.model.fixed = none := by
    cases z : w.model.fixed with
    | none => rfl
    | some v => simp [z] at flag
  have ok := (guards ws hs w mem).1
  have chosen : ∃ b : Bool, fits w.model.allowed.toList (oriented ⟨q,b⟩) = true := by
    rcases Bool.or_eq_true_iff.mp hit with left | right
    · exact ⟨false,left⟩
    · exact ⟨true,right⟩
  obtain ⟨b,hb⟩ := chosen
  obtain ⟨valid,i,hi,j,hj,lt⟩ := direction hq b
  let p : Claim := ⟨q,b⟩
  have subset : (chain (oriented p)).all w.model.allowed.contains = true := by
    apply Array.all_eq_true'.mpr
    intro c cc
    simpa using (fits_iff _ _).mp hb c cc
  have support : supportedClaim w.model (oriented p) = true := by
    have hv : validRank (oriented p) = true := valid
    rw [supportedClaim,unfixed,subset,hv]
    rfl
  have dom : within w.model p = true := by
    simp only [eligible,validRank,Bool.and_eq_true] at hq
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr hq.1.1.1.1.1,support⟩
  let w' : Witness := { w with «claims» := #[p] }
  refine ⟨w',ok,?_,p,by simp [w'],rfl⟩
  apply (witness_iff (w := w') ok rfl (by simpa [w'] using dom)).mpr
  apply proofs ws hs w sel #[p]
  change ∀ a ∈ [p], Endpoints.HasCut w.model (oriented a)
  rw [List.forall_mem_singleton]
  exact Endpoints.hasCut_of_lt support hi hj lt

def Remaining : Prop :=
  ∀ q, eligible q = true → leftOver tables q = true → Certificate q

theorem reduce (proofs : ∀ ws ∈ batchParts, ∀ w ∈ Ordinary.selected false ws, Endpoints.OnCuts w)
    (h : Remaining) : HighMinimumReduction := by
  apply m3_of_remaining
  intro q hq keep
  cases e : covered tables q with
  | true => exact lookup proofs q hq e
  | false => exact h q hq (by simp [leftOver,e,keep])

def LookupSpec : Prop :=
  (∀ ws ∈ batchParts, ∀ w ∈ Ordinary.selected false ws, Endpoints.OnCuts w) →
  ∀ q, eligible q = true → covered tables q = true →
    ∃ w : Witness, approvedModel w.model = true ∧
      checkWitness w = true ∧ ∃ a ∈ w.claims.toList, a.ranks = q
def ReduceSpec : Prop :=
  (∀ ws ∈ batchParts, ∀ w ∈ Ordinary.selected false ws, Endpoints.OnCuts w) →
    Remaining → HighMinimumReduction
#audit_task lookup : LookupSpec
#audit_task reduce : ReduceSpec
#print axioms reduce

end FivePointMonotone.Solutions.Main.Prefixes
