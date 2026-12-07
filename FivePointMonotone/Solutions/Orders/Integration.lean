import FivePointMonotone.Solutions.Orders.B01
import FivePointMonotone.Solutions.Orders.B02
import FivePointMonotone.Solutions.Orders.B06
import FivePointMonotone.Verification.TaskAudit

/- Integration check for #121, #123 and #122. Keep the three independent
quotations until their equality has been checked by the kernel. -/
namespace FivePointMonotone.Solutions.Orders.Integration
open FivePointMonotone.OrderCertificate Batches

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

theorem sameIndex : Enumeration.Decimal.registered = candidateList := by rfl

theorem index : IndexSpec candidateList := by
  rw [← sameIndex]
  exact Enumeration.Decimal.specification

theorem same01 : w01 = batch01Witnesses := by rfl
theorem same02 : w02 = batch02Witnesses := by rfl
theorem same03 : w03 = batch03Witnesses := by rfl
theorem same04 : w04 = batch04Witnesses := by rfl
theorem same05 : w05 = batch05Witnesses := by rfl
theorem same06 : w06 = batch06Witnesses := by rfl
theorem same07 : w07 = batch07Witnesses := by rfl
theorem same08 : w08 = batch08Witnesses := by rfl
theorem same09 : w09 = batch09Witnesses := by rfl
theorem same10 : w10 = batch10Witnesses := by rfl
theorem same11 : w11 = batch11Witnesses := by rfl
theorem same12 : w12 = batch12Witnesses := by rfl
theorem same13 : w13 = batch13Witnesses := by rfl
theorem same14 : w14 = batch14Witnesses := by rfl

theorem sameBatches : packets = batchParts := by
  simp only [packets,batchParts,same01,same02,same03,same04,same05,same06,
    same07,same08,same09,same10,same11,same12,same13,same14]

lemma accept {ws : Array Witness} {n k : ℕ} (inv : Inventory ws n k) (dom : InScope ws) :
    BatchSpec ws n k ↔ ∀ w ∈ ws.toList, PositiveResidual w := by
  simp only [BatchSpec,inv.1,inv.2.1,eq_self,true_and]
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  have h := List.all_eq_true.mp ((Array.all_toList).trans inv.2.2) w hw
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨ok,ne⟩ := h
  simp only [witness_iff ok ne (dom w hw),ok,eq_self,true_and]

/-- No price for changing the presentation of the input. -/
theorem checked : AllBatchesSpec ↔ Residuals := by
  simp only [Residuals,packets,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  constructor
  · intro h
    exact ⟨
      (accept inventory01 scope01).mp (same01.symm ▸ h.accepted01),
      (accept inventory02 scope02).mp (same02.symm ▸ h.accepted02),
      (accept inventory03 scope03).mp (same03.symm ▸ h.accepted03),
      (accept inventory04 scope04).mp (same04.symm ▸ h.accepted04),
      (accept inventory05 scope05).mp (same05.symm ▸ h.accepted05),
      (accept inventory06 scope06).mp (same06.symm ▸ h.accepted06),
      (accept inventory07 scope07).mp (same07.symm ▸ h.accepted07),
      (accept inventory08 scope08).mp (same08.symm ▸ h.accepted08),
      (accept inventory09 scope09).mp (same09.symm ▸ h.accepted09),
      (accept inventory10 scope10).mp (same10.symm ▸ h.accepted10),
      (accept inventory11 scope11).mp (same11.symm ▸ h.accepted11),
      (accept inventory12 scope12).mp (same12.symm ▸ h.accepted12),
      (accept inventory13 scope13).mp (same13.symm ▸ h.accepted13),
      (accept inventory14 scope14).mp (same14.symm ▸ h.accepted14)⟩
  · rintro ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14⟩
    exact ⟨
      same01 ▸ (accept inventory01 scope01).mpr h01,
      same02 ▸ (accept inventory02 scope02).mpr h02,
      same03 ▸ (accept inventory03 scope03).mpr h03,
      same04 ▸ (accept inventory04 scope04).mpr h04,
      same05 ▸ (accept inventory05 scope05).mpr h05,
      same06 ▸ (accept inventory06 scope06).mpr h06,
      same07 ▸ (accept inventory07 scope07).mpr h07,
      same08 ▸ (accept inventory08 scope08).mpr h08,
      same09 ▸ (accept inventory09 scope09).mpr h09,
      same10 ▸ (accept inventory10 scope10).mpr h10,
      same11 ▸ (accept inventory11 scope11).mpr h11,
      same12 ▸ (accept inventory12 scope12).mpr h12,
      same13 ▸ (accept inventory13 scope13).mpr h13,
      same14 ▸ (accept inventory14 scope14).mpr h14⟩

theorem coverage (h : Residuals) : CoverageSpec batchParts :=
  b06_spec index (checked.mpr h)

theorem three_checked : AllBatchesSpec ↔ Two.ThreeResiduals :=
  checked.trans Two.reduced

theorem three_coverage (h : Two.ThreeResiduals) : CoverageSpec batchParts :=
  coverage (Two.reduced.mpr h)

def RemainingArithmetic : Prop := AllBatchesSpec ↔ Two.ThreeResiduals
def RemainingCover : Prop := Two.ThreeResiduals → CoverageSpec batchParts
#audit_task three_checked : RemainingArithmetic
#audit_task three_coverage : RemainingCover

def SameIndex : Prop := Enumeration.Decimal.registered = candidateList
def Index : Prop := IndexSpec candidateList
def BatchesEq : Prop := packets = batchParts
def Arithmetic : Prop := AllBatchesSpec ↔ Residuals
def Cover : Prop := Residuals → CoverageSpec batchParts
#audit_task sameIndex : SameIndex
#audit_task index : Index
#audit_task sameBatches : BatchesEq
#audit_task checked : Arithmetic
#audit_task coverage : Cover
#print axioms coverage

end FivePointMonotone.Solutions.Orders.Integration
