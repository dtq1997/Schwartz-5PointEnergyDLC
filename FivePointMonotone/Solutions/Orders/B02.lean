import FivePointMonotone.Solutions.Orders.B02.TwoChecks

namespace FivePointMonotone.Solutions.Orders

open OrderCertificate
open Batches

theorem b02_iff (read : Readback) : AllBatchesAccepted ↔ Residuals := by
  simp only [Readback,coveragePayloads,packets,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at read
  obtain ⟨r01, r02, r03, r04, r05, r06, r07, r08, r09, r10, r11, r12, r13, r14⟩ := read
  simp only [Residuals,packets,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  constructor
  · intro h
    exact ⟨
    (batch_iff r01 inventory01 scope01).mp h.accepted01,
    (batch_iff r02 inventory02 scope02).mp h.accepted02,
    (batch_iff r03 inventory03 scope03).mp h.accepted03,
    (batch_iff r04 inventory04 scope04).mp h.accepted04,
    (batch_iff r05 inventory05 scope05).mp h.accepted05,
    (batch_iff r06 inventory06 scope06).mp h.accepted06,
    (batch_iff r07 inventory07 scope07).mp h.accepted07,
    (batch_iff r08 inventory08 scope08).mp h.accepted08,
    (batch_iff r09 inventory09 scope09).mp h.accepted09,
    (batch_iff r10 inventory10 scope10).mp h.accepted10,
    (batch_iff r11 inventory11 scope11).mp h.accepted11,
    (batch_iff r12 inventory12 scope12).mp h.accepted12,
    (batch_iff r13 inventory13 scope13).mp h.accepted13,
    (batch_iff r14 inventory14 scope14).mp h.accepted14⟩
  · rintro ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14⟩
    exact ⟨
    (batch_iff r01 inventory01 scope01).mpr h01,
    (batch_iff r02 inventory02 scope02).mpr h02,
    (batch_iff r03 inventory03 scope03).mpr h03,
    (batch_iff r04 inventory04 scope04).mpr h04,
    (batch_iff r05 inventory05 scope05).mpr h05,
    (batch_iff r06 inventory06 scope06).mpr h06,
    (batch_iff r07 inventory07 scope07).mpr h07,
    (batch_iff r08 inventory08 scope08).mpr h08,
    (batch_iff r09 inventory09 scope09).mpr h09,
    (batch_iff r10 inventory10 scope10).mpr h10,
    (batch_iff r11 inventory11 scope11).mpr h11,
    (batch_iff r12 inventory12 scope12).mpr h12,
    (batch_iff r13 inventory13 scope13).mpr h13,
    (batch_iff r14 inventory14 scope14).mpr h14⟩

theorem b02_of (read : Readback) (arithmetic : Residuals) : AllBatchesAccepted :=
  (b02_iff read).mpr arithmetic

/-- The fixed batches, after discharging all two-factor witnesses
which do not need a geometric inequality. -/
theorem b02_remaining (read : Readback) : AllBatchesAccepted ↔ Gram.RemainingResiduals :=
  (b02_iff read).trans Gram.reduced

/-- Every two-factor witness has now been replayed. -/
theorem b02_three (read : Readback) : AllBatchesAccepted ↔ Two.ThreeResiduals :=
  (b02_iff read).trans Two.reduced

end FivePointMonotone.Solutions.Orders
