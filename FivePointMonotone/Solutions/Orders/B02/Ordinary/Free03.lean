import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free03_0 from w03 batch03Data 0 bits 60 axes [4600] claims 764 cuts [37, 82, 122, 144, 159, 167, 179, 187, 198, 210, 211, 372]
geometric_case free03_2 from w03 batch03Data 2 bits 80 axes [37] claims 22 cuts [64, 101, 122, 140, 159, 171, 276]

theorem free03 : Part false w03 2 786 := by
  have list : selected false w03 = [
      w03[0]!, w03[2]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free03_0, free03_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
