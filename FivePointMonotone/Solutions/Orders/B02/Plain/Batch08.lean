import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain08_37 from w08 batch08Data 37 axes [104] claims 1 cuts [56, 111, 140, 178, 215, 228]
plain_case plain08_38 from w08 batch08Data 38 axes [231] claims 6 cuts [56, 111, 141, 183, 214, 223]
plain_case plain08_55 from w08 batch08Data 55 axes [100] claims 1 cuts [55, 104, 140, 165, 166]
plain_case plain08_56 from w08 batch08Data 56 axes [90] claims 2 cuts [58, 107, 162, 196]
plain_case plain08_61 from w08 batch08Data 61 axes [90] claims 3 cuts [62, 107, 146, 183]
plain_case plain08_63 from w08 batch08Data 63 axes [100] claims 1 cuts [57, 96, 134, 148]
plain_case plain08_77 from w08 batch08Data 77 axes [90] claims 1 cuts [62, 107, 141, 143]
plain_case plain08_79 from w08 batch08Data 79 axes [94] claims 1 cuts [62, 95, 133, 139]
plain_case plain08_85 from w08 batch08Data 85 axes [90] claims 1 cuts [53, 91, 119]
plain_case plain08_86 from w08 batch08Data 86 axes [100] claims 1 cuts [46, 90, 95]
plain_case plain08_87 from w08 batch08Data 87 axes [90] claims 1 cuts [58, 95, 113]
plain_case plain08_89 from w08 batch08Data 89 axes [84] claims 1 cuts [67, 104, 131]
plain_case plain08_90 from w08 batch08Data 90 axes [118] claims 2 cuts [49, 75, 83]
plain_case plain08_91 from w08 batch08Data 91 axes [99] claims 1 cuts [48, 71, 96, 99]
plain_case plain08_92 from w08 batch08Data 92 axes [180] claims 3 cuts [49, 92, 94]
plain_case plain08_93 from w08 batch08Data 93 axes [100] claims 1 cuts [44, 75, 77]
plain_case plain08_94 from w08 batch08Data 94 axes [80] claims 1 cuts [53, 94, 106]
plain_case plain08_95 from w08 batch08Data 95 axes [80] claims 3 cuts [53, 95, 102]
plain_case plain08_96 from w08 batch08Data 96 axes [100] claims 1 cuts [57, 100]
plain_case plain08_97 from w08 batch08Data 97 axes [17] claims 1 cuts [51, 83, 85]
plain_case plain08_98 from w08 batch08Data 98 axes [134] claims 1 cuts []
plain_case plain08_99 from w08 batch08Data 99 axes [84] claims 1 cuts []
plain_case plain08_100 from w08 batch08Data 100 axes [40] claims 1 cuts [51, 78]
plain_case plain08_101 from w08 batch08Data 101 axes [80] claims 2 cuts []
plain_case plain08_102 from w08 batch08Data 102 axes [120] claims 2 cuts []
plain_case plain08_103 from w08 batch08Data 103 axes [115] claims 1 cuts []
plain_case plain08_104 from w08 batch08Data 104 axes [80] claims 1 cuts []
plain_case plain08_106 from w08 batch08Data 106 axes [110] claims 1 cuts []
plain_case plain08_107 from w08 batch08Data 107 axes [80] claims 1 cuts []
plain_case plain08_109 from w08 batch08Data 109 axes [135] claims 1 cuts []
plain_case plain08_110 from w08 batch08Data 110 axes [140] claims 2 cuts []
plain_case plain08_111 from w08 batch08Data 111 axes [145] claims 1 cuts []
plain_case plain08_112 from w08 batch08Data 112 axes [239] claims 1 cuts []
plain_case plain08_113 from w08 batch08Data 113 axes [150] claims 1 cuts []
plain_case plain08_114 from w08 batch08Data 114 axes [130] claims 3 cuts []
plain_case plain08_115 from w08 batch08Data 115 axes [120] claims 1 cuts []
plain_case plain08_116 from w08 batch08Data 116 axes [120] claims 2 cuts []

theorem part08 : Part w08 37 56 := by
  have list : selected w08 = [
      w08[37]!, w08[38]!, w08[55]!, w08[56]!, w08[61]!, w08[63]!,
      w08[77]!, w08[79]!, w08[85]!, w08[86]!, w08[87]!, w08[89]!,
      w08[90]!, w08[91]!, w08[92]!, w08[93]!, w08[94]!, w08[95]!,
      w08[96]!, w08[97]!, w08[98]!, w08[99]!, w08[100]!, w08[101]!,
      w08[102]!, w08[103]!, w08[104]!, w08[106]!, w08[107]!, w08[109]!,
      w08[110]!, w08[111]!, w08[112]!, w08[113]!, w08[114]!, w08[115]!,
      w08[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain08_37, plain08_38, plain08_55, plain08_56, plain08_61, plain08_63,
      plain08_77, plain08_79, plain08_85, plain08_86, plain08_87, plain08_89,
      plain08_90, plain08_91, plain08_92, plain08_93, plain08_94, plain08_95,
      plain08_96, plain08_97, plain08_98, plain08_99, plain08_100, plain08_101,
      plain08_102, plain08_103, plain08_104, plain08_106, plain08_107, plain08_109,
      plain08_110, plain08_111, plain08_112, plain08_113, plain08_114, plain08_115,
      plain08_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
