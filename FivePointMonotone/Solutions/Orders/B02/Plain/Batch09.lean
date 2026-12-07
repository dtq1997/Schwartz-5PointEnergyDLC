import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain09_23 from w09 batch09Data 23 axes [433, 423, 413, 366] claims 135 cuts [36, 66, 93, 115]
plain_case plain09_51 from w09 batch09Data 51 axes [90] claims 2 cuts [62, 113, 154, 196, 215]
plain_case plain09_61 from w09 batch09Data 61 axes [100] claims 2 cuts [56, 90, 132, 151]
plain_case plain09_69 from w09 batch09Data 69 axes [90] claims 1 cuts [60, 107, 148, 165]
plain_case plain09_71 from w09 batch09Data 71 axes [100] claims 2 cuts [55, 89, 123, 130]
plain_case plain09_72 from w09 batch09Data 72 axes [90] claims 1 cuts [65, 107, 146, 157]
plain_case plain09_76 from w09 batch09Data 76 axes [90] claims 1 cuts [65, 103, 141, 146]
plain_case plain09_78 from w09 batch09Data 78 axes [101] claims 7 cuts [50, 76, 98, 116]
plain_case plain09_80 from w09 batch09Data 80 axes [90] claims 2 cuts [59, 105, 136]
plain_case plain09_88 from w09 batch09Data 88 axes [97] claims 2 cuts [48, 75, 103, 110]
plain_case plain09_89 from w09 batch09Data 89 axes [90] claims 1 cuts [50, 77, 104, 106]
plain_case plain09_91 from w09 batch09Data 91 axes [80] claims 1 cuts [64, 115, 123]
plain_case plain09_93 from w09 batch09Data 93 axes [90] claims 2 cuts [48, 83, 92]
plain_case plain09_95 from w09 batch09Data 95 axes [20] claims 1 cuts [56, 81, 101]
plain_case plain09_96 from w09 batch09Data 96 axes [100] claims 3 cuts [42, 63]
plain_case plain09_97 from w09 batch09Data 97 axes [131] claims 2 cuts []
plain_case plain09_98 from w09 batch09Data 98 axes [74] claims 1 cuts [73, 104]
plain_case plain09_99 from w09 batch09Data 99 axes [100] claims 1 cuts []
plain_case plain09_100 from w09 batch09Data 100 axes [91] claims 1 cuts []
plain_case plain09_101 from w09 batch09Data 101 axes [100] claims 1 cuts []
plain_case plain09_102 from w09 batch09Data 102 axes [115] claims 1 cuts []
plain_case plain09_103 from w09 batch09Data 103 axes [80] claims 1 cuts []
plain_case plain09_104 from w09 batch09Data 104 axes [120] claims 1 cuts []
plain_case plain09_105 from w09 batch09Data 105 axes [110] claims 1 cuts []
plain_case plain09_108 from w09 batch09Data 108 axes [135] claims 1 cuts []
plain_case plain09_109 from w09 batch09Data 109 axes [180] claims 1 cuts []
plain_case plain09_110 from w09 batch09Data 110 axes [160] claims 1 cuts []
plain_case plain09_111 from w09 batch09Data 111 axes [17] claims 1 cuts []
plain_case plain09_112 from w09 batch09Data 112 axes [135] claims 1 cuts []
plain_case plain09_113 from w09 batch09Data 113 axes [150] claims 2 cuts []
plain_case plain09_115 from w09 batch09Data 115 axes [71] claims 1 cuts []
plain_case plain09_116 from w09 batch09Data 116 axes [120] claims 1 cuts []

theorem part09 : Part w09 32 182 := by
  have list : selected w09 = [
      w09[23]!, w09[51]!, w09[61]!, w09[69]!, w09[71]!, w09[72]!,
      w09[76]!, w09[78]!, w09[80]!, w09[88]!, w09[89]!, w09[91]!,
      w09[93]!, w09[95]!, w09[96]!, w09[97]!, w09[98]!, w09[99]!,
      w09[100]!, w09[101]!, w09[102]!, w09[103]!, w09[104]!, w09[105]!,
      w09[108]!, w09[109]!, w09[110]!, w09[111]!, w09[112]!, w09[113]!,
      w09[115]!, w09[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain09_23, plain09_51, plain09_61, plain09_69, plain09_71, plain09_72,
      plain09_76, plain09_78, plain09_80, plain09_88, plain09_89, plain09_91,
      plain09_93, plain09_95, plain09_96, plain09_97, plain09_98, plain09_99,
      plain09_100, plain09_101, plain09_102, plain09_103, plain09_104, plain09_105,
      plain09_108, plain09_109, plain09_110, plain09_111, plain09_112, plain09_113,
      plain09_115, plain09_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
