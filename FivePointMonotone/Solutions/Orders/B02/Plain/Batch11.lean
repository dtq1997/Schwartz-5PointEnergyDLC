import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain11_36 from w11 batch11Data 36 axes [272] claims 6 cuts [54, 115, 155, 195, 222, 231]
plain_case plain11_56 from w11 batch11Data 56 axes [109] claims 1 cuts [61, 107, 162, 193, 197]
plain_case plain11_72 from w11 batch11Data 72 axes [200] claims 6 cuts [53, 83, 107, 129]
plain_case plain11_80 from w11 batch11Data 80 axes [80] claims 1 cuts [64, 117, 163, 168]
plain_case plain11_82 from w11 batch11Data 82 axes [100] claims 1 cuts [47, 86, 107]
plain_case plain11_83 from w11 batch11Data 83 axes [91] claims 2 cuts [55, 95, 126]
plain_case plain11_84 from w11 batch11Data 84 axes [90] claims 1 cuts [55, 83, 110, 125]
plain_case plain11_87 from w11 batch11Data 87 axes [107] claims 1 cuts [43, 63, 87, 93]
plain_case plain11_90 from w11 batch11Data 90 axes [101] claims 1 cuts [64, 109, 127]
plain_case plain11_91 from w11 batch11Data 91 axes [111] claims 1 cuts [53, 95, 97]
plain_case plain11_92 from w11 batch11Data 92 axes [80] claims 1 cuts [58, 107, 119]
plain_case plain11_93 from w11 batch11Data 93 axes [50] claims 1 cuts [56, 92, 112]
plain_case plain11_94 from w11 batch11Data 94 axes [80] claims 1 cuts [62, 104, 112]
plain_case plain11_95 from w11 batch11Data 95 axes [102] claims 1 cuts [54, 93, 100]
plain_case plain11_96 from w11 batch11Data 96 axes [80] claims 1 cuts [56, 91, 93]
plain_case plain11_97 from w11 batch11Data 97 axes [180] claims 4 cuts [44, 71]
plain_case plain11_98 from w11 batch11Data 98 axes [74] claims 1 cuts [58, 96, 104]
plain_case plain11_99 from w11 batch11Data 99 axes [101] claims 4 cuts []
plain_case plain11_100 from w11 batch11Data 100 axes [101] claims 2 cuts []
plain_case plain11_101 from w11 batch11Data 101 axes [120] claims 1 cuts []
plain_case plain11_102 from w11 batch11Data 102 axes [100] claims 1 cuts []
plain_case plain11_103 from w11 batch11Data 103 axes [90] claims 1 cuts []
plain_case plain11_105 from w11 batch11Data 105 axes [110] claims 1 cuts []
plain_case plain11_107 from w11 batch11Data 107 axes [100] claims 1 cuts []
plain_case plain11_108 from w11 batch11Data 108 axes [91] claims 1 cuts []
plain_case plain11_109 from w11 batch11Data 109 axes [130] claims 1 cuts []
plain_case plain11_110 from w11 batch11Data 110 axes [140] claims 2 cuts []
plain_case plain11_111 from w11 batch11Data 111 axes [94] claims 1 cuts []
plain_case plain11_112 from w11 batch11Data 112 axes [60] claims 1 cuts []
plain_case plain11_113 from w11 batch11Data 113 axes [81] claims 1 cuts []
plain_case plain11_114 from w11 batch11Data 114 axes [150] claims 1 cuts []
plain_case plain11_115 from w11 batch11Data 115 axes [130] claims 1 cuts []
plain_case plain11_116 from w11 batch11Data 116 axes [100] claims 1 cuts []

theorem part11 : Part w11 33 52 := by
  have list : selected w11 = [
      w11[36]!, w11[56]!, w11[72]!, w11[80]!, w11[82]!, w11[83]!,
      w11[84]!, w11[87]!, w11[90]!, w11[91]!, w11[92]!, w11[93]!,
      w11[94]!, w11[95]!, w11[96]!, w11[97]!, w11[98]!, w11[99]!,
      w11[100]!, w11[101]!, w11[102]!, w11[103]!, w11[105]!, w11[107]!,
      w11[108]!, w11[109]!, w11[110]!, w11[111]!, w11[112]!, w11[113]!,
      w11[114]!, w11[115]!, w11[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain11_36, plain11_56, plain11_72, plain11_80, plain11_82, plain11_83,
      plain11_84, plain11_87, plain11_90, plain11_91, plain11_92, plain11_93,
      plain11_94, plain11_95, plain11_96, plain11_97, plain11_98, plain11_99,
      plain11_100, plain11_101, plain11_102, plain11_103, plain11_105, plain11_107,
      plain11_108, plain11_109, plain11_110, plain11_111, plain11_112, plain11_113,
      plain11_114, plain11_115, plain11_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
