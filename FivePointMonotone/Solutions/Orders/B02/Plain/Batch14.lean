import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain14_42 from w14 batch14Data 42 axes [100] claims 1 cuts [57, 102, 144, 184, 207]
plain_case plain14_58 from w14 batch14Data 58 axes [90] claims 2 cuts [62, 114, 160, 192]
plain_case plain14_60 from w14 batch14Data 60 axes [91] claims 1 cuts [57, 107, 146, 183, 185]
plain_case plain14_67 from w14 batch14Data 67 axes [90] claims 1 cuts [60, 103, 147, 169]
plain_case plain14_70 from w14 batch14Data 70 axes [100] claims 1 cuts [55, 87, 123, 132]
plain_case plain14_76 from w14 batch14Data 76 axes [117] claims 1 cuts [54, 86, 107, 120]
plain_case plain14_80 from w14 batch14Data 80 axes [80] claims 3 cuts [64, 107, 150, 169]
plain_case plain14_82 from w14 batch14Data 82 axes [107] claims 2 cuts [51, 73, 94, 109]
plain_case plain14_87 from w14 batch14Data 87 axes [121] claims 1 cuts [48, 77, 93]
plain_case plain14_88 from w14 batch14Data 88 axes [109] claims 1 cuts [45, 63, 84, 91]
plain_case plain14_89 from w14 batch14Data 89 axes [170] claims 140 cuts []
plain_case plain14_91 from w14 batch14Data 91 axes [100] claims 1 cuts [62, 108, 120]
plain_case plain14_93 from w14 batch14Data 93 axes [90] claims 2 cuts [47, 86, 91]
plain_case plain14_95 from w14 batch14Data 95 axes [90] claims 1 cuts [45, 80, 81]
plain_case plain14_96 from w14 batch14Data 96 axes [134] claims 1 cuts [48, 76]
plain_case plain14_97 from w14 batch14Data 97 axes [94] claims 1 cuts [51, 71]
plain_case plain14_98 from w14 batch14Data 98 axes [84] claims 1 cuts [60, 82]
plain_case plain14_99 from w14 batch14Data 99 axes [90] claims 1 cuts []
plain_case plain14_100 from w14 batch14Data 100 axes [90] claims 2 cuts []
plain_case plain14_101 from w14 batch14Data 101 axes [90] claims 2 cuts []
plain_case plain14_102 from w14 batch14Data 102 axes [92] claims 1 cuts []
plain_case plain14_103 from w14 batch14Data 103 axes [90] claims 2 cuts []
plain_case plain14_105 from w14 batch14Data 105 axes [110] claims 1 cuts []
plain_case plain14_107 from w14 batch14Data 107 axes [90] claims 2 cuts []
plain_case plain14_108 from w14 batch14Data 108 axes [115] claims 1 cuts []
plain_case plain14_109 from w14 batch14Data 109 axes [91] claims 1 cuts []
plain_case plain14_111 from w14 batch14Data 111 axes [130] claims 1 cuts []
plain_case plain14_113 from w14 batch14Data 113 axes [160] claims 1 cuts []
plain_case plain14_114 from w14 batch14Data 114 axes [160] claims 1 cuts []
plain_case plain14_115 from w14 batch14Data 115 axes [212] claims 2 cuts []
plain_case plain14_116 from w14 batch14Data 116 axes [103] claims 1 cuts []
plain_case plain14_117 from w14 batch14Data 117 axes [110] claims 1 cuts []

theorem part14 : Part w14 32 181 := by
  have list : selected w14 = [
      w14[42]!, w14[58]!, w14[60]!, w14[67]!, w14[70]!, w14[76]!,
      w14[80]!, w14[82]!, w14[87]!, w14[88]!, w14[89]!, w14[91]!,
      w14[93]!, w14[95]!, w14[96]!, w14[97]!, w14[98]!, w14[99]!,
      w14[100]!, w14[101]!, w14[102]!, w14[103]!, w14[105]!, w14[107]!,
      w14[108]!, w14[109]!, w14[111]!, w14[113]!, w14[114]!, w14[115]!,
      w14[116]!, w14[117]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain14_42, plain14_58, plain14_60, plain14_67, plain14_70, plain14_76,
      plain14_80, plain14_82, plain14_87, plain14_88, plain14_89, plain14_91,
      plain14_93, plain14_95, plain14_96, plain14_97, plain14_98, plain14_99,
      plain14_100, plain14_101, plain14_102, plain14_103, plain14_105, plain14_107,
      plain14_108, plain14_109, plain14_111, plain14_113, plain14_114, plain14_115,
      plain14_116, plain14_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
