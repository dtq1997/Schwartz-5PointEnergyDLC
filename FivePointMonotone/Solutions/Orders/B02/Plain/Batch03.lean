import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain03_9 from w03 batch03Data 9 axes [400] claims 54 cuts [26, 52, 78, 104, 130, 156, 182, 208, 220]
plain_case plain03_11 from w03 batch03Data 11 axes [661, 342] claims 629 cuts [26, 52, 78, 104, 130, 143]
plain_case plain03_28 from w03 batch03Data 28 axes [660, 555] claims 676 cuts [26, 52, 78, 97]
plain_case plain03_46 from w03 batch03Data 46 axes [99] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 208, 231]
plain_case plain03_54 from w03 batch03Data 54 axes [100] claims 2 cuts [26, 52, 78, 104, 130, 156, 167]
plain_case plain03_65 from w03 batch03Data 65 axes [660] claims 424 cuts [26, 52]
plain_case plain03_67 from w03 batch03Data 67 axes [100] claims 1 cuts [26, 52, 78, 104, 130, 138]
plain_case plain03_71 from w03 batch03Data 71 axes [380] claims 118 cuts [26, 39]
plain_case plain03_74 from w03 batch03Data 74 axes [100] claims 4 cuts [26, 52, 78, 104, 124]
plain_case plain03_77 from w03 batch03Data 77 axes [232] claims 6 cuts [26, 52, 78, 104, 118]
plain_case plain03_79 from w03 batch03Data 79 axes [109] claims 2 cuts [26, 52, 78, 104, 115]
plain_case plain03_83 from w03 batch03Data 83 axes [100] claims 1 cuts [26, 52, 78, 104, 130, 156, 157]
plain_case plain03_84 from w03 batch03Data 84 axes [104] claims 1 cuts [26, 52, 78, 103]
plain_case plain03_90 from w03 batch03Data 90 axes [80] claims 1 cuts [26, 52, 78, 104, 126]
plain_case plain03_92 from w03 batch03Data 92 axes [145] claims 1 cuts [26, 52, 78, 79]
plain_case plain03_93 from w03 batch03Data 93 axes [100] claims 1 cuts [26, 52, 78, 104, 113]
plain_case plain03_94 from w03 batch03Data 94 axes [99] claims 1 cuts [26, 52, 78, 88]
plain_case plain03_95 from w03 batch03Data 95 axes [98] claims 1 cuts [26, 52, 78, 101]
plain_case plain03_96 from w03 batch03Data 96 axes [90] claims 1 cuts [26, 52, 77]
plain_case plain03_98 from w03 batch03Data 98 axes [180] claims 3 cuts [26, 52, 67]
plain_case plain03_99 from w03 batch03Data 99 axes [160] claims 1 cuts [26, 52, 75]
plain_case plain03_100 from w03 batch03Data 100 axes [90] claims 2 cuts [26, 49]
plain_case plain03_101 from w03 batch03Data 101 axes [120] claims 2 cuts [26, 52, 56]
plain_case plain03_102 from w03 batch03Data 102 axes [120] claims 1 cuts [26, 34]
plain_case plain03_103 from w03 batch03Data 103 axes [80] claims 1 cuts [26, 47]
plain_case plain03_104 from w03 batch03Data 104 axes [90] claims 2 cuts [26, 37]
plain_case plain03_105 from w03 batch03Data 105 axes [100] claims 1 cuts [26, 41]
plain_case plain03_106 from w03 batch03Data 106 axes [154] claims 2 cuts []
plain_case plain03_107 from w03 batch03Data 107 axes [105] claims 1 cuts [26, 44]
plain_case plain03_108 from w03 batch03Data 108 axes [70] claims 1 cuts [26, 37]
plain_case plain03_110 from w03 batch03Data 110 axes [92] claims 2 cuts []
plain_case plain03_111 from w03 batch03Data 111 axes [120] claims 1 cuts []
plain_case plain03_112 from w03 batch03Data 112 axes [110] claims 1 cuts []
plain_case plain03_113 from w03 batch03Data 113 axes [140] claims 3 cuts []
plain_case plain03_114 from w03 batch03Data 114 axes [130] claims 1 cuts []
plain_case plain03_115 from w03 batch03Data 115 axes [212] claims 1 cuts []
plain_case plain03_116 from w03 batch03Data 116 axes [192] claims 1 cuts []
plain_case plain03_117 from w03 batch03Data 117 axes [120] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 03. -/
theorem part03 : Part w03 38 1954 := by
  have selection : selected w03 = [
      w03[9]!, w03[11]!, w03[28]!, w03[46]!, w03[54]!, w03[65]!, w03[67]!, w03[71]!, w03[74]!,
      w03[77]!, w03[79]!, w03[83]!, w03[84]!, w03[90]!, w03[92]!, w03[93]!, w03[94]!,
      w03[95]!, w03[96]!, w03[98]!, w03[99]!, w03[100]!, w03[101]!, w03[102]!, w03[103]!,
      w03[104]!, w03[105]!, w03[106]!, w03[107]!, w03[108]!, w03[110]!, w03[111]!, w03[112]!,
      w03[113]!, w03[114]!, w03[115]!, w03[116]!, w03[117]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain03_9, plain03_11, plain03_28, plain03_46, plain03_54, plain03_65, plain03_67,
      plain03_71, plain03_74, plain03_77, plain03_79, plain03_83, plain03_84, plain03_90,
      plain03_92, plain03_93, plain03_94, plain03_95, plain03_96, plain03_98, plain03_99,
      plain03_100, plain03_101, plain03_102, plain03_103, plain03_104, plain03_105,
      plain03_106, plain03_107, plain03_108, plain03_110, plain03_111, plain03_112,
      plain03_113, plain03_114, plain03_115, plain03_116, plain03_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
