import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain07_59 from w07 batch07Data 59 axes [122] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 190]
plain_case plain07_63 from w07 batch07Data 63 axes [252] claims 8 cuts [26, 52, 78, 104, 130, 147]
plain_case plain07_75 from w07 batch07Data 75 axes [95] claims 2 cuts [26, 52, 78, 104, 130, 146]
plain_case plain07_81 from w07 batch07Data 81 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 164]
plain_case plain07_84 from w07 batch07Data 84 axes [109] claims 1 cuts [26, 52, 78, 101]
plain_case plain07_85 from w07 batch07Data 85 axes [91] claims 3 cuts [26, 52, 78, 104, 119]
plain_case plain07_86 from w07 batch07Data 86 axes [84] claims 1 cuts [26, 52, 78, 104, 130, 141]
plain_case plain07_87 from w07 batch07Data 87 axes [90] claims 1 cuts [26, 52, 78, 104, 114]
plain_case plain07_88 from w07 batch07Data 88 axes [90] claims 4 cuts [26, 52, 78, 104, 109]
plain_case plain07_89 from w07 batch07Data 89 axes [112] claims 1 cuts [26, 52, 78, 104, 107]
plain_case plain07_90 from w07 batch07Data 90 axes [90] claims 3 cuts [26, 52, 78, 100]
plain_case plain07_92 from w07 batch07Data 92 axes [99] claims 1 cuts [26, 52, 78, 94]
plain_case plain07_93 from w07 batch07Data 93 axes [80] claims 1 cuts [26, 52, 78, 104, 115]
plain_case plain07_96 from w07 batch07Data 96 axes [20] claims 1 cuts [26, 52, 78, 93]
plain_case plain07_97 from w07 batch07Data 97 axes [87] claims 2 cuts [26, 52, 78, 89]
plain_case plain07_98 from w07 batch07Data 98 axes [102] claims 2 cuts [26, 52, 78, 81]
plain_case plain07_99 from w07 batch07Data 99 axes [90] claims 1 cuts [26, 52, 55]
plain_case plain07_101 from w07 batch07Data 101 axes [80] claims 1 cuts [26, 52, 57]
plain_case plain07_103 from w07 batch07Data 103 axes [90] claims 2 cuts [26, 39]
plain_case plain07_104 from w07 batch07Data 104 axes [95] claims 2 cuts [26, 38]
plain_case plain07_105 from w07 batch07Data 105 axes [92] claims 1 cuts [26, 33]
plain_case plain07_106 from w07 batch07Data 106 axes [165] claims 1 cuts []
plain_case plain07_107 from w07 batch07Data 107 axes [100] claims 1 cuts [26, 35]
plain_case plain07_108 from w07 batch07Data 108 axes [88] claims 1 cuts [26, 38]
plain_case plain07_109 from w07 batch07Data 109 axes [105] claims 1 cuts []
plain_case plain07_110 from w07 batch07Data 110 axes [180] claims 4 cuts []
plain_case plain07_111 from w07 batch07Data 111 axes [140] claims 1 cuts []
plain_case plain07_112 from w07 batch07Data 112 axes [150] claims 1 cuts []
plain_case plain07_113 from w07 batch07Data 113 axes [212] claims 1 cuts []
plain_case plain07_114 from w07 batch07Data 114 axes [82] claims 1 cuts []
plain_case plain07_115 from w07 batch07Data 115 axes [192] claims 1 cuts []
plain_case plain07_116 from w07 batch07Data 116 axes [130] claims 2 cuts []
plain_case plain07_117 from w07 batch07Data 117 axes [172] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 07. -/
theorem part07 : Part w07 33 57 := by
  have selection : selected w07 = [
      w07[59]!, w07[63]!, w07[75]!, w07[81]!, w07[84]!, w07[85]!, w07[86]!, w07[87]!,
      w07[88]!, w07[89]!, w07[90]!, w07[92]!, w07[93]!, w07[96]!, w07[97]!, w07[98]!,
      w07[99]!, w07[101]!, w07[103]!, w07[104]!, w07[105]!, w07[106]!, w07[107]!, w07[108]!,
      w07[109]!, w07[110]!, w07[111]!, w07[112]!, w07[113]!, w07[114]!, w07[115]!, w07[116]!,
      w07[117]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain07_59, plain07_63, plain07_75, plain07_81, plain07_84, plain07_85, plain07_86,
      plain07_87, plain07_88, plain07_89, plain07_90, plain07_92, plain07_93, plain07_96,
      plain07_97, plain07_98, plain07_99, plain07_101, plain07_103, plain07_104, plain07_105,
      plain07_106, plain07_107, plain07_108, plain07_109, plain07_110, plain07_111,
      plain07_112, plain07_113, plain07_114, plain07_115, plain07_116, plain07_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
