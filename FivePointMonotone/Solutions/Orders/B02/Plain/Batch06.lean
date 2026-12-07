import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain06_6 from w06 batch06Data 6 axes [630, 366, 453, 473] claims 42 cuts [26, 52, 78, 104, 130, 156, 175]
plain_case plain06_40 from w06 batch06Data 40 axes [430] claims 88 cuts [26, 52, 78, 103]
plain_case plain06_54 from w06 batch06Data 54 axes [211] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 203]
plain_case plain06_78 from w06 batch06Data 78 axes [112] claims 2 cuts [26, 52, 78, 104, 130, 140]
plain_case plain06_79 from w06 batch06Data 79 axes [112] claims 5 cuts [26, 52, 78, 104, 130, 138]
plain_case plain06_80 from w06 batch06Data 80 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 168]
plain_case plain06_84 from w06 batch06Data 84 axes [100] claims 4 cuts [26, 52, 78, 100]
plain_case plain06_85 from w06 batch06Data 85 axes [107] claims 1 cuts [26, 52, 78, 104, 120]
plain_case plain06_87 from w06 batch06Data 87 axes [80] claims 2 cuts [26, 52, 78, 104, 130, 140]
plain_case plain06_88 from w06 batch06Data 88 axes [90] claims 3 cuts [26, 52, 78, 104, 109]
plain_case plain06_89 from w06 batch06Data 89 axes [70] claims 1 cuts [26, 52, 78, 104, 130, 156, 167]
plain_case plain06_91 from w06 batch06Data 91 axes [90] claims 3 cuts [26, 52, 78, 99]
plain_case plain06_92 from w06 batch06Data 92 axes [100] claims 1 cuts [26, 52, 78]
plain_case plain06_94 from w06 batch06Data 94 axes [21] claims 1 cuts [26, 52, 78, 86]
plain_case plain06_96 from w06 batch06Data 96 axes [80] claims 1 cuts [26, 52, 78, 97]
plain_case plain06_97 from w06 batch06Data 97 axes [200] claims 4 cuts [26, 52, 57]
plain_case plain06_98 from w06 batch06Data 98 axes [100] claims 3 cuts [26, 52, 55]
plain_case plain06_99 from w06 batch06Data 99 axes [100] claims 1 cuts [26, 50]
plain_case plain06_100 from w06 batch06Data 100 axes [160] claims 2 cuts [26, 52, 61]
plain_case plain06_101 from w06 batch06Data 101 axes [80] claims 1 cuts [26, 52, 56]
plain_case plain06_102 from w06 batch06Data 102 axes [80] claims 1 cuts [26, 50]
plain_case plain06_103 from w06 batch06Data 103 axes [200] claims 4 cuts [26, 32]
plain_case plain06_104 from w06 batch06Data 104 axes [91] claims 1 cuts [26, 37]
plain_case plain06_105 from w06 batch06Data 105 axes [90] claims 2 cuts [26, 33]
plain_case plain06_107 from w06 batch06Data 107 axes [125] claims 1 cuts []
plain_case plain06_108 from w06 batch06Data 108 axes [145] claims 2 cuts []
plain_case plain06_109 from w06 batch06Data 109 axes [135] claims 2 cuts []
plain_case plain06_110 from w06 batch06Data 110 axes [130] claims 1 cuts []
plain_case plain06_111 from w06 batch06Data 111 axes [92] claims 1 cuts []
plain_case plain06_112 from w06 batch06Data 112 axes [140] claims 2 cuts []
plain_case plain06_113 from w06 batch06Data 113 axes [120] claims 1 cuts []
plain_case plain06_114 from w06 batch06Data 114 axes [110] claims 1 cuts []
plain_case plain06_115 from w06 batch06Data 115 axes [130] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 06. -/
theorem part06 : Part w06 33 188 := by
  have selection : selected w06 = [
      w06[6]!, w06[40]!, w06[54]!, w06[78]!, w06[79]!, w06[80]!, w06[84]!, w06[85]!, w06[87]!,
      w06[88]!, w06[89]!, w06[91]!, w06[92]!, w06[94]!, w06[96]!, w06[97]!, w06[98]!,
      w06[99]!, w06[100]!, w06[101]!, w06[102]!, w06[103]!, w06[104]!, w06[105]!, w06[107]!,
      w06[108]!, w06[109]!, w06[110]!, w06[111]!, w06[112]!, w06[113]!, w06[114]!, w06[115]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain06_6, plain06_40, plain06_54, plain06_78, plain06_79, plain06_80, plain06_84,
      plain06_85, plain06_87, plain06_88, plain06_89, plain06_91, plain06_92, plain06_94,
      plain06_96, plain06_97, plain06_98, plain06_99, plain06_100, plain06_101, plain06_102,
      plain06_103, plain06_104, plain06_105, plain06_107, plain06_108, plain06_109,
      plain06_110, plain06_111, plain06_112, plain06_113, plain06_114, plain06_115⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
