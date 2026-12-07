import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain02_10 from w02 batch02Data 10 axes [940] claims 71 cuts [26, 52, 78, 104, 130, 156, 182, 208, 211]
plain_case plain02_19 from w02 batch02Data 19 axes [940] claims 71 cuts [26, 52, 78, 104, 130, 156, 182, 202]
plain_case plain02_43 from w02 batch02Data 43 axes [104] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 200]
plain_case plain02_45 from w02 batch02Data 45 axes [101] claims 1 cuts [26, 52, 78, 104, 130, 156, 182, 192]
plain_case plain02_46 from w02 batch02Data 46 axes [90] claims 1 cuts [26, 52, 78, 104, 130, 156, 182, 208, 230]
plain_case plain02_65 from w02 batch02Data 65 axes [90] claims 1 cuts [26, 52, 78, 104, 130, 156, 171]
plain_case plain02_68 from w02 batch02Data 68 axes [94] claims 2 cuts [26, 52, 78, 104, 130, 156, 162]
plain_case plain02_72 from w02 batch02Data 72 axes [132] claims 2 cuts [26, 52, 78, 104, 128]
plain_case plain02_73 from w02 batch02Data 73 axes [94] claims 1 cuts [26, 52, 78, 104, 130, 151]
plain_case plain02_74 from w02 batch02Data 74 axes [94] claims 3 cuts [26, 52, 78, 104, 130, 146]
plain_case plain02_85 from w02 batch02Data 85 axes [107] claims 2 cuts [26, 52, 78, 104, 115]
plain_case plain02_88 from w02 batch02Data 88 axes [70] claims 1 cuts [26, 52, 78, 104, 130, 156, 166]
plain_case plain02_91 from w02 batch02Data 91 axes [18] claims 1 cuts [26, 52, 78, 94]
plain_case plain02_92 from w02 batch02Data 92 axes [80] claims 1 cuts [26, 52, 78, 104, 114]
plain_case plain02_93 from w02 batch02Data 93 axes [94] claims 2 cuts [26, 52, 78, 86]
plain_case plain02_94 from w02 batch02Data 94 axes [80] claims 1 cuts [26, 52, 78, 103]
plain_case plain02_95 from w02 batch02Data 95 axes [100] claims 1 cuts [26, 52, 78, 96]
plain_case plain02_96 from w02 batch02Data 96 axes [210] claims 4 cuts [26, 52, 69]
plain_case plain02_97 from w02 batch02Data 97 axes [90] claims 2 cuts [26, 52, 68]
plain_case plain02_98 from w02 batch02Data 98 axes [102] claims 1 cuts [26, 43]
plain_case plain02_99 from w02 batch02Data 99 axes [90] claims 1 cuts [26, 52, 78, 81]
plain_case plain02_101 from w02 batch02Data 101 axes [80] claims 1 cuts [26, 52, 53]
plain_case plain02_102 from w02 batch02Data 102 axes [110] claims 1 cuts [26, 40]
plain_case plain02_104 from w02 batch02Data 104 axes [110] claims 3 cuts [26, 34]
plain_case plain02_105 from w02 batch02Data 105 axes [70] claims 1 cuts [26, 51]
plain_case plain02_106 from w02 batch02Data 106 axes [115] claims 1 cuts [26, 27]
plain_case plain02_107 from w02 batch02Data 107 axes [155] claims 1 cuts []
plain_case plain02_108 from w02 batch02Data 108 axes [170] claims 2 cuts []
plain_case plain02_109 from w02 batch02Data 109 axes [170] claims 1 cuts []
plain_case plain02_110 from w02 batch02Data 110 axes [120] claims 1 cuts []
plain_case plain02_111 from w02 batch02Data 111 axes [81] claims 1 cuts []
plain_case plain02_112 from w02 batch02Data 112 axes [110] claims 2 cuts []
plain_case plain02_113 from w02 batch02Data 113 axes [150] claims 1 cuts []
plain_case plain02_114 from w02 batch02Data 114 axes [140] claims 1 cuts []
plain_case plain02_115 from w02 batch02Data 115 axes [116] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 02. -/
theorem part02 : Part w02 35 190 := by
  have selection : selected w02 = [
      w02[10]!, w02[19]!, w02[43]!, w02[45]!, w02[46]!, w02[65]!, w02[68]!, w02[72]!,
      w02[73]!, w02[74]!, w02[85]!, w02[88]!, w02[91]!, w02[92]!, w02[93]!, w02[94]!,
      w02[95]!, w02[96]!, w02[97]!, w02[98]!, w02[99]!, w02[101]!, w02[102]!, w02[104]!,
      w02[105]!, w02[106]!, w02[107]!, w02[108]!, w02[109]!, w02[110]!, w02[111]!, w02[112]!,
      w02[113]!, w02[114]!, w02[115]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain02_10, plain02_19, plain02_43, plain02_45, plain02_46, plain02_65, plain02_68,
      plain02_72, plain02_73, plain02_74, plain02_85, plain02_88, plain02_91, plain02_92,
      plain02_93, plain02_94, plain02_95, plain02_96, plain02_97, plain02_98, plain02_99,
      plain02_101, plain02_102, plain02_104, plain02_105, plain02_106, plain02_107,
      plain02_108, plain02_109, plain02_110, plain02_111, plain02_112, plain02_113,
      plain02_114, plain02_115⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
