import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain01_60 from w01 batch01Data 60 axes [100] claims 3 cuts [26, 52, 78, 104, 130, 150]
plain_case plain01_63 from w01 batch01Data 63 axes [492] claims 453 cuts [26, 52, 53]
plain_case plain01_66 from w01 batch01Data 66 axes [100] claims 1 cuts [26, 52, 78, 104, 130, 139]
plain_case plain01_70 from w01 batch01Data 70 axes [90] claims 1 cuts [26, 52, 78, 104, 130, 156, 159]
plain_case plain01_71 from w01 batch01Data 71 axes [100] claims 12 cuts [26, 52, 78, 104, 129]
plain_case plain01_76 from w01 batch01Data 76 axes [117] claims 2 cuts [26, 52, 78, 104, 117]
plain_case plain01_77 from w01 batch01Data 77 axes [100] claims 1 cuts [26, 52, 78, 104, 117]
plain_case plain01_78 from w01 batch01Data 78 axes [1582] claims 201 cuts [26, 52, 53]
plain_case plain01_84 from w01 batch01Data 84 axes [109] claims 1 cuts [26, 52, 78, 104, 118]
plain_case plain01_86 from w01 batch01Data 86 axes [108] claims 1 cuts [26, 52, 78, 104, 112]
plain_case plain01_88 from w01 batch01Data 88 axes [94] claims 2 cuts [26, 52, 78, 104]
plain_case plain01_89 from w01 batch01Data 89 axes [145] claims 1 cuts [26, 52, 78, 84]
plain_case plain01_90 from w01 batch01Data 90 axes [80] claims 1 cuts [26, 52, 78, 104, 121]
plain_case plain01_92 from w01 batch01Data 92 axes [99] claims 1 cuts [26, 52, 78, 92]
plain_case plain01_96 from w01 batch01Data 96 axes [135] claims 1 cuts [26, 52, 69]
plain_case plain01_97 from w01 batch01Data 97 axes [19] claims 1 cuts [26, 52, 78, 104]
plain_case plain01_98 from w01 batch01Data 98 axes [90] claims 3 cuts [26, 52, 57]
plain_case plain01_99 from w01 batch01Data 99 axes [91] claims 2 cuts [26, 50]
plain_case plain01_101 from w01 batch01Data 101 axes [81] claims 2 cuts [26, 51]
plain_case plain01_102 from w01 batch01Data 102 axes [110] claims 1 cuts [26, 40]
plain_case plain01_103 from w01 batch01Data 103 axes [110] claims 2 cuts [26, 35]
plain_case plain01_104 from w01 batch01Data 104 axes [80] claims 3 cuts [26, 42]
plain_case plain01_105 from w01 batch01Data 105 axes [110] claims 1 cuts [26, 33]
plain_case plain01_106 from w01 batch01Data 106 axes [100] claims 2 cuts [26, 33]
plain_case plain01_107 from w01 batch01Data 107 axes [180] claims 2 cuts []
plain_case plain01_108 from w01 batch01Data 108 axes [136] claims 2 cuts []
plain_case plain01_109 from w01 batch01Data 109 axes [170] claims 1 cuts []
plain_case plain01_110 from w01 batch01Data 110 axes [140] claims 1 cuts []
plain_case plain01_111 from w01 batch01Data 111 axes [212] claims 1 cuts []
plain_case plain01_112 from w01 batch01Data 112 axes [212] claims 1 cuts []
plain_case plain01_113 from w01 batch01Data 113 axes [150] claims 1 cuts []
plain_case plain01_114 from w01 batch01Data 114 axes [160] claims 1 cuts []
plain_case plain01_115 from w01 batch01Data 115 axes [150] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 01. -/
theorem part01 : Part w01 33 710 := by
  have selection : selected w01 = [
      w01[60]!, w01[63]!, w01[66]!, w01[70]!, w01[71]!, w01[76]!, w01[77]!, w01[78]!,
      w01[84]!, w01[86]!, w01[88]!, w01[89]!, w01[90]!, w01[92]!, w01[96]!, w01[97]!,
      w01[98]!, w01[99]!, w01[101]!, w01[102]!, w01[103]!, w01[104]!, w01[105]!, w01[106]!,
      w01[107]!, w01[108]!, w01[109]!, w01[110]!, w01[111]!, w01[112]!, w01[113]!, w01[114]!,
      w01[115]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain01_60, plain01_63, plain01_66, plain01_70, plain01_71, plain01_76, plain01_77,
      plain01_78, plain01_84, plain01_86, plain01_88, plain01_89, plain01_90, plain01_92,
      plain01_96, plain01_97, plain01_98, plain01_99, plain01_101, plain01_102, plain01_103,
      plain01_104, plain01_105, plain01_106, plain01_107, plain01_108, plain01_109,
      plain01_110, plain01_111, plain01_112, plain01_113, plain01_114, plain01_115⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast
