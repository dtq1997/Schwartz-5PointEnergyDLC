import FivePointMonotone.Solutions.Orders.B02.Gram

namespace FivePointMonotone.Solutions.Orders.Batches.Gram

/- All two-factor witnesses without additional geometric inequalities.
The test uses the original signed weights, whether or not the model
also lists the (unused) stress rows. -/
def selected (ws : Array Witness) : List Witness :=
  ws.toList.filter fun w => !(w.model.three || w.model.geometry)

def Tested (w : Witness) : Prop :=
  (axes w.model.allowed).size ≤ 2^9 ∧
  w.multipliers.all (fun e => e.1 < 25) = true ∧ score w = true ∧
  w.claims.all (fun p => asymmetric (oriented p)) = true

def Part (ws : Array Witness) (n k : ℕ) : Prop :=
  (selected ws).length = n ∧ ((selected ws).map fun w => w.claims.size).sum = k ∧
  ∀ w ∈ selected ws, Tested w

theorem passes {ws : Array Witness} {n k : ℕ} (part : Part ws n k) (dom : InScope ws)
    (w : Witness) (hw : w ∈ ws.toList) (hs : (w.model.three || w.model.geometry) = false) :
    PositiveResidual w := by
  obtain ⟨b,u,h,a⟩ := part.2.2 w (List.mem_filter.mpr ⟨hw,by simp [hs]⟩)
  exact positive (by simpa using (Bool.or_eq_false_iff.mp hs).1) b u h a (dom w hw)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

local syntax "scan_diff " num " to " num : tactic
macro_rules
  | `(tactic| scan_diff $a:num to $b:num) => do
    let lo := a.getNat
    let hi := b.getNat
    if hi ≤ lo + 96 then
      `(tactic| decide +kernel)
    else
      let mid := Lean.Syntax.mkNumLit (toString ((lo+hi)/2))
      `(tactic| (refine combine (b := $mid) ?_ ?_; scan_diff $a to $mid; scan_diff $mid to $b))

local syntax "check_gram " num : tactic
macro_rules
  | `(tactic| check_gram $k:num) =>
    `(tactic| (refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
               refine different (n := $k) (by decide +kernel) ?_
               scan_diff 0 to $k))


theorem tested01 : Part w01 7 14 := by
  have list : selected w01 =
    [w01[116]!, w01[117]!, w01[118]!, w01[119]!, w01[120]!,
      w01[121]!, w01[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 6
  · check_gram 1
  · check_gram 3
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested02 : Part w02 7 13 := by
  have list : selected w02 =
    [w02[116]!, w02[117]!, w02[118]!, w02[119]!, w02[120]!,
      w02[121]!, w02[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 5
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested03 : Part w03 6 341 := by
  have list : selected w03 =
    [w03[109]!, w03[118]!, w03[119]!, w03[120]!, w03[121]!,
      w03[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 332
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested04 : Part w04 7 26 := by
  have list : selected w04 =
    [w04[114]!, w04[118]!, w04[119]!, w04[120]!, w04[121]!,
      w04[122]!, w04[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 12
  · check_gram 7
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested05 : Part w05 8 38 := by
  have list : selected w05 =
    [w05[114]!, w05[117]!, w05[118]!, w05[119]!, w05[120]!,
      w05[121]!, w05[122]!, w05[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 17
  · check_gram 12
  · check_gram 1
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested06 : Part w06 8 15 := by
  have list : selected w06 =
    [w06[116]!, w06[117]!, w06[118]!, w06[119]!, w06[120]!,
      w06[121]!, w06[122]!, w06[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 4
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2

theorem tested07 : Part w07 6 2140 := by
  have list : selected w07 =
    [w07[100]!, w07[118]!, w07[119]!, w07[120]!, w07[121]!,
      w07[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 2131
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested08 : Part w08 9 844 := by
  have list : selected w08 =
    [w08[105]!, w08[108]!, w08[117]!, w08[118]!, w08[119]!,
      w08[120]!, w08[121]!, w08[122]!, w08[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 450
  · check_gram 379
  · check_gram 6
  · check_gram 1
  · check_gram 4
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested09 : Part w09 9 1074 := by
  have list : selected w09 =
    [w09[106]!, w09[114]!, w09[117]!, w09[118]!, w09[119]!,
      w09[120]!, w09[121]!, w09[122]!, w09[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 1044
  · check_gram 20
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested10 : Part w10 7 47 := by
  have list : selected w10 =
    [w10[114]!, w10[118]!, w10[119]!, w10[120]!, w10[121]!,
      w10[122]!, w10[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 36
  · check_gram 4
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested11 : Part w11 7 11 := by
  have list : selected w11 =
    [w11[117]!, w11[118]!, w11[119]!, w11[120]!, w11[121]!,
      w11[122]!, w11[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 3
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

theorem tested12 : Part w12 7 14 := by
  have list : selected w12 =
    [w12[117]!, w12[118]!, w12[119]!, w12[120]!, w12[121]!,
      w12[122]!, w12[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 6
  · check_gram 1
  · check_gram 3
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 1

theorem tested13 : Part w13 6 342 := by
  have list : selected w13 =
    [w13[109]!, w13[118]!, w13[119]!, w13[120]!, w13[121]!,
      w13[122]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · check_gram 336
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1

theorem tested14 : Part w14 8 351 := by
  have list : selected w14 =
    [w14[110]!, w14[112]!, w14[118]!, w14[119]!, w14[120]!,
      w14[121]!, w14[122]!, w14[123]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_gram 272
  · check_gram 72
  · check_gram 1
  · check_gram 1
  · check_gram 1
  · check_gram 2
  · check_gram 1
  · check_gram 1

/-- The number of witnesses and the number of claims discharged here. -/
theorem counts : (packets.map fun ws => (selected ws).length).sum = 102 ∧
    (packets.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 5270 := by
  simp only [packets,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    tested01.1,tested01.2.1,
    tested02.1,tested02.2.1,
    tested03.1,tested03.2.1,
    tested04.1,tested04.2.1,
    tested05.1,tested05.2.1,
    tested06.1,tested06.2.1,
    tested07.1,tested07.2.1,
    tested08.1,tested08.2.1,
    tested09.1,tested09.2.1,
    tested10.1,tested10.2.1,
    tested11.1,tested11.2.1,
    tested12.1,tested12.2.1,
    tested13.1,tested13.2.1,
    tested14.1,tested14.2.1]
  decide

theorem nongeometric : ∀ ws ∈ packets, ∀ w ∈ ws.toList,
    (w.model.three || w.model.geometry) = false → PositiveResidual w := by
  simp only [packets,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨passes tested01 scope01,
    passes tested02 scope02,
    passes tested03 scope03,
    passes tested04 scope04,
    passes tested05 scope05,
    passes tested06 scope06,
    passes tested07 scope07,
    passes tested08 scope08,
    passes tested09 scope09,
    passes tested10 scope10,
    passes tested11 scope11,
    passes tested12 scope12,
    passes tested13 scope13,
    passes tested14 scope14⟩

def RemainingResiduals : Prop :=
  ∀ ws ∈ packets, ∀ w ∈ ws.toList,
    (w.model.three || w.model.geometry) = true → PositiveResidual w

theorem reduced : Residuals ↔ RemainingResiduals := by
  refine ⟨fun h ws hs w hw _ => h ws hs w hw,?_⟩
  intro h ws hs w hw
  cases e : (w.model.three || w.model.geometry) with
  | false => exact nongeometric ws hs w hw e
  | true => exact h ws hs w hw e

end FivePointMonotone.Solutions.Orders.Batches.Gram
