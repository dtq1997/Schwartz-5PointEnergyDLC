import FivePointMonotone.Solutions.Orders.B02.Two
import FivePointMonotone.Solutions.Orders.B02.GramChecks

namespace FivePointMonotone.Solutions.Orders.Batches.Two
open OrderCertificate

def selected (ws : Array Witness) : List Witness :=
  ws.toList.filter fun w => !w.model.three && w.model.geometry

def Part (ws : Array Witness) (n k : ℕ) : Prop :=
  (selected ws).length = n ∧ ((selected ws).map fun w => w.claims.size).sum = k ∧
  ∀ w ∈ selected ws, PositiveResidual w

theorem passes {ws : Array Witness} {n k : ℕ} (part : Part ws n k)
    (w : Witness) (hw : w ∈ ws.toList) (ht : w.model.three = false)
    (hg : w.model.geometry = true) : PositiveResidual w :=
  part.2.2 w (List.mem_filter.mpr ⟨hw,by simp [ht,hg]⟩)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

local syntax "empty_cut " num : tactic
macro_rules
  | `(tactic| empty_cut $i:num) =>
    `(tactic| exact positive (i := $i) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem tested01 : Part w01 3 53 := by
  have list : selected w01 = [w01[91]!, w01[95]!, w01[100]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_⟩
  · empty_cut 170
  · empty_cut 154
  · empty_cut 110

theorem tested02 : Part w02 2 2 := by
  have list : selected w02 = [w02[100]!, w02[103]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_⟩
  · empty_cut 110
  · empty_cut 100

theorem tested03 : Part w03 0 0 := by
  have list : selected w03 = [] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp

theorem tested04 : Part w04 2 46 := by
  have list : selected w04 = [w04[92]!, w04[104]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_⟩
  · empty_cut 170
  · empty_cut 100

theorem tested05 : Part w05 1 2 := by
  have list : selected w05 = [w05[104]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · empty_cut 109

theorem tested06 : Part w06 2 8 := by
  have list : selected w06 = [w06[93]!, w06[106]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_⟩
  · empty_cut 174
  · empty_cut 99

theorem tested07 : Part w07 1 2 := by
  have list : selected w07 = [w07[102]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · empty_cut 119

theorem tested08 : Part w08 0 0 := by
  have list : selected w08 = [] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp

theorem tested09 : Part w09 1 1 := by
  have list : selected w09 = [w09[107]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · empty_cut 99

theorem tested10 : Part w10 0 0 := by
  have list : selected w10 = [] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp

theorem tested11 : Part w11 2 2 := by
  have list : selected w11 = [w11[104]!, w11[106]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_⟩
  · empty_cut 100
  · empty_cut 90

theorem tested12 : Part w12 1 455 := by
  have list : selected w12 = [w12[57]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  · empty_cut 239

theorem tested13 : Part w13 0 0 := by
  have list : selected w13 = [] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp

theorem tested14 : Part w14 2 61 := by
  have list : selected w14 = [w14[94]!, w14[104]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_⟩
  · empty_cut 170
  · empty_cut 109

theorem counts : (packets.map fun ws => (selected ws).length).sum = 17 ∧
    (packets.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 632 := by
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

theorem geometric : ∀ ws ∈ packets, ∀ w ∈ ws.toList, w.model.three = false →
    w.model.geometry = true → PositiveResidual w := by
  simp only [packets,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨passes tested01,
    passes tested02,
    passes tested03,
    passes tested04,
    passes tested05,
    passes tested06,
    passes tested07,
    passes tested08,
    passes tested09,
    passes tested10,
    passes tested11,
    passes tested12,
    passes tested13,
    passes tested14⟩

theorem complete : ∀ ws ∈ packets, ∀ w ∈ ws.toList, w.model.three = false →
    PositiveResidual w := by
  intro ws hs w hw ht
  cases e : w.model.geometry with
  | true => exact geometric ws hs w hw ht e
  | false => exact Gram.nongeometric ws hs w hw (by simp [ht,e])

private theorem from_inventory {ws : Array Witness} {n k : ℕ}
    (inv : Inventory ws n k) (dom : InScope ws) (hs : ws ∈ packets) :
    ∀ w ∈ ws.toList, w.model.three = false →
      approvedModel w.model = true ∧ checkWitness w = true := by
  intro w hw ht
  have h := List.all_eq_true.mp ((Array.all_toList).trans inv.2.2) w hw
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨h.1,(witness_iff h.1 h.2 (dom w hw)).mpr (complete ws hs w hw ht)⟩

/-- An unconditional result about the original checker on the typed
witnesses, including its model guard, multiplier checks and all claims. -/
theorem accepted : ∀ ws ∈ packets, ∀ w ∈ ws.toList, w.model.three = false →
    approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hs
  have mem := hs
  simp only [packets,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_inventory inventory01 scope01 hs
  · exact from_inventory inventory02 scope02 hs
  · exact from_inventory inventory03 scope03 hs
  · exact from_inventory inventory04 scope04 hs
  · exact from_inventory inventory05 scope05 hs
  · exact from_inventory inventory06 scope06 hs
  · exact from_inventory inventory07 scope07 hs
  · exact from_inventory inventory08 scope08 hs
  · exact from_inventory inventory09 scope09 hs
  · exact from_inventory inventory10 scope10 hs
  · exact from_inventory inventory11 scope11 hs
  · exact from_inventory inventory12 scope12 hs
  · exact from_inventory inventory13 scope13 hs
  · exact from_inventory inventory14 scope14 hs

def ThreeResiduals : Prop :=
  ∀ ws ∈ packets, ∀ w ∈ ws.toList, w.model.three = true → PositiveResidual w

theorem reduced : Residuals ↔ ThreeResiduals := by
  refine ⟨fun h ws hs w hw _ => h ws hs w hw,?_⟩
  intro h ws hs w hw
  cases e : w.model.three with
  | false => exact complete ws hs w hw e
  | true => exact h ws hs w hw e

end FivePointMonotone.Solutions.Orders.Batches.Two
