import FivePointMonotone.TaskStatements.Coverage

namespace FivePointMonotone.Solutions.Orders.Batches

open Lean OrderCertificate

/- Quote the original witnesses, including every signed multiplier.
No Boolean computed by the checker is copied into the proof. -/
deriving instance Lean.ToExpr for FivePointMonotone.Model
deriving instance Lean.ToExpr for FivePointMonotone.Claim
deriving instance Lean.ToExpr for FivePointMonotone.Witness

elab "witnesses% " id:ident : term => do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let some (.lit (.strVal s)) := (← getConstInfo n).value?
    | throwErrorAt id "expected the registered literal payload"
  return toExpr (← IO.ofExcept (decodeBatch s))

def Inventory (ws : Array Witness) (n k : ℕ) : Prop :=
  ws.size = n ∧ (ws.toList.map fun w => w.claims.size).sum = k ∧
  ws.all (fun w => approvedModel w.model && !w.claims.isEmpty) = true

-- Keep the data declarations and their finite checks sequential.
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
noncomputable def w01 : Array Witness := witnesses% batch01Data

theorem inventory01 : Inventory w01 123 1191 := by
  unfold Inventory
  decide +kernel

noncomputable def w02 : Array Witness := witnesses% batch02Data

theorem inventory02 : Inventory w02 123 518 := by
  unfold Inventory
  decide +kernel

noncomputable def w03 : Array Witness := witnesses% batch03Data

theorem inventory03 : Inventory w03 123 3158 := by
  unfold Inventory
  decide +kernel

noncomputable def w04 : Array Witness := witnesses% batch04Data

theorem inventory04 : Inventory w04 124 376 := by
  unfold Inventory
  decide +kernel

noncomputable def w05 : Array Witness := witnesses% batch05Data

theorem inventory05 : Inventory w05 124 725 := by
  unfold Inventory
  decide +kernel

noncomputable def w06 : Array Witness := witnesses% batch06Data

theorem inventory06 : Inventory w06 124 453 := by
  unfold Inventory
  decide +kernel

noncomputable def w07 : Array Witness := witnesses% batch07Data

theorem inventory07 : Inventory w07 123 2387 := by
  unfold Inventory
  decide +kernel

noncomputable def w08 : Array Witness := witnesses% batch08Data

theorem inventory08 : Inventory w08 124 1187 := by
  unfold Inventory
  decide +kernel

noncomputable def w09 : Array Witness := witnesses% batch09Data

theorem inventory09 : Inventory w09 124 2164 := by
  unfold Inventory
  decide +kernel

noncomputable def w10 : Array Witness := witnesses% batch10Data

theorem inventory10 : Inventory w10 124 1002 := by
  unfold Inventory
  decide +kernel

noncomputable def w11 : Array Witness := witnesses% batch11Data

theorem inventory11 : Inventory w11 124 360 := by
  unfold Inventory
  decide +kernel

noncomputable def w12 : Array Witness := witnesses% batch12Data

theorem inventory12 : Inventory w12 124 781 := by
  unfold Inventory
  decide +kernel

noncomputable def w13 : Array Witness := witnesses% batch13Data

theorem inventory13 : Inventory w13 123 582 := by
  unfold Inventory
  decide +kernel

noncomputable def w14 : Array Witness := witnesses% batch14Data

theorem inventory14 : Inventory w14 124 966 := by
  unfold Inventory
  decide +kernel

end FivePointMonotone.Solutions.Orders.Batches
