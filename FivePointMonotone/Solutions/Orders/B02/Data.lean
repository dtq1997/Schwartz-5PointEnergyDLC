import FivePointMonotone.TaskStatements.Coverage

namespace FivePointMonotone.Solutions.Orders.Batches

open Lean OrderCertificate

def Inventory (ws : Array Witness) (n k : ℕ) : Prop :=
  ws.size = n ∧ (ws.toList.map fun w => w.claims.size).sum = k ∧
  ws.all (fun w => approvedModel w.model && !w.claims.isEmpty) = true

-- Keep the data declarations and their finite checks sequential.
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
theorem inventory01 : Inventory batch01Witnesses 123 1191 := by
  unfold Inventory
  decide +kernel

theorem inventory02 : Inventory batch02Witnesses 123 518 := by
  unfold Inventory
  decide +kernel

theorem inventory03 : Inventory batch03Witnesses 123 3158 := by
  unfold Inventory
  decide +kernel

theorem inventory04 : Inventory batch04Witnesses 124 376 := by
  unfold Inventory
  decide +kernel

theorem inventory05 : Inventory batch05Witnesses 124 725 := by
  unfold Inventory
  decide +kernel

theorem inventory06 : Inventory batch06Witnesses 124 453 := by
  unfold Inventory
  decide +kernel

theorem inventory07 : Inventory batch07Witnesses 123 2387 := by
  unfold Inventory
  decide +kernel

theorem inventory08 : Inventory batch08Witnesses 124 1187 := by
  unfold Inventory
  decide +kernel

theorem inventory09 : Inventory batch09Witnesses 124 2164 := by
  unfold Inventory
  decide +kernel

theorem inventory10 : Inventory batch10Witnesses 124 1002 := by
  unfold Inventory
  decide +kernel

theorem inventory11 : Inventory batch11Witnesses 124 360 := by
  unfold Inventory
  decide +kernel

theorem inventory12 : Inventory batch12Witnesses 124 781 := by
  unfold Inventory
  decide +kernel

theorem inventory13 : Inventory batch13Witnesses 123 582 := by
  unfold Inventory
  decide +kernel

theorem inventory14 : Inventory batch14Witnesses 124 966 := by
  unfold Inventory
  decide +kernel

end FivePointMonotone.Solutions.Orders.Batches
