import FivePointMonotone.Solutions.Main.M3.Counting
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Main.Balance

open FivePointMonotone.Geometry OrderCertificate FivePointMonotone.Solutions.Orders
open Enumeration Enumeration.Bitmap

set_option maxHeartbeats 10000000 in
theorem by_reversal :
    (Decimal.registered.filter (fun q => obstruction q reversal)).length = 6505 := by
  rw [in_file (m := rejected reversal) (fun _ h => rejected_bit h _)]
  decide +kernel

set_option maxHeartbeats 15000000 in
theorem by_choices : (Decimal.registered.filter ruledOut).length = 6956 := by
  rw [in_file (m := anyOf choices rejected)
    (fun _ h => any_bit (g := obstruction _) fun a _ => rejected_bit h a)]
  decide +kernel

theorem remaining : (Decimal.registered.filter (fun q => !ruledOut q)).length = 8894 := by
  have total (l : List RankOrder) :
      (l.filter ruledOut).length + (l.filter (fun q => !ruledOut q)).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases h : ruledOut a <;> simp [h] <;> omega
  have h := total Decimal.registered
  rw [by_choices,Decimal.specification.2.1] at h
  exact Nat.add_left_cancel (show 6956 + _ = 6956 + 8894 from h)

def ReverseCount : Prop :=
  (Decimal.registered.filter (fun q => obstruction q reversal)).length = 6505
def AllCount : Prop := (Decimal.registered.filter ruledOut).length = 6956
def RemainingCount : Prop :=
  (Decimal.registered.filter (fun q => !ruledOut q)).length = 8894
#audit_task by_reversal : ReverseCount
#audit_task by_choices : AllCount
#audit_task remaining : RemainingCount
#print axioms by_choices

end FivePointMonotone.Solutions.Main.Balance
