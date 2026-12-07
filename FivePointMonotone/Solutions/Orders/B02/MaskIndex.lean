import FivePointMonotone.TaskStatements.Orders
import Std.Data.HashMap.Lemmas

namespace FivePointMonotone.Solutions.Orders.Batches.Gram

open Std HashMap

def locate (ms : Array Mask) (c : Mask) : ℕ :=
  (ms.foldl (fun (v,i) t => (if t == c then i else v,i+1)) (0,0)).1

theorem index (ms : Array Mask) :
    (fun c => (maskIndex ms).getD c 0) = locate ms := by
  funext c
  have step (l : List Mask) (m : HashMap Mask ℕ) (i : ℕ) :
      ((l.foldl (fun (map,n) t => (map.insert t n,n+1)) (m,i)).1).getD c 0 =
      (l.foldl (fun (v,n) t => (if t == c then n else v,n+1)) (m.getD c 0,i)).1 := by
    induction l generalizing m i with
    | nil => rfl
    | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih,getD_insert]
  simpa only [maskIndex,locate,Array.foldl_toList,getD_empty] using
    step ms.toList (∅ : HashMap Mask ℕ) 0

end FivePointMonotone.Solutions.Orders.Batches.Gram
