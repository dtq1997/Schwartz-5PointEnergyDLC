import FivePointMonotone.Solutions.Orders.B02.Data

namespace FivePointMonotone.Solutions.Orders.Batches

open OrderCertificate

/-- Both the submitted order and its orientation are checked. -/
def within (m : Model) (p : Claim) : Bool :=
  p.ranks.size == 10 && p.ranks.all (· < 10) && supportedClaim m (oriented p)

def InScope (ws : Array Witness) : Prop :=
  ∀ w ∈ ws.toList, ∀ p ∈ w.claims.toList, within w.model p = true

def rows (ws : Array Witness) : Array (Model × Claim) :=
  (ws.toList.flatMap fun w => w.claims.toList.map fun p => (w.model,p)).toArray

def chunk (ws : Array Witness) (a b : ℕ) : Bool :=
  (rows ws).all (fun x => within x.1 x.2) a b

lemma join {ws : Array Witness} {a b c : ℕ}
    (left : chunk ws a b = true) (right : chunk ws b c = true) : chunk ws a c = true := by
  unfold chunk at *
  rw [Array.all_iff_forall] at *
  intro i hi h
  by_cases e : i < b
  · exact left i hi ⟨h.1,e⟩
  · exact right i hi ⟨le_of_not_gt e,h.2⟩

lemma inScope {ws : Array Witness} {n k : ℕ}
    (inv : Inventory ws n k) (h : chunk ws 0 k = true) : InScope ws := by
  have size : (rows ws).size = k := by
    simpa [rows,List.length_flatMap,Function.comp_def] using inv.2.1
  have ok : (rows ws).all (fun x => within x.1 x.2) = true := by
    unfold chunk at h
    rw [← size] at h
    exact h
  intro w hw p hp
  apply Array.all_eq_true'.mp ok (w.model,p)
  apply List.mem_toArray.mpr
  exact List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

/- Bisection bounds the memory of an individual kernel reduction even
for a single witness containing thousands of claims. The tactic only
chooses cut positions. Every leaf runs the original rank predicates. -/
local syntax "scan_claims " num " to " num : tactic
macro_rules
  | `(tactic| scan_claims $a:num to $b:num) => do
    let lo := a.getNat
    let hi := b.getNat
    if hi ≤ lo + 32 then
      `(tactic| decide +kernel)
    else
      let mid := Lean.Syntax.mkNumLit (toString ((lo+hi)/2))
      `(tactic| (refine join (b := $mid) ?_ ?_; scan_claims $a to $mid; scan_claims $mid to $b))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000000

theorem scope01 : InScope batch01Witnesses := by
  apply inScope inventory01
  scan_claims 0 to 1191

theorem scope02 : InScope batch02Witnesses := by
  apply inScope inventory02
  scan_claims 0 to 518

theorem scope03 : InScope batch03Witnesses := by
  apply inScope inventory03
  scan_claims 0 to 3158

theorem scope04 : InScope batch04Witnesses := by
  apply inScope inventory04
  scan_claims 0 to 376

theorem scope05 : InScope batch05Witnesses := by
  apply inScope inventory05
  scan_claims 0 to 725

theorem scope06 : InScope batch06Witnesses := by
  apply inScope inventory06
  scan_claims 0 to 453

theorem scope07 : InScope batch07Witnesses := by
  apply inScope inventory07
  scan_claims 0 to 2387

theorem scope08 : InScope batch08Witnesses := by
  apply inScope inventory08
  scan_claims 0 to 1187

theorem scope09 : InScope batch09Witnesses := by
  apply inScope inventory09
  scan_claims 0 to 2164

theorem scope10 : InScope batch10Witnesses := by
  apply inScope inventory10
  scan_claims 0 to 1002

theorem scope11 : InScope batch11Witnesses := by
  apply inScope inventory11
  scan_claims 0 to 360

theorem scope12 : InScope batch12Witnesses := by
  apply inScope inventory12
  scan_claims 0 to 781

theorem scope13 : InScope batch13Witnesses := by
  apply inScope inventory13
  scan_claims 0 to 582

theorem scope14 : InScope batch14Witnesses := by
  apply inScope inventory14
  scan_claims 0 to 966

end FivePointMonotone.Solutions.Orders.Batches
