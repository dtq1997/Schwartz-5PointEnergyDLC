import FivePointMonotone.Solutions.Orders.B02.SignBits
import FivePointMonotone.Solutions.Orders.B02.Endpoints
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Orders.Batches.Packed
open OrderCertificate
set_option Elab.async false

def SignSpec : Prop := ∀ k n x : ℕ,
  clean (base (k+1)) n x = true ↔ x &&& signMask k n = 0
def PassSpec : Prop := ∀ {b n : ℕ} {v : ℤ}, bitClean b n v = true → clean (base b) n v = true
def TestSpec : Prop := ∀ {b : ℕ} {x : Witness} {js : List ℕ}, bitTest b x js = true → test b x js = true

#audit_task clean_iff_signMask : SignSpec
#audit_task bitClean_ok : PassSpec
#audit_task bitTest_ok : TestSpec
#print axioms bitTest_ok

-- A single high bit for each of the three base-16 digits.
example : signMask 3 3 = 0x888 := by decide +kernel
example : bitClean 4 3 0x777 = true := by decide +kernel
example : bitClean 4 3 0x780 = false := by decide +kernel
example : bitClean 4 3 0x800 = false := by decide +kernel
-- Borrowing can give a positive packed value with a negative low coefficient.
example : bitClean 4 3 (16 - 1) = false := by decide +kernel
-- The fast check is deliberately stricter for negative packed values.
example : bitClean 4 3 (-4096) = false := by decide +kernel
example : bitClean 4 0 0 = true := by decide +kernel
end FivePointMonotone.Solutions.Orders.Batches.Packed

namespace FivePointMonotone.Solutions.Orders.Batches.Endpoints
open OrderCertificate
set_option Elab.async false

def TopSpec : Prop := ∀ q : RankOrder, full ∈ chain q
def ActiveSpec : Prop := ∀ {m : Model} {i : ℕ}, endpoint m i = true → ∀ q : RankOrder,
  axisActive q ⟨(Triple.nested m.allowed)[i/10]!.1,some (Triple.nested m.allowed)[i/10]!.2⟩ = true
def AnySpec : Prop := ∀ {w : Witness} {js : List ℕ}, w.model.three = true →
  0 ∈ w.model.allowed → Planes.Good w js → js.any (endpoint w.model) = true →
  ∀ cs : Array Claim, PositiveResidual { w with «claims» := cs }
#audit_task top : TopSpec
#audit_task active_at : ActiveSpec
#audit_task any_claims : AnySpec
def CutSpec : Prop := ∀ {m : Model} {q : RankOrder}, supportedClaim m q = true →
  ∀ {i j : ℕ}, i < 10 → j < 10 → q[i]! < q[j]! → HasCut m q
def ProperSpec : Prop := ∀ {w : Witness} {js : List ℕ}, w.model.three = true →
  0 ∈ w.model.allowed → Planes.Good w js → coversAll w.model js = true →
  ∀ cs : Array Claim, (∀ p ∈ cs.toList, HasCut w.model (oriented p)) →
    PositiveResidual { w with «claims» := cs }
#audit_task hasCut_of_lt : CutSpec
#audit_task onCuts : ProperSpec
#print axioms any_claims
#print axioms onCuts
end FivePointMonotone.Solutions.Orders.Batches.Endpoints
