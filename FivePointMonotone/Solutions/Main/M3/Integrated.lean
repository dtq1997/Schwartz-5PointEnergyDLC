import FivePointMonotone.Solutions.Main.M3
import FivePointMonotone.Solutions.Orders.B03
import FivePointMonotone.Solutions.Orders.B04
import FivePointMonotone.Solutions.Orders.B08

namespace FivePointMonotone.Solutions.Main
open FivePointMonotone.Main FivePointMonotone.Foundation FivePointMonotone.Geometry
open FivePointMonotone.OrderCertificate FivePointMonotone.Solutions.Geometry
noncomputable section

namespace Reduction

/-- Keep the joint entry point while using the now-closed two-factor theorem. -/
theorem two : TwoFactorLift := Orders.b04

end Reduction

theorem m3_of_claims (expand : PrefixExpansion) (cov : Reduction.Covered) :
    HighMinimumReduction :=
  Reduction.fromClaims Orders.b03 Reduction.two Orders.b08 expand cov

theorem m3_remaining (expand : PrefixExpansion) (cov : Reduction.Remaining) :
    HighMinimumReduction :=
  Reduction.fromRemaining Orders.b03 Reduction.two Orders.b08 expand cov

theorem m3_from_coverage (expand : PrefixExpansion) {payloads : List String}
    (cov : CoverageBy payloads) : HighMinimumReduction :=
  m3_of Orders.b03 Reduction.two Orders.b08 expand cov

/-- Once the Gram comparison is made, only the surviving representatives
need certificates. B07 supplies the expansion for either orientation. -/
theorem m3_of_remaining (cov : Reduction.Remaining) : HighMinimumReduction :=
  m3_remaining Orders.b07 cov

/-- A complete set of accepted witnesses also suffices, without reference
to the serialization or the partition of the input into batches. -/
theorem m3_of_checked (cov : Reduction.Covered) : HighMinimumReduction :=
  m3_of_claims Orders.b07 cov

end
end FivePointMonotone.Solutions.Main
