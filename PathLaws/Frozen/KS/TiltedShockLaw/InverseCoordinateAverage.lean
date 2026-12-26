-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Provider.KS.TiltedShockLaw.InverseCoordinateAverage

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The inverse-coordinate average and its almost-sure limit
(S, `eq:dividebyL`, lines 1186–1223, with the bounded-Borel test of KS-E16).
Change variables by the increasing gap, retain the inverse-coordinate
prefactor, and apply spatial Birkhoff to the derivative-weighted test. -/
theorem inverse_coordinate_average (θ : Ioi (0 : ℝ)) (F : X0 θ → ℝ)
    (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    let weighted := fun p : X0 θ => F p * gapDerivative p.1.1 p.1.2 0
    Integrable weighted (nuThetaOnX0 θ) ∧
    ∀ᵐ p ∂nuThetaOnX0 θ,
      let b : ℝ → ℝ := gapInverse p
      let g := fun ζ => F (shockCenterAtGap θ p ζ)
      let k := fun z => F (spatialCenterOnX0 θ z p) * gapDerivative p.1.1 p.1.2 z
      (∀ L : ℝ, 0 < L →
        0 < b L ∧ IntegrableOn g (Icc 0 L) ∧ IntegrableOn k (Icc 0 (b L)) ∧
        (⨍ ζ in 0..L, g ζ) = (b L / L) * (⨍ z in 0..b L, k z)) ∧
      Tendsto (fun L : ℝ => b L / L) atTop (𝓝 (1 / (2 * θ.1))) ∧
      Tendsto (fun L : ℝ => ⨍ ζ in 0..L, g ζ) atTop
        (𝓝 ((1 / (2 * θ.1)) * ∫ p, weighted p ∂nuThetaOnX0 θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.inverse_coordinate_average_provider θ F hF hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
