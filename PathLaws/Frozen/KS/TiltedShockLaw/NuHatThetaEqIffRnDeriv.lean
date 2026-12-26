-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta
import PathLaws.Provider.KS.TiltedShockLaw.NuHatThetaEqIffRnDeriv

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The density in S, `eq:RNderiv`, lines 535–539, characterizes the tilt among finite laws. -/
theorem nuHatTheta_eq_iff_rnDeriv (θ : Ioi (0 : ℝ))
    (μ : Measure (HeightState × HeightState)) [IsFiniteMeasure μ] :
    μ = nuHatTheta θ ↔ μ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        μ.rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuHatTheta_eq_iff_rnDeriv_provider θ μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
