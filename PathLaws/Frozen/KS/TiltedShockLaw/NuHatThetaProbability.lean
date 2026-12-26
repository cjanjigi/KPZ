-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta
import PathLaws.Provider.KS.TiltedShockLaw.NuHatThetaProbability

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The tilted law is a probability and has the density in S, `eq:RNderiv`, lines 535–539. -/
theorem nuHatTheta_probability (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuHatTheta θ) ∧ nuHatTheta θ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        (nuHatTheta θ).rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuHatTheta_probability_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
