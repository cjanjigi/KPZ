module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The tilted law is a probability and has the density in S, `eq:RNderiv`, lines 535–539. -/
theorem nuHatTheta_probability_provider (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuHatTheta θ) ∧ nuHatTheta θ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        (nuHatTheta θ).rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ :=
  (nuHatTheta_existsUnique θ).exists.choose_spec

end PathLaws.KS.TiltedShockLawLocal

end
