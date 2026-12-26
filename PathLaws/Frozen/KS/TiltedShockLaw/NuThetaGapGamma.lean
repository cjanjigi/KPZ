-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.R
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.TiltedShockLaw.NuThetaGapGamma

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The gap derivative has shape 2θ and rate one, and at zero it equals
2θR in the Brownian queue realization (S, `eq:deriv-intro`, lines 573–575,
and `eq:Rdef`, lines 1356–1370, KS-E20). Use the variance-two Brownian
difference, reanchor at x, then apply KH's reciprocal exponential functional law. -/
theorem nuTheta_gap_gamma (θ : Ioi (0 : ℝ)) :
    (∀ x : ℝ, HasLaw (fun p : HeightState × HeightState =>
      gapDerivative p.1.1 p.2.1 x) (gammaMeasure (2 * θ.1) 1) (nuTheta θ)) ∧
    ∀ᵐ f ∂queueBrownianInput θ,
      let p := queueD θ f
      gapDerivative p.1.1 p.1.2 0 = (2 * θ.1) * R θ f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuTheta_gap_gamma_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
