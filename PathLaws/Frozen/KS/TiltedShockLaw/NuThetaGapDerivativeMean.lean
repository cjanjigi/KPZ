-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
import PathLaws.Provider.KS.TiltedShockLaw.NuThetaGapDerivativeMean

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The gap derivative is integrable with mean 2θ
(S, `eq:RNderiv`, lines 535–539, and `eq:Rdef`, lines 1365–1370).
Transport the first moment of the shape-2θ, rate-one Gamma law. -/
theorem nuTheta_gap_derivative_mean (θ : Ioi (0 : ℝ)) (x : ℝ) :
    let D := fun p : HeightState × HeightState => gapDerivative p.1.1 p.2.1 x
    Integrable D (nuTheta θ) ∧ (∫ p, D p ∂nuTheta θ) = 2 * θ.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuTheta_gap_derivative_mean_provider θ x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
