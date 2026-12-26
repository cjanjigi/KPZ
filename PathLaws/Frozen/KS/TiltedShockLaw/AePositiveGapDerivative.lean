-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.PositiveGapDerivative
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
import PathLaws.Provider.KS.TiltedShockLaw.AePositiveGapDerivative

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The derivative locus for the density in S, `eq:RNderiv`, lines 535–539, has full ν_θ measure. -/
theorem ae_positiveGapDerivative (θ : Ioi (0 : ℝ)) :
    ∀ᵐ p ∂nuTheta θ, p ∈ positiveGapDerivative :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.ae_positiveGapDerivative_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
