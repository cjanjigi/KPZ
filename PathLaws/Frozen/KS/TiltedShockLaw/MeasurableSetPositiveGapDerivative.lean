-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.PositiveGapDerivative
import PathLaws.Provider.KS.TiltedShockLaw.MeasurableSetPositiveGapDerivative

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The derivative locus for the density in S, `eq:RNderiv`, lines 535–539, is Borel. -/
theorem measurableSet_positiveGapDerivative : MeasurableSet positiveGapDerivative :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.measurableSet_positiveGapDerivative_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
