-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.TiltDensity
import PathLaws.Provider.KS.TiltedShockLaw.MeasurableTiltDensity

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The normalized density in S, `eq:RNderiv`, lines 535–539, is Borel. -/
theorem measurable_tiltDensity (θ : Ioi (0 : ℝ)) : Measurable (tiltDensity θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.measurable_tiltDensity_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
