-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
import PathLaws.Provider.KS.TiltedShockLaw.MeasurableGapDerivative

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The gap derivative has a Borel readout at each point (S, `eq:deriv-intro`, lines 570–575). -/
theorem measurable_gapDerivative (x : ℝ) :
    Measurable (fun p : HeightState × HeightState => gapDerivative p.1.1 p.2.1 x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.measurable_gapDerivative_provider x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
