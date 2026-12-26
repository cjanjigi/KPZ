-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
import PathLaws.Provider.KS.TiltedShockLaw.MeasurableShockCenterAtGap

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Offset shock centering is jointly Borel (S, `eq:piShdef`, lines 1147–1154 and 1188–1192). -/
theorem measurable_shockCenterAtGap (θ : Ioi (0 : ℝ)) :
    Measurable (fun p : X0 θ × ℝ => shockCenterAtGap θ p.1 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.measurable_shockCenterAtGap_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
