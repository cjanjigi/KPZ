-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.IsShockCrossing
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
import PathLaws.Provider.KS.TiltedShockLaw.ShockCenterAtGapSpec

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Center the offset pair at its unique crossing (S, `eq:bfdef`, `eq:piShdef`
and `lem:nuhatexpectation`, lines 1142–1154 and 1188–1192). -/
theorem shockCenterAtGap_spec (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) :
    let q := (p.1.1, addHeightConstant p.1.2 (-ζ))
    ∃ hq : q ∈ X θ, shockZero θ q hq = gapInverse p ζ ∧
      isShockCrossing q.1 q.2 (gapInverse p ζ) ∧
      (shockCenterAtGap θ p ζ).1 = shockCenter θ q hq :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.shockCenterAtGap_spec_provider θ p ζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
