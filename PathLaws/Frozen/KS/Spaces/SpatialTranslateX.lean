-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialTranslatePair
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Frozen.KS.Spaces.Y
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Provider.KS.Spaces.SpatialTranslateX

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- S, eq. (Xthetadef) and eq. (taudef): translation preserves strict increase. -/
theorem spatialTranslate_X (θ : Set.Ioi (0 : ℝ)) (x : ℝ)
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ X θ) :
    spatialTranslatePair x p ∈ X θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialTranslate_X_provider θ x p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
