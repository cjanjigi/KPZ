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
import PathLaws.Provider.KS.Spaces.SpatialCenterTupleContinuous

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- S, eq. (pidef): apply scalar pinned joint continuity to every coordinate. -/
theorem spatialCenterTuple_continuous {k : ℕ} :
    Continuous (Function.uncurry (spatialCenterHeightTuple (k := k))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialCenterTuple_continuous_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
