-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple
import PathLaws.Provider.KS.Spaces.SpatialCenterTuplePinned

@[expose] public section

namespace PathLaws.KS

/-- S, eq. (pidef): coordinatewise centering produces pinned heights. -/
theorem spatialCenterTuple_pinned {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) :
    ∀ i : Fin k, (spatialCenterHeightTuple x f i).1 ∈ pinned :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialCenterTuple_pinned_provider x f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
