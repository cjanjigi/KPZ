-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight
public import PathLaws.Frozen.KS.Spaces.Pinned
import PathLaws.Provider.KS.Spaces.SpatialCenterPinned

@[expose] public section

namespace PathLaws.KS

/-- S, eq. (pidef) and eq. (CKPZ0def): evaluate the centered path at zero. -/
theorem spatialCenter_pinned (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialCenterHeight x f ∈ pinned :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialCenter_pinned_provider x f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
