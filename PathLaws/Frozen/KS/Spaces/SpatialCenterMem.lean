-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.SpatialCenter
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateMem
import PathLaws.Provider.KS.Spaces.SpatialCenterMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- S, eq. (pidef) and eq. (CKPZ0def): translate and subtract the value at x. -/
theorem spatialCenter_mem (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialCenter x f.1 ∈ GreensCDRP.ckpz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialCenter_mem_provider x f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
