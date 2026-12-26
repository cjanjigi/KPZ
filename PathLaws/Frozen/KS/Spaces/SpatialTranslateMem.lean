-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslate
public import GreensCDRP.Frozen.Assumptions.ICM
import PathLaws.Provider.KS.Spaces.SpatialTranslateMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- S, eq. (taudef) and eq. (CKPZdef): a wider Gaussian controls translation. -/
theorem spatialTranslate_mem (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialTranslate x f.1 ∈ GreensCDRP.ckpz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialTranslate_mem_provider x f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
