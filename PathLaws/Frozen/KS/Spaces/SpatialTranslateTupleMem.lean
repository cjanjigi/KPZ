-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslateTuple
import PathLaws.Provider.KS.Spaces.SpatialTranslateTupleMem

@[expose] public section

namespace PathLaws.KS

/-- S, eq. (taudef): coordinatewise translation preserves the height carrier. -/
theorem spatialTranslateTuple_mem {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) :
    ∀ i, spatialTranslateTuple x (fun j => (f j).1) i ∈ GreensCDRP.ckpz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.spatialTranslateTuple_mem_provider x f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
