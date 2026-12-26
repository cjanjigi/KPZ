-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

import PathLaws.Provider.KS.Mixing.WeightedVContinuous

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `eq:tildeVdef`, lines 2112–2114: weighted log-sums are continuous.
Proof outline: pass to positive density coordinates and use continuity of weighted sums
and the logarithm coordinate map. -/
theorem weightedV_continuous : Continuous (fun p : Set.Icc (0 : ℝ) 1 ×
    (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) => weightedV p.1 p.2.1 p.2.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.weightedV_continuous_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
