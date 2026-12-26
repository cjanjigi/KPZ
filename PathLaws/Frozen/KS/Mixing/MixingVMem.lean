-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

import PathLaws.Provider.KS.Mixing.MixingVMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `eq:Vdef`, lines 845–849: the log-sum of a pair with opposite slopes is V-shaped.
Proof outline: compare the log-sum to the maximum using the factor-two bounds. -/
theorem mixingV_mem (θ : Set.Ioi (0 : ℝ)) (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ Y θ) : mixingV p.1 p.2 ∈ V θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.mixingV_mem_provider θ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
