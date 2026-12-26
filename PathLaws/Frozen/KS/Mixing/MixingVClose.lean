-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

import PathLaws.Provider.KS.Mixing.MixingVClose

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `lem:Vclosetooneofthem`, lines 1931–1959: on each half-line, the
centered log-sum is within `log 2` of the dominant height. Proof outline: use
monotonicity of the height difference and bound each exponential sum by twice
its dominant term. -/
theorem mixingV_close (θ : Set.Ioi (0 : ℝ)) (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ X θ) :
    let fV := mixingV p.1 p.2
    (p.1.1 0 ≤ p.2.1 0 → ∀ x ≥ 0,
      |(spatialCenterHeight 0 fV).1 x - (spatialCenterHeight 0 p.2).1 x| ≤ Real.log 2) ∧
    (p.2.1 0 ≤ p.1.1 0 → ∀ x ≤ 0,
      |(spatialCenterHeight 0 fV).1 x - (spatialCenterHeight 0 p.1).1 x| ≤ Real.log 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.mixingV_close_provider θ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
