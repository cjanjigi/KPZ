-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsDenseGreenRatioLimitV2
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Ratio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- At a rational slope the ray limit in `eq:buslimhat` is the frozen ratio predicate. -/
theorem is_dense_green_ratio_limit_v2_rat
    (z : GreensCDRP.NormalizedGreenFunction) (lam : ℚ) (b : ContinuousCocycle) :
    is_dense_green_ratio_limit_v2 z lam b ↔ is_dense_green_ratio_limit z lam b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.is_dense_green_ratio_limit_v2_rat_provider z lam b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
