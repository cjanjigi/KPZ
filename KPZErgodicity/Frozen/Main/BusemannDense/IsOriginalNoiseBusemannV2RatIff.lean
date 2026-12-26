-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R2.IsOriginalNoiseBusemannV2RatIff

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The reconstruction in `cor:what->w` specializes to the frozen predicate over the rationals. -/
theorem is_original_noise_busemann_v2_rat_iff
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) :
    is_original_noise_busemann_v2 rationalBusemannSlopes P W Z B ↔
      is_original_noise_busemann P W Z B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.is_original_noise_busemann_v2_rat_iff_provider P W Z B
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
