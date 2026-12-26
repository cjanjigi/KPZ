-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R12.ExistsOriginalNoiseBusemannV2WithoutRationalLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The reconstruction predicates for `cor:what->w` can differ on inputs outside the source model. -/
theorem exists_original_noise_busemann_v2_without_rational_limits :
    ∃ (D : Set ℝ)
      (P : Measure HermiteSobolev.HDual) (_ : IsProbabilityMeasure P)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann_v2 D P W Z B ∧ ¬ is_original_noise_busemann P W Z B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_original_noise_busemann_v2_without_rational_limits_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
