-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R9.IsOriginalNoiseBusemannOfV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- On the canonical Green field, `cor:Busp2p` and the one-sided limits in `Buscont`
give compatibility of the reconstructions in `cor:what->w`. -/
theorem is_original_noise_busemann_of_v2
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann_v2 D P.1 W Z B) :
    is_original_noise_busemann P.1 W Z B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.is_original_noise_busemann_of_v2_provider D ι P W hW hrecall Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
