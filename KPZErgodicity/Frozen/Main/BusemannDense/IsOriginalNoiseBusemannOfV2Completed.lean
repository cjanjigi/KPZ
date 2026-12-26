-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R11.IsOriginalNoiseBusemannOfV2Completed

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Compatibility for `cor:what->w` under the completed laws used by
`cor:1f1s` and `thm:1f1s`. -/
theorem is_original_noise_busemann_of_v2_completed
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual),
      GreensCDRP.IsWhiteNoise (HermiteSobolev.completedMeasure P.1) W →
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω) →
    ∀ (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual),
      GreensCDRP.IsNormalizedGreenField (HermiteSobolev.completedMeasure P.1) W Z →
    ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann_v2 D P.1 W Z B →
      is_original_noise_busemann P.1 W Z B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.is_original_noise_busemann_of_v2_completed_provider D ι P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
