-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.BusemannDense.R13.OriginalNoiseBusemannAeUniqueV2Rat

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Rational specialization of the uniqueness consequence of `cor:what->w`. -/
theorem original_noise_busemann_ae_unique_v2_rat
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B₁ B₂ : HermiteSobolev.HDual → SignedCocycle)
    (hB₁ : is_original_noise_busemann P W Z B₁)
    (hB₂ : is_original_noise_busemann P W Z B₂) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B₁ ω = B₂ ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.original_noise_busemann_ae_unique_v2_rat_provider P W Z B₁ B₂ hB₁ hB₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
