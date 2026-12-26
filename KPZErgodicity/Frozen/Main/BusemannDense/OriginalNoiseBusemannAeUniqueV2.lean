-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R3.OriginalNoiseBusemannAeUniqueV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The ray limits and signed extension in `cor:what->w` determine the whole process almost surely. -/
theorem original_noise_busemann_ae_unique_v2
    (D : Set ℝ)
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B₁ B₂ : HermiteSobolev.HDual → SignedCocycle)
    (hB₁ : is_original_noise_busemann_v2 D P W Z B₁)
    (hB₂ : is_original_noise_busemann_v2 D P W Z B₂) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B₁ ω = B₂ ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.original_noise_busemann_ae_unique_v2_provider D P W Z B₁ B₂ hB₁ hB₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
