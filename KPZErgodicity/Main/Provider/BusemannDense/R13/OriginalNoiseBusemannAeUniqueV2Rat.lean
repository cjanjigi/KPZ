module
public import KPZErgodicity.Main.Provider.GreenReconstruction.OriginalNoiseBusemannAeUnique

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Rational specialization of `original_noise_busemann_ae_unique_provider` (`cor:what->w`). -/
theorem original_noise_busemann_ae_unique_v2_rat_provider
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B₁ B₂ : HermiteSobolev.HDual → SignedCocycle)
    (hB₁ : is_original_noise_busemann P W Z B₁)
    (hB₂ : is_original_noise_busemann P W Z B₂) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B₁ ω = B₂ ω :=
by exact original_noise_busemann_ae_unique_provider P W Z B₁ B₂ hB₁ hB₂

end KPZErgodicity

end
