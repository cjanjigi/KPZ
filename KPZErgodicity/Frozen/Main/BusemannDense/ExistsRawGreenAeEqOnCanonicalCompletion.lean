-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.BusemannDense.R10.ExistsRawGreenAeEqOnCanonicalCompletion

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The Green field on the canonical completion equals a raw canonical version almost surely
there, using `sec:WNsetting` and `GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise`. -/
theorem exists_raw_green_ae_eq_on_canonical_completion
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : @GreensCDRP.IsWhiteNoise _ (HermiteSobolev.completedSigma P.1)
      (HermiteSobolev.completedMeasure P.1) W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : @GreensCDRP.IsNormalizedGreenField _ (HermiteSobolev.completedSigma P.1)
      (HermiteSobolev.completedMeasure P.1) W Z) :
    ∃ (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual),
      GreensCDRP.IsWhiteNoise P.1 W₀ ∧
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W₀ (ι.1 f) ω = HermiteSobolev.evaluation f ω) ∧
      GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀ ∧
      Z =ᵐ[HermiteSobolev.completedMeasure P.1] Z₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_raw_green_ae_eq_on_canonical_completion_provider ι P W hW hrecall Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
