module

public import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.Chaos.Provider.RnFieldAeEq

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The raw canonical Green field agrees on the completion, by `sec:WNsetting` and
`GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise`. -/
theorem exists_raw_green_ae_eq_on_canonical_completion_provider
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
      Z =ᵐ[HermiteSobolev.completedMeasure P.1] Z₀ := by
  -- Construct raw canonical noise and its Green field.
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hW₀, hrecall₀⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  -- Complete the laws and identify the noise on the dense range.
  have hW₀c := GreensCDRP.isWhiteNoise_completion hW₀
  have hZ₀c := GreensCDRP.isNormalizedGreenField_completion hZ₀
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hnoise : ∀ f, W₀ f =ᵐ[HermiteSobolev.completedMeasure P.1] W f :=
    whiteNoise_ae_eq_of_recall ι hW₀c hW
      (fun f ω => (hrecall₀ f ω).trans (hrecall f ω).symm)
  -- Transport the chaos law and apply whole-field uniqueness.
  have hZ₀W := normalizedGreenField_congr_noise hZ₀c hnoise
  have hgreen := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise
    _ (HermiteSobolev.completedMeasure P.1) W hW Z₀ Z hZ₀W hZ
  refine ⟨W₀, Z₀, hW₀, hrecall₀, hZ₀, ?_⟩
  filter_upwards [hgreen] with ω hω
  exact hω.symm

end KPZErgodicity

end
