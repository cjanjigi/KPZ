module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.Chaos.Provider.RnFieldAeEq
import GreensCDRP.Noise.Isonormal
import GreensCDRP.Setting.Provider.RnFieldRegular
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import KPZErgodicity.Main.GreenReconstruction.GreenFactorization
import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Dense-range identification via `HermiteSobolev.Inclusion.continuous_injective_denseRange` and `GreensCDRP.exists_isonormal_linearIsometry`. -/
theorem whiteNoise_ae_eq_of_recall
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ι : HermiteSobolev.Inclusion) {W V : GreensCDRP.SpaceTimeNoise Ω}
    (hW : GreensCDRP.IsWhiteNoise μ W) (hV : GreensCDRP.IsWhiteNoise μ V)
    (hrecall : ∀ h ω, W (ι.1 h) ω = V (ι.1 h) ω) :
    ∀ f, W f =ᵐ[μ] V f := by
  obtain ⟨L, _, _, hL⟩ := GreensCDRP.exists_isonormal_linearIsometry μ W hW
  obtain ⟨K, _, _, hK⟩ := GreensCDRP.exists_isonormal_linearIsometry μ V hV
  -- The recalls identify the L² classes on the dense range of the inclusion.
  have hLK : (fun f => L f) = (fun f => K f) :=
    (HermiteSobolev.Inclusion.continuous_injective_denseRange ι).2.2.equalizer
      L.continuous K.continuous (by
        funext h
        apply Lp.ext
        have htest : W (ι.1 h) =ᵐ[μ] V (ι.1 h) := Eventually.of_forall (hrecall h)
        exact (hL (ι.1 h)).trans (htest.trans (hK (ι.1 h)).symm))
  -- Equality of classes gives a fixed-test almost-sure identity.
  intro f
  have hf : L f = K f := congrFun hLK f
  exact (hL f).symm.trans (hf ▸ hK f)

/-- Transport the chaos witnesses in `GreensCDRP.IsNormalizedGreenField` across almost-sure equality of noise coordinates. -/
theorem normalizedGreenField_congr_noise
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W V : GreensCDRP.SpaceTimeNoise Ω} {Z : GreensCDRP.NormalizedGreenField Ω}
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (hWV : ∀ f, W f =ᵐ[μ] V f) :
    GreensCDRP.IsNormalizedGreenField μ V Z := by
  obtain ⟨hm, I, hI, hseries⟩ := hZ
  refine ⟨hm, I, ?_, hseries⟩
  intro k A hA hAf hAp hd
  refine (hI k A hA hAf hAp hd).trans ?_
  have hcoords : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω =
        V (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω :=
    eventually_all.mpr (fun i => hWV (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)))
  filter_upwards [hcoords] with ω hω
  exact Finset.prod_congr rfl (fun i _ => hω i)

/-- The canonical process of `main:Bus` gives representatives on the raw
space for use in `thm:1f1s`. The Green ratio limits and their signed extension
in `cor:what->w` identify the Busemann fields on the completed space. -/
theorem exists_canonical_busemann_inputs
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual),
      M.probability = HermiteSobolev.completedMeasure P.1 →
      (∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω) →
    ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
    ∃ (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B₀ : HermiteSobolev.HDual → SignedCocycle),
      @GreensCDRP.IsWhiteNoise _ HermiteSobolev.instMeasurableSpaceHDual P.1 W₀ ∧
      (∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W₀ (ι.1 h) ω = HermiteSobolev.evaluation h ω) ∧
      @GreensCDRP.IsNormalizedGreenField _ HermiteSobolev.instMeasurableSpaceHDual P.1 W₀ Z₀ ∧
      is_original_noise_busemann P.1 W₀ Z₀ B₀ ∧
      (∀ h, W₀ h =ᵐ[M.probability] M.noise h) ∧
      (∀ᵐ ω ∂M.probability, Z₀ ω = M.green ω ∧ B₀ ω = B ω) := by
  -- Construct the reference triple on the raw canonical space using main:Bus.
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hW₀, hrecall₀⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀, _⟩ := exists_busemann_process_provider ι P W₀ hW₀ hrecall₀ Z₀ hZ₀
  -- Complete the reference white-noise and Green laws for comparison with the model.
  have hW₀c := GreensCDRP.isWhiteNoise_completion hW₀
  have hZ₀c := GreensCDRP.isNormalizedGreenField_completion hZ₀
  intro M hP hrecall B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hW₀M : GreensCDRP.IsWhiteNoise M.probability W₀ := hP.symm ▸ hW₀c
  have hZ₀M : GreensCDRP.IsNormalizedGreenField M.probability W₀ Z₀ := hP.symm ▸ hZ₀c
  -- Both completed noises recall the same evaluations on the dense test range.
  have hnoise : ∀ h, W₀ h =ᵐ[M.probability] M.noise h :=
    whiteNoise_ae_eq_of_recall ι hW₀M M.whiteNoise
      (fun h ω => (hrecall₀ h ω).trans (hrecall h ω).symm)
  -- Use the common noise for the chaos laws and identify the entire Green fields.
  have hZ₀V := normalizedGreenField_congr_noise hZ₀M hnoise
  have hgreen := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise
    _ M.probability M.noise M.whiteNoise Z₀ M.green hZ₀V M.rnField
  refine ⟨W₀, Z₀, B₀, hW₀, hrecall₀, hZ₀, hB₀, hnoise, ?_⟩
  -- Identify both signed fields by the dense ratio and one-sided limits of cor:what->w.
  rw [hP] at hgreen ⊢
  filter_upwards [hgreen, hB₀.2.2.2, hB.2.2.2] with ω hz h₀ h
  have href := greenFactor_eq_of_limits (Z₀ ω) (B₀ ω) h₀.1 h₀.2
  have hmodel := greenFactor_eq_of_limits (M.green ω) (B ω) h.1 h.2
  rw [hz] at href
  exact ⟨hz, href.symm.trans hmodel⟩

end KPZErgodicity

end
