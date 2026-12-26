module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastBusemann
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastNoise
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBrownianMarginal
public import KPZErgodicity.Frozen.Main.RealizationTransfer.BusemannPathProperties
public import KPZErgodicity.Proofs.RealizationTransfer.StrictPastIndependence
public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Slopes
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import GreensCDRP.Noise.SigmaBasic

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- The ambient signed process of `main:Bus` follows from the original-noise
representative `exists_original_noise_busemann_provider` (KM-PROVE-RT-B-EXISTS-WIRE),
the dense-set change `reconstructs_on_provider` (KM-PROVE-RT-REBASE-WIRE),
the joint pullback `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE), and
strict past measurability `past_busemann_le_strict_past` (KM-PROVE-RT-PAST). -/
theorem exists_busemann_process_provider_of_deps
    (h_exists_original_noise_busemann_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (D : Set ℝ) (hc : D.Countable) (hd : Dense D)
          (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z),
      ∃ B : Ω → SignedCocycle,
            is_original_noise_busemann_v3 D P W Z B)
    (h_reconstructs_on_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
          (D : Set ℝ) (hc : D.Countable) (hd : Dense D),
      Reconstructs D P Z B)
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)))
    (h_past_busemann_le_strict_past :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : Reconstructs rationalBusemannSlopes μ Z B) (T : ℝ),
      pastBusemann B T ≤
            ⨆ a : Set.Iio T, GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1))
    {Ω : Type u} [MeasurableSpace Ω] (D : Set ℝ) (hcount : D.Countable) (hdense : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧
      (∀ T : ℝ, pastBusemann B T ≤ pastNoise P W T ∧
        Indep (pastBusemann B T) (futureNoise P W T) P) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂P,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign), HasBrownianMarginal P B t lam sig) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) := by
  -- Choose the ambient representative given by cor:what->w.
  obtain ⟨B, hB⟩ := h_exists_original_noise_busemann_provider D hcount hdense P W hW Z hZ
  have hrec : ∃ D', Reconstructs D' P Z B := ⟨D, hB.2⟩
  have hrat := h_reconstructs_on_provider P W hW Z hZ B hrec rationalBusemannSlopes
    countable_rationalBusemannSlopes_provider dense_rationalBusemannSlopes_provider
  -- For Bproc.indep, place the same field in the supremum of the earlier bands.
  have hcuts (T : ℝ) : pastBusemann B T ≤ pastNoise P W T ∧
      Indep (pastBusemann B T) (futureNoise P W T) P := by
    have hstrict := h_past_busemann_le_strict_past P W hW Z hZ B hrat T
    have hband : (⨆ a : Set.Iio T, GreensCDRP.noiseSigma P W ⊥ a.1 (EReal.bot_lt_coe a.1)) ≤
        pastNoise P W T := by
      refine le_iInf₂ fun b hb => iSup_le fun a => ?_
      exact GreensCDRP.noiseSigma_mono P W _ _ le_rfl
        (EReal.coe_le_coe_iff.mpr (a.2.trans hb).le)
    exact ⟨hstrict.trans hband,
      indep_of_indep_of_le_left (strict_past_indep_future P W hW T) hstrict⟩
  -- Obtain the canonical process of main:Bus on the Hermite–Sobolev realization.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P₀ : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P₀.1 := hμ.1
  obtain ⟨W₀, hW₀raw, hrecall⟩ := exists_white_noise_extension_provider ι P₀
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P₀.1 W₀).mp hW₀raw
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P₀.1 W₀ hW₀
  obtain ⟨B₀, hB₀, _, hfixed₀, hBrownian₀, E₀, hE₀, hE₀one, hpath₀⟩ :=
    KPZErgodicity.exists_busemann_process_provider ι P₀ W₀ hW₀ hrecall Z₀ hZ₀
  -- Identify the two fields together over a single measure-preserving projection.
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae P W hW Z hZ B hrec ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  let : MeasurableSpace HDual := completedSigma P₀.1
  -- Pull back Bproc.-=+ separately for each deterministic slope.
  have hfixed (lam : ℝ) : ∀ᵐ ω ∂P, lam ∈ equalSignDomain (B ω) := by
    filter_upwards [hpair, hπ.quasiMeasurePreserving.ae (hfixed₀ lam)] with ω hb hsign
    exact hb.2.symm ▸ hsign
  -- Pull back the whole spatial increment law of Bproc.BM.
  have hBrownian (t lam : ℝ) (sig : BusemannSign) : HasBrownianMarginal P B t lam sig := by
    intro BM hBM
    have hlaw := hBrownian₀ t lam sig BM hBM
    have hcanonical : HasLaw (fun ω => signedSpatialIncrements (B₀ ω) lam sig t)
        (BM.map (fun f => brownianSpatialIncrements f lam)) (completedMeasure P₀.1) :=
      ⟨hlaw.aemeasurable_fst, hlaw.map_eq⟩
    have hpull := hcanonical.fun_comp hπ.hasLaw
    have hincrements : (fun ω => signedSpatialIncrements (B ω) lam sig t) =ᵐ[P]
        (fun ω => signedSpatialIncrements (B₀ (π ω)) lam sig t) :=
      hpair.mono fun ω hb => congrArg (fun b => signedSpatialIncrements b lam sig t) hb.2
    exact (hpull.congr hincrements).identDistrib (hasLaw_map hlaw.aemeasurable_snd)
  -- The preimage of the canonical event has full measure and all five path
  -- properties transfer together where the Green and signed fields agree.
  have hpreimage : MeasurableSet (π ⁻¹' E₀) := hπ.measurable hE₀
  have hpreimage_one : P (π ⁻¹' E₀) = 1 :=
    (hπ.measure_preimage hE₀.nullMeasurableSet).trans hE₀one
  have hpath : ∀ᵐ ω ∂P, BusemannPathProperties (Z ω) (B ω) := by
    filter_upwards [hpair, (mem_ae_iff_prob_eq_one hpreimage).mpr hpreimage_one]
      with ω hω hmem
    rw [hω.1, hω.2]
    exact hpath₀ (π ω) hmem
  obtain ⟨E, hEae, hE, hEpath⟩ := hpath.exists_measurable_mem
  exact ⟨B, hB, hcuts, hfixed, hBrownian, E, hE, (mem_ae_iff_prob_eq_one hE).mp hEae, hEpath⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
