module

public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import HermiteSobolev.Space.Inclusion
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityPathLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HeightClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HeightPathLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.HeightTuple.ErgodicHeightTupleClassification
public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Proofs.RealizationTransfer.HeightClassificationCoreAux

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- Transfer the deterministic slopes and the conditional Busemann height law of
`thm:KPZinv-n.ii` to an admissible realization. This uses `canonical_pair_ae`
(KM-PROVE-RT-PAIR-WIRE), `busemann_version_measurable_provider`
(KM-PROVE-RT-B-MEAS-WIRE), and `height_tuple_path_law_eq_provider`
(KM-PROVE-RT-HEIGHT-EVOL), and the accepted `density_path_law_eq_of_comp`
(KM-PROVE-RT-DENSITY). -/
theorem ergodic_height_tuple_classification_provider_of_deps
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
    (h_busemann_version_measurable_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B),
      Measurable B ∧
            @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
              signedCocycleSigma B)
    (h_height_tuple_path_law_eq_provider :
      ∀ {Ω : Type u} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : SHEModel Ω) (M' : SHEModel Ω') {n : ℕ}
          (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν],
      heightTuplePathLaw M ν = heightTuplePathLaw M' ν) {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H lam := heightPathLaw (densityPathLaw A.probability B lam hm (hdom lam))
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    let M := A.sheModel Z hZ
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      is_ergodic_height_tuple_initial M ν →
      ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
        (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (am i) (ap i)) ∧
        ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
          (∀ i, am i = ap i) ∧ ν = heightClassLaw (H am) 0) := by
  -- Construct the canonical realization with a single noise, Green field and Busemann field.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W₀, hwhite₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).1 hwhite₀
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  -- Pair the given and canonical realizations on the completed dual.
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider A.probability A.noise).1
    A.hypotheses.2.2.2.2.1
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae A.probability A.noise hW Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  have hBπ : B =ᵐ[A.probability] B₀ ∘ π := hpair.mono fun _ h => h.2
  have hm := (h_busemann_version_measurable_provider A Z hZ B hB).1
  have hdomain₀ := original_busemann_tuple_domain_event ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ (n := n)
  let : MeasurableSpace HDual := completedSigma P.1
  -- Pull back the full tuple locus and use ambient completeness to measure it.
  have hfull (lam : Fin n → ℝ) : ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam := by
    have hpull := hπ.quasiMeasurePreserving.ae (hdomain₀ lam).2
    filter_upwards [hBπ, hpull] with ω hω hmem
    rw [hω]
    exact hmem
  have hdom (lam : Fin n → ℝ) : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam} :=
    (measurableSet_of_null (ae_iff.mp (hfull lam))).of_compl
  refine ⟨hm, hdom, hfull, ?_⟩
  -- Apply the canonical height classification to the same ergodic initial law.
  obtain ⟨M₀, _, _, _, hclass⟩ :=
    KPZErgodicity.ergodic_height_tuple_classification_provider ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ n
  dsimp only
  intro ν hν herg
  let : IsProbabilityMeasure ν := hν
  have hpath := h_height_tuple_path_law_eq_provider (A.sheModel Z hZ) M₀ ν
  have herg₀ := ergodic_height_initial_of_path_law_eq (A.sheModel Z hZ) M₀ ν hpath herg
  obtain ⟨am, ap, hle, hslopes, hidentify⟩ := hclass ν hν herg₀
  refine ⟨am, ap, hle, hslopes, ?_⟩
  -- Under the stated slope condition, transport the joint density law at slope am.
  intro hcond
  obtain ⟨heq, hlaw⟩ := hidentify hcond
  have hdensity := density_path_law_eq_of_comp hπ hBπ am hm hB₀.1 (hdom am) (hdomain₀ am).1
  refine ⟨heq, ?_⟩
  -- The canonical height law uses the same restricted sample, logarithm and time-zero readout.
  rw [hdensity]
  exact hlaw

end KPZErgodicity.RealizationTransfer.Proofs

end
