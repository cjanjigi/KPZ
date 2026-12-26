module

public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
public import KPZErgodicity.Main.Provider.BusemannDense.R7.ExistsOriginalNoiseBusemannV2
import HermiteSobolev.Space.ProbabilitySpaceModel
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Noise.SigmaBasic

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u v

private theorem measurePreserving_completedDual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] {Q : Measure HDual} {π : Ω → HDual}
    (hπ : MeasurePreserving π P Q) :
    @MeasurePreserving Ω HDual _ (completedSigma Q) π P (completedMeasure Q) := by
  -- The raw preimage is null measurable, hence measurable by ambient completeness.
  have hm : @Measurable Ω HDual _ (completedSigma Q) π := by
    intro A hA
    change NullMeasurableSet A Q at hA
    exact (hA.preimage hπ.quasiMeasurePreserving).measurable_of_complete
  refine @MeasurePreserving.mk Ω HDual _ (completedSigma Q) π P (completedMeasure Q) hm ?_
  refine @Measure.ext HDual (completedSigma Q) _ _ ?_
  intro A hA
  rw [Measure.map_apply hm hA]
  change NullMeasurableSet A Q at hA
  -- The completion assigns the same mass to the target event.
  exact hπ.measure_preimage hA

private theorem measurable_fullNoise_countableGreenReadout
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    Measurable[GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top]
      (fun ω => countableGreenReadout (Z ω)) := by
  have hcoord : ∀ q, Measurable[GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top]
      (fun ω => countableGreenReadout (Z ω) q) := by
    intro q
    have ht : (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) := Rat.cast_lt.mpr q.2
    -- Each chaos coordinate is measurable on its finite slab and hence on the full band.
    have hm := GreensCDRP.measurable_noiseSigma_rnField_apply P W Z hZ
      (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ) 1 ht
    have hband := GreensCDRP.noiseSigma_mono P W (EReal.coe_lt_coe_iff.mpr ht)
      bot_lt_top bot_le le_top
    -- The physical Green coordinate multiplies the normalized one by the heat kernel.
    change Measurable[GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top] (fun ω =>
      GreensCDRP.heat ((q.1.2.1 : ℝ) - q.1.1.1) ((q.1.2.2 : ℝ) - q.1.1.2) *
        Z ω (⟨((q.1.1.1 : ℝ), q.1.1.2, q.1.2.1, q.1.2.2), ht.le⟩, 1))
    exact measurable_const.mul (hm.mono hband le_rfl)
  -- Assemble the readout from its rational endpoint coordinates.
  let : MeasurableSpace Ω := GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top
  exact Measurable.of_eval hcoord

set_option linter.unusedVariables false in
/-- The canonical v2 provider supplies the dense-slope limits in `eq:buslimhat`
and the signed extensions in `Busconthat` on the supplied dense set. The
full-band Green readout gives the measurable factor in `cor:what->w`; the
completed projection and event pullback transfer that reconstruction to the
ambient field. Assumes `raw_noise_factor` from KM-PROVE-RT-DUAL and
`reconstructs_pullback` from KM-PROVE-RT-RECON. -/
theorem exists_original_noise_busemann_provider_of_deps
    (h_raw_noise_factor :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω),
      ∃ π : Ω → HDual, MeasurePreserving π μ P.1 ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π))
    (h_reconstructs_pullback :
      ∀ {Ω : Type u} {Ω' : Type}
          [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'}
          (hπ : MeasurePreserving π μ ν)
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[μ] Z' ∘ π)
          {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB' : Reconstructs D ν Z' B') (hB : B =ᵐ[μ] B' ∘ π),
      Reconstructs D μ Z B) {Ω : Type u} [MeasurableSpace Ω] (D : Set ℝ) (hc : D.Countable) (hd : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B := by
  -- Choose the canonical noise and Green field, then reconstruct on the prescribed D.
  obtain ⟨ι, _, _, Q, W₀, _, hW₀, hrecall, _⟩ := exists_probability_space_model_provider
  let : IsProbabilityMeasure Q.1 := Q.2.1
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField
    HDual Q.1 W₀ hW₀
  let : Countable D := hc.to_subtype
  obtain ⟨B₀, hB₀⟩ := KPZErgodicity.exists_original_noise_busemann_v2_provider
    D hd ι Q W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨⟨_, _, F, hF, hread⟩, hrecon₀⟩ :=
    (canonical_reconstruction_iff_provider D Q.1 W₀ Z₀ B₀).mp hB₀
  -- Use the canonical measurable readout on the actual ambient field at every sample.
  let B : Ω → SignedCocycle := fun ω => F (countableGreenReadout (Z ω))
  have hBnoise : Measurable[GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top] B :=
    hF.comp (measurable_fullNoise_countableGreenReadout P W Z hZ)
  have hBmeas : Measurable B :=
    hBnoise.mono (GreensCDRP.noiseSigma_le P W hW.1 ⊥ ⊤ bot_lt_top) le_rfl
  -- Keep one noise projection and extend its target law to the completed dual.
  obtain ⟨π, hπ, hnoise⟩ := h_raw_noise_factor P W hW ι Q W₀ hW₀ hrecall
  have hπc := measurePreserving_completedDual hπ
  -- The fixed-test identities identify the whole Green field under the same projection.
  have hgreen := @green_eq_of_noise_factor Ω HDual _ (completedSigma Q.1)
    P (completedMeasure Q.1) _ π hπc W W₀ hW hnoise Z Z₀ hZ
    (GreensCDRP.isNormalizedGreenField_completion hZ₀)
  have hBπ : B =ᵐ[P] B₀ ∘ π := by
    filter_upwards [hgreen] with ω hω
    exact (congrArg (fun z => F (countableGreenReadout z)) hω).trans (hread (π ω)).symm
  -- Pull the common reconstruction event back along that projection.
  have hrecon := @h_reconstructs_pullback Ω HDual _ (completedSigma Q.1)
    D P (completedMeasure Q.1) π hπc Z Z₀ hgreen B B₀ hrecon₀ hBπ
  exact ⟨B, ⟨hBmeas, hBnoise, F, hF, fun _ => rfl⟩, hrecon⟩

set_option linter.unusedVariables false in
/-- The original version in `cor:what->w` has the same joint Green and Busemann
law as a consequence of descent along the supplied extension map. The
measurable Green factor and ambient reconstruction transfer are established
above. Assumes `raw_noise_factor` from KM-PROVE-RT-DUAL and
`reconstructs_pullback` and `extended_busemann_descent_provider` from KM-PROVE-RT-RECON. -/
theorem exists_original_noise_busemann_of_extension_provider_of_deps
    (h_raw_noise_factor :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω),
      ∃ π : Ω → HDual, MeasurePreserving π μ P.1 ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π))
    (h_reconstructs_pullback :
      ∀ {Ω : Type u} {Ω' : Type}
          [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'}
          (hπ : MeasurePreserving π μ ν)
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[μ] Z' ∘ π)
          {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB' : Reconstructs D ν Z' B') (hB : B =ᵐ[μ] B' ∘ π),
      Reconstructs D μ Z B)
    (h_extended_busemann_descent_provider :
      ∀ {Ω : Type v} {Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B')
          (hmZ : Measurable Z') (hmB : Measurable B'),
      B =ᵐ[P] B' ∘ π ∧
            IdentDistrib (fun ω => (Z ω, B ω)) (fun ω => (Z' ω, B' ω)) P P') {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    {ν : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π ν P)
    {Z' : GreensCDRP.NormalizedGreenField Ω'} (hz : Z' =ᵐ[ν] Z ∘ π)
    (F : Ω' → SignedCocycle) (hF : Reconstructs D ν Z' F) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧
      F =ᵐ[ν] B ∘ π ∧
      IdentDistrib (fun p => (Z' p, F p)) (fun ω => (Z ω, B ω)) ν P := by
  -- The supplied extension already reconstructs on a countable dense D.
  have hc : D.Countable := hF.2.1
  have hd : Dense D := hF.2.2.1
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider_of_deps
    h_raw_noise_factor h_reconstructs_pullback D hc hd P W hW Z hZ
  -- Descent identifies the fields and transports their joint law along the supplied map.
  have hdesc := h_extended_busemann_descent_provider hπ hz hF hB.2 hZ.1 hB.1.1
  exact ⟨B, hB, hdesc⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
