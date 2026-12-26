module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Main.Provider.BusemannDense.R3.OriginalNoiseBusemannAeUniqueV2
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Pull back the common reconstruction event. This is a measure-theoretic derivation
for the transfer following `cor:what->w`, including its guarded limits. -/
theorem reconstructs_pullback {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π μ ν)
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : Z =ᵐ[μ] Z' ∘ π)
    {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
    (hB' : Reconstructs D ν Z' B') (hB : B =ᵐ[μ] B' ∘ π) :
    Reconstructs D μ Z B := by
  obtain ⟨hne, hc, hd, he⟩ := hB'
  refine ⟨hne, hc, hd, ?_⟩
  -- Pull back the one event, then substitute the fields and guarded ratios.
  filter_upwards [hπ.quasiMeasurePreserving.ae he, hZ, hB] with ω heω hz hb
  simpa only [Function.comp_apply, hz, hb] using heω

/-- The reconstruction limits identify the pullback field. The dense Green-ratio
and signed-limit uniqueness inputs formalize the limits cited in `eq:buslimhat`
and `Busconthat` in the proof of `cor:what->w`; comparison is a derived step. -/
theorem original_noise_busemann_ae_eq_comp_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
    (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B') :
    B =ᵐ[P] B' ∘ π := by
  obtain ⟨_, _, hD, he⟩ := hB
  obtain ⟨_, _, _, he'⟩ := hB'
  -- Compare both reconstruction events on the same sample.
  filter_upwards [he, hπ.quasiMeasurePreserving.ae he', hZ] with ω hω hω' hz
  have hrat (a : D) : B ω a.1 .minus = B' (π ω) a.1 .minus := by
    apply dense_green_ratio_limit_unique_v2 (hω.1 a)
    simpa only [Function.comp_apply] using hz ▸ hω'.1 a
  have hfield : (fun a : DenseSlopeIndex D => B ω a.1 .minus) =
      (fun a : DenseSlopeIndex D => B' (π ω) a.1 .minus) := funext hrat
  -- Equality on dense slopes makes the two signed limits identical.
  funext lam sig
  apply ContinuousMap.ext
  intro q
  have h₂ := hω'.2 lam sig q
  rw [← hfield] at h₂
  exact dense_signed_limit_unique_v2 hD (hω.2 lam sig q) h₂

/-- Same-realization uniqueness follows by applying the comparison derived from
`eq:buslimhat` and `Busconthat` to the identity map. -/
theorem original_noise_busemann_ae_unique_provider {Ω : Type*} [MeasurableSpace Ω] (D : Set ℝ) (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (B₁ B₂ : Ω → SignedCocycle) (h₁ : is_original_noise_busemann_v3 D P W Z B₁)
    (h₂ : is_original_noise_busemann_v3 D P W Z B₂) :
    ∀ᵐ ω ∂P, B₁ ω = B₂ ω := by
  have h := original_noise_busemann_ae_eq_comp_provider (MeasurePreserving.id P)
      (Filter.Eventually.of_forall fun _ => rfl) h₁.2 h₂.2
  filter_upwards [h] with ω hω
  exact hω

/-- Characterize canonical reconstruction by almost-everywhere equality, combining
the derived comparison and pullback steps for `cor:what->w`. -/
theorem reconstructs_iff_ae_eq_canonical_provider {Ω : Type*} [MeasurableSpace Ω] {D : Set ℝ}
    {P : Measure HDual} {W : GreensCDRP.SpaceTimeNoise HDual}
    {Z₀ : GreensCDRP.NormalizedGreenField HDual} {B₀ : HDual → SignedCocycle}
    (h₀ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z₀ B₀)
    {μ : Measure Ω} {π : Ω → HDual}
    (hπ : @MeasurePreserving _ _ _ (completedSigma P) π μ (completedMeasure P))
    {Z : GreensCDRP.NormalizedGreenField Ω} (hZ : Z =ᵐ[μ] Z₀ ∘ π)
    (B : Ω → SignedCocycle) :
    Reconstructs D μ Z B ↔ B =ᵐ[μ] B₀ ∘ π := by
  let : MeasurableSpace HDual := completedSigma P
  exact ⟨fun h => original_noise_busemann_ae_eq_comp_provider hπ hZ h h₀.2,
    fun h => reconstructs_pullback hπ hZ h₀.2 h⟩

/-- The transfer following `cor:what->w` preserves the joint Green and Busemann
law. The measurable-pair law calculation is a derived measure-theoretic step. -/
theorem extended_busemann_descent_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
    (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B')
    (hmZ : Measurable Z') (hmB : Measurable B') :
    B =ᵐ[P] B' ∘ π ∧
      IdentDistrib (fun ω => (Z ω, B ω)) (fun ω => (Z' ω, B' ω)) P P' := by
  have hb := original_noise_busemann_ae_eq_comp_provider hπ hZ hB hB'
  refine ⟨hb, ?_⟩
  -- Transport the measurable pair and replace it by its almost-everywhere version.
  have hm : Measurable (fun ω => (Z' ω, B' ω)) := hmZ.prodMk hmB
  have he : (fun ω => (Z ω, B ω)) =ᵐ[P] (fun ω => (Z' (π ω), B' (π ω))) := by
    filter_upwards [hZ, hb] with ω hz hbw
    exact Prod.ext hz hbw
  refine ⟨(hm.comp hπ.measurable).aemeasurable.congr he.symm, hm.aemeasurable, ?_⟩
  rw [Measure.map_congr he]
  change Measure.map ((fun ω => (Z' ω, B' ω)) ∘ π) P = _
  rw [← Measure.map_map hm hπ.measurable, hπ.map_eq]

end KPZErgodicity.RealizationTransfer.Proofs

end
