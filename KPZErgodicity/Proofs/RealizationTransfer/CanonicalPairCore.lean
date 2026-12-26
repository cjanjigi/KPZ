module

public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Proofs.RealizationTransfer.GreenComp

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- The paired transfer of cor:what→w, assuming raw_noise_factor (KM-PROVE-RT-DUAL),
reconstructs_pullback and
original_noise_busemann_ae_eq_comp_provider (KM-PROVE-RT-RECON),
reconstructs_on_provider (KM-PROVE-RT-REBASE-WIRE). -/
theorem canonical_pair_ae_of_deps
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
    (h_original_noise_busemann_ae_eq_comp_provider :
      ∀ {Ω : Type u} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B'),
      B =ᵐ[P] B' ∘ π)
    (h_reconstructs_on_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
          (D : Set ℝ) (hc : D.Countable) (hd : Dense D),
      Reconstructs D P Z B)
    {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
    (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀) :
    ∃ π : Ω → HDual,
      @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
      (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
      (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)) := by
  -- Select one noise factor and identify the Green fields along it.
  obtain ⟨π, hπ, hnoise⟩ := h_raw_noise_factor μ W hW ι P W₀ hW₀ hrecall
  have hgreen := green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  -- Lift the same factor to the completed canonical measure.
  have hpre (s : Set HDual) (hs : NullMeasurableSet s P.1) :
      MeasurableSet (π ⁻¹' s) :=
    (hs.preimage hπ.quasiMeasurePreserving).measurable_of_complete
  have hmeasure (s : Set HDual) (hs : NullMeasurableSet s P.1) :
      μ (π ⁻¹' s) = P.1 s := hπ.measure_preimage hs
  have hπc : @MeasurePreserving Ω HDual _ (completedSigma P.1) π μ
      (completedMeasure P.1) := by
    let : MeasurableSpace HDual := completedSigma P.1
    refine ⟨?_, ?_⟩
    · intro s hs
      exact hpre s hs
    · apply Measure.ext
      intro s hs
      rw [Measure.map_apply (show @Measurable Ω HDual _ (completedSigma P.1) π from
        fun s hs => hpre s hs) hs]
      exact hmeasure s hs
  -- Reconstruct both fields on the rational dense set.
  have hrat := (original_noise_busemann_rat_iff_provider P.1 W₀ Z₀ B₀).2 hB₀
  have hcanonical := ((canonical_v3_iff_v2_provider rationalBusemannSlopes P.1 W₀ Z₀ B₀).2 hrat).2
  have hambient := h_reconstructs_on_provider μ W hW Z hZ B hB rationalBusemannSlopes
    KPZErgodicity.countable_rationalBusemannSlopes_provider
    KPZErgodicity.dense_rationalBusemannSlopes_provider
  -- Compare the reconstructed fields along the completed factor.
  have hb : B =ᵐ[μ] B₀ ∘ π := by
    let : MeasurableSpace HDual := completedSigma P.1
    exact h_original_noise_busemann_ae_eq_comp_provider hπc hgreen hambient hcanonical
  exact ⟨π, hπc, hnoise, hgreen.and hb⟩

end KPZErgodicity.RealizationTransfer.Proofs
end
