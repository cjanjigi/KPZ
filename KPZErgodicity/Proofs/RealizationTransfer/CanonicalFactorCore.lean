module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Proofs.RealizationTransfer.GreenComp

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal

universe u

set_option linter.unusedVariables false in
/-- The canonical factor of `sec:WNsetting` and `S9`, assuming the raw noise factor
from KM-PROVE-RT-DUAL and action comparison from KM-PROVE-RT-ACTION. -/
theorem exists_canonical_noise_factor_provider_of_deps
    (h_raw_noise_factor :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω),
      ∃ π : Ω → HDual, MeasurePreserving π μ P.1 ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π))
    (h_fixed_action_comp_eq :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (A : AdmissibleRealization Ω) (ι : Inclusion) (π : Ω → HDual)
          (hπ : ∀ f : H, A.noise (ι.1 f) =ᵐ[A.probability] evaluation f ∘ π)
          (R : TestActions ι A.U) (q : Symmetry),
      π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π) {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ π : Ω → HDual,
      @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
        A.probability (completedMeasure P.1) ∧
      (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
      Z =ᵐ[A.probability] Z₀ ∘ π ∧
      ∀ (R : TestActions ι A.U) (q : Symmetry),
        π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π
 := by
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  have hW : GreensCDRP.IsWhiteNoise A.probability A.noise := A.hypotheses.2.2.2.2.1
  -- Construct the Borel factor and retain all fixed-test identities.
  obtain ⟨π, hπ, hnoise⟩ := h_raw_noise_factor A.probability A.noise hW ι P W₀ hW₀ hrecall
  -- Lift measurability through completion using completeness of the ambient measure.
  have hm : @Measurable Ω HDual _ (completedSigma P.1) π := by
    intro s hs
    exact (NullMeasurableSet.preimage (show NullMeasurableSet s P.1 from hs) hπ.quasiMeasurePreserving).measurable_of_complete
  have hmap : ∀ s, NullMeasurableSet s P.1 → A.probability (π ⁻¹' s) = P.1 s := by
    intro s hs
    exact hπ.measure_preimage hs
  have hp : @MeasurePreserving Ω HDual _ (completedSigma P.1) π
      A.probability (completedMeasure P.1) := by
    let : MeasurableSpace HDual := completedSigma P.1
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    change A.probability (π ⁻¹' s) = P.1 s
    exact hmap s hs
  -- Compare Green fields and actions along this same projection.
  refine ⟨π, hp, hnoise, green_eq_of_noise_factor hπ hW hnoise hZ hZ₀, ?_⟩
  intro R q
  apply h_fixed_action_comp_eq A ι π ?_ R q
  intro f
  simpa only [Function.comp_def, hrecall] using hnoise (ι.1 f)

end KPZErgodicity.RealizationTransfer.Proofs
