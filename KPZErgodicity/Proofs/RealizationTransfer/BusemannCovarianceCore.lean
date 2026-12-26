module

public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalLegacy
public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Main.Provider.RealizationTransfer.AdmissibleRealizationActionPreserving
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import HermiteSobolev.Symmetry.TestActions

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

/-- Pull back a common canonical covariance event along the projection in
`thm:bcov.i`–`thm:bcov.iii`. -/
private theorem covariance_event_pullback {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) [IsProbabilityMeasure A.probability]
    {ι : Inclusion} {P : CanonicalMeasure ι} (R : TestActions ι A.U)
    {π : Ω → HDual}
    (hπ : @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
      A.probability (completedMeasure P.1))
    {B : Ω → SignedCocycle} {B₀ : HDual → SignedCocycle}
    (hB : B =ᵐ[A.probability] B₀ ∘ π)
    (q : Symmetry) (T : SignedCocycle → SignedCocycle)
    (haction : π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π)
    (hcov : ∃ E : Set HDual, @MeasurableSet _ (completedSigma P.1) E ∧
      completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (φ : HDual), φ ∈ E →
        T (B₀ (dualSymmetry R q φ)) lam sig ((s, x), (t, y)) =
          B₀ φ lam sig ((s, x), (t, y))) :
    ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, T (B (A.action q ω)) = B ω := by
  let : MeasurableSpace HDual := completedSigma P.1
  -- The preimage of the canonical event is measurable and still has probability one.
  obtain ⟨E, hEm, hEone, hE⟩ := hcov
  have hEπ : ∀ᵐ ω ∂A.probability, π ω ∈ E :=
    (mem_ae_iff_prob_eq_one (hπ.measurable hEm)).mpr
      ((hπ.measure_preimage hEm.nullMeasurableSet).trans hEone)
  -- Action invariance gives the field identification at the transformed sample.
  have hBaction := (A.action_preserving_provider q).quasiMeasurePreserving.ae_eq_comp hB
  have hcovAE : ∀ᵐ ω ∂A.probability, T (B (A.action q ω)) = B ω := by
    filter_upwards [hEπ, hB, hBaction, haction] with ω hω hbase htrans hπaction
    change B ω = B₀ (π ω) at hbase
    change B (A.action q ω) = B₀ (π (A.action q ω)) at htrans
    change π (A.action q ω) = dualSymmetry R q (π ω) at hπaction
    rw [hbase, htrans, hπaction]
    funext lam sig
    apply ContinuousMap.ext
    rintro ⟨⟨s, x⟩, ⟨t, y⟩⟩
    exact hE s x t y lam sig (π ω) hω
  -- Take a measurable full event inside the simultaneous equality set.
  obtain ⟨F, hFae, hFm, hF⟩ := hcovAE.exists_measurable_mem
  exact ⟨F, hFm, (mem_ae_iff_prob_eq_one hFm).mp hFae, hF⟩

set_option linter.unusedVariables false in
/-- The fixed-action covariance of `thm:bcov.i`–`thm:bcov.iii` transfers
from the canonical field using `exists_busemann_noise_factor_provider`
(KM-PROVE-RT-B-FACTOR-WIRE). -/
theorem busemann_covariance_provider_of_deps
    (h_exists_busemann_noise_factor_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
          (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
              A.probability (completedMeasure P.1) ∧
            (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
            Z =ᵐ[A.probability] Z₀ ∘ π ∧
            (∀ (R : TestActions ι A.U) (q : Symmetry),
              π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π) ∧
            ∀ (D : Set ℝ) (B₀ : HDual → SignedCocycle),
              @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W₀ Z₀ B₀ →
              ∀ B : Ω → SignedCocycle,
                (∃ E, Reconstructs E A.probability Z B) ↔ B =ᵐ[A.probability] B₀ ∘ π)
    {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) (B : Ω → SignedCocycle)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hB : ∃ D, Reconstructs D A.probability Z B) :
    (∀ r z : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShift r z (B (A.action (.shift (-r) (-z)) ω)) = B ω) ∧
    (∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleReflection (B (A.action .spaceReflection ω)) = B ω) ∧
    ∀ r c : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShear r c (B (A.action (.shear r c) ω)) = B ω := by
  -- Use the canonical Borel law and the test actions for the supplied A.U.
  obtain ⟨ι₀, hι, _⟩ := Inclusion.exists_unique
  let ι : Inclusion := ⟨ι₀, hι⟩
  obtain ⟨P₀, hP, _⟩ := CanonicalMeasure.exists_unique ι
  let P : CanonicalMeasure ι := ⟨P₀, hP⟩
  obtain ⟨R₀, hR, _⟩ := TestActions.exists_unique ι A.U
  let R : TestActions ι A.U := ⟨R₀, hR⟩
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  -- Construct the canonical Green field with the same noise that recalls dual evaluation.
  obtain ⟨W₀, hW, hrecall⟩ := CanonicalMeasure.exists_white_noise_extension ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).mp hW
  obtain ⟨Z₀, hZ₀, _⟩ :=
    GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := canonical_exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  -- Convert that very field to rational v3 on the completed dual.
  have hB₀v2 := (original_noise_busemann_rat_iff_provider P.1 W₀ Z₀ B₀).mpr hB₀
  have hB₀v3 := (canonical_v3_iff_v2_provider rationalBusemannSlopes P.1 W₀ Z₀ B₀).mpr hB₀v2
  -- Identify the supplied B and every fixed action using one projection.
  obtain ⟨π, hπ, _, _, haction, hfactor⟩ :=
    h_exists_busemann_noise_factor_provider A Z hZ ι P W₀ hW₀ hrecall Z₀ hZ₀
  have hBπ := (hfactor rationalBusemannSlopes B₀ hB₀v3 B).mp hB
  refine ⟨?_, ?_, ?_⟩
  · intro r z
    -- Apply the shift identity with the inverse sample shift.
    have hshift := canonical_busemann_shift_covariance_provider ι A.U R P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ r z
    exact covariance_event_pullback A R hπ hBπ (.shift (-r) (-z)) (signedCocycleShift r z)
      (haction R _) hshift
  · -- Pull back the reflection identity including the slope and sign reversal.
    have hreflect :=
      canonical_busemann_reflection_covariance_provider ι A.U R P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
    exact covariance_event_pullback A R hπ hBπ .spaceReflection signedCocycleReflection
      (haction R _) hreflect
  · intro r c
    -- Pull back the compensated shear identity for the fixed r and c.
    have hshear := canonical_busemann_shear_covariance_provider ι A.U R P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ r c
    exact covariance_event_pullback A R hπ hBπ (.shear r c) (signedCocycleShear r c)
      (haction R _) hshear

end KPZErgodicity.RealizationTransfer.Proofs

end
