module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.SignedLaw
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.CanonicalNoise.GreenFieldPullback

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u v

private theorem exists_canonical_reference :
    ∃ (ι : Inclusion) (P : CanonicalMeasure ι)
      (W₀ : GreensCDRP.SpaceTimeNoise HDual) (_ : GreensCDRP.IsWhiteNoise P.1 W₀)
      (_ : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
      (Z₀ : GreensCDRP.NormalizedGreenField HDual)
      (_ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
      (B₀ : HDual → SignedCocycle),
      is_original_noise_busemann P.1 W₀ Z₀ B₀ := by
  -- Choose the inclusion, canonical law, and white noise recalling its test evaluations.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W₀, hwhite, hrecall⟩ := exists_white_noise_extension_provider ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).mp hwhite
  -- Construct the regular Green field and the original-noise Busemann version for it.
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  exact ⟨ι, P, W₀, hW₀, hrecall, Z₀, hZ₀, B₀, hB₀⟩

private theorem signedLaw_eq_of_canonical_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Measure HDual}
    {π : Ω → HDual}
    (hπ : @MeasurePreserving _ _ _ (completedSigma P) π μ (completedMeasure P))
    {B : Ω → SignedCocycle} {B₀ : HDual → SignedCocycle} (hm : Measurable B)
    (hm₀ : @Measurable _ _ (completedSigma P) signedCocycleSigma B₀)
    (hBπ : B =ᵐ[μ] B₀ ∘ π) :
    signedLaw μ B hm = busemannLaw P B₀ := by
  let : MeasurableSpace HDual := completedSigma P
  -- Almost-sure agreement identifies the pushforwards, and π preserves the completed law.
  calc
    signedLaw μ B hm = Measure.map (B₀ ∘ π) μ := Measure.map_congr hBπ
    _ = busemannLaw P B₀ := ((hm₀.measurePreserving (completedMeasure P)).comp hπ).map_eq

private theorem canonical_busemann_pullback_of_equiv
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (e : Γ ≃ᵐ Ω) {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsComplete]
    {W : GreensCDRP.SpaceTimeNoise Ω} (hW : GreensCDRP.IsWhiteNoise μ W)
    {Z : GreensCDRP.NormalizedGreenField Ω} (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    {B : Ω → SignedCocycle} (hB : ∃ D, Reconstructs D μ Z B)
    {P : Measure HDual} {B₀ : HDual → SignedCocycle}
    (hpair : ∀ (ν : Measure Γ) [IsProbabilityMeasure ν] [ν.IsComplete],
      GreensCDRP.IsWhiteNoise ν (fun f => W f ∘ e) →
      GreensCDRP.IsNormalizedGreenField ν (fun f => W f ∘ e) (Z ∘ e) →
      (∃ D, Reconstructs D ν (Z ∘ e) (B ∘ e)) →
      ∃ π : Γ → HDual,
        @MeasurePreserving _ _ _ (completedSigma P) π ν (completedMeasure P) ∧
        B ∘ e =ᵐ[ν] B₀ ∘ π) :
    ∃ π : Ω → HDual,
      @MeasurePreserving _ _ _ (completedSigma P) π μ (completedMeasure P) ∧
      B =ᵐ[μ] B₀ ∘ π := by
  -- Carry the complete probability through the measurable equivalence.
  let ν := Measure.map e.symm μ
  have hup : MeasurePreserving e.symm μ ν := e.symm.measurable.measurePreserving μ
  have hdown : MeasurePreserving e ν μ := hup.symm e.symm
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hup.aemeasurable).2 inferInstance
  let : ν.IsComplete := Measure.isComplete_iff.2 fun s hs =>
    e.symm.measurableSet_preimage.1 (measurableSet_of_null ((e.symm.map_apply s).symm.trans hs))
  -- Pull back the reconstruction event, keeping its deterministic dense set.
  obtain ⟨D, hne, hcount, hdense, hrec⟩ := hB
  have hrec' : Reconstructs D ν (Z ∘ e) (B ∘ e) :=
    ⟨hne, hcount, hdense, hdown.quasiMeasurePreserving.ae hrec⟩
  obtain ⟨π, hπ, hBπ⟩ := hpair ν
    (GreensCDRP.isWhiteNoise_comp_measurePreserving hdown hW)
    (GreensCDRP.isNormalizedGreenField_comp_measurePreserving hdown hZ) ⟨D, hrec'⟩
  -- Compose with the inverse equivalence to obtain the projection on Ω.
  let : MeasurableSpace HDual := completedSigma P
  refine ⟨π ∘ e.symm, hπ.comp hup, ?_⟩
  filter_upwards [hup.quasiMeasurePreserving.ae hBπ] with ω hω
  simpa only [Function.comp_apply, e.apply_symm_apply] using hω

set_option linter.unusedVariables false in
/-- The signed Busemann versions of `cor:what->w` have a common law on the
signed-coordinate σ-algebra of `thm:tot-erg`. This uses `canonical_pair_ae`
from KM-PROVE-RT-PAIR-WIRE and `busemann_version_measurable_provider` from
KM-PROVE-RT-B-MEAS-WIRE. -/
theorem busemann_law_eq_provider_of_deps
    (h_canonical_pair_ae :
      ∀ {Ω : Type (max u v)} [MeasurableSpace Ω]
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
              signedCocycleSigma B) {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z')
    (B : Ω → SignedCocycle) (B' : Ω' → SignedCocycle)
    (hB : ∃ D, Reconstructs D A.probability Z B)
    (hB' : ∃ D, Reconstructs D A'.probability Z' B') :
    ∃ (hm : Measurable B) (hm' : Measurable B'),
      signedLaw A.probability B hm = signedLaw A'.probability B' hm' := by
  -- Choose one canonical reference field for both realizations.
  obtain ⟨ι, P, W₀, hW₀, hrecall, Z₀, hZ₀, B₀, hB₀⟩ := exists_canonical_reference
  -- Lift each sample space to the universe of the paired projection hypothesis.
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A'.probability.IsComplete := A'.hypotheses.2.2.1
  let : IsProbabilityMeasure A'.probability := A'.hypotheses.2.2.2.1
  obtain ⟨π, hπ, hBπ⟩ := canonical_busemann_pullback_of_equiv
    (MeasurableEquiv.ulift : ULift.{v} Ω ≃ᵐ Ω) A.hypotheses.2.2.2.2.1 hZ hB
    (P := P.1) (B₀ := B₀) (by
      intro ν _ _ hW hZν hBν
      obtain ⟨π, hπ, _, hpair⟩ :=
        h_canonical_pair_ae ν _ hW _ hZν _ hBν ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      exact ⟨π, hπ, hpair.mono fun _ h => h.2⟩)
  obtain ⟨π', hπ', hBπ'⟩ := canonical_busemann_pullback_of_equiv
    (MeasurableEquiv.ulift : ULift.{u} Ω' ≃ᵐ Ω') A'.hypotheses.2.2.2.2.1 hZ' hB'
    (P := P.1) (B₀ := B₀) (by
      intro ν _ _ hW hZν hBν
      obtain ⟨π, hπ, _, hpair⟩ :=
        h_canonical_pair_ae ν _ hW _ hZν _ hBν ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      exact ⟨π, hπ, hpair.mono fun _ h => h.2⟩)
  -- Obtain ambient measurability from the version theorem and from completeness.
  have hm := (h_busemann_version_measurable_provider A Z hZ B hB).1
  let : MeasurableSpace HDual := completedSigma P.1
  have hm' : Measurable B' := (hB₀.1.comp hπ'.measurable).congr_ae hBπ'.symm
  -- Compare both pushforwards to the same reference law.
  have hlaw := signedLaw_eq_of_canonical_pair hπ hm hB₀.1 hBπ
  have hlaw' := signedLaw_eq_of_canonical_pair hπ' hm' hB₀.1 hBπ'
  exact ⟨hm, hm', hlaw.trans hlaw'.symm⟩

set_option linter.unusedVariables false in
/-- The zero-one conclusion of `thm:tot-erg` transfers at the supplied nonzero
shift by `busemann_totally_ergodic_provider` and `canonical_pair_ae` from
KM-PROVE-RT-PAIR-WIRE. -/
theorem busemann_totally_ergodic_provider_of_deps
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
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω))) {Ω : Type u} [MeasurableSpace Ω]
    (A₀ : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A₀.probability A₀.noise Z)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D A₀.probability Z B)
    (r z : ℝ) (hrz : (r,z) ≠ (0,0)) (A : Set SignedCocycle)
    (hA : @MeasurableSet _ signedCocycleSigma A)
    (hinv : signed_shift_invariant r z A) :
    A₀.probability (B ⁻¹' A) = 0 ∨ A₀.probability (B ⁻¹' A) = 1 := by
  -- Pair the supplied version with the canonical original-noise field.
  obtain ⟨ι, P, W₀, hW₀, hrecall, Z₀, hZ₀, B₀, hB₀⟩ := exists_canonical_reference
  let : A₀.probability.IsComplete := A₀.hypotheses.2.2.1
  let : IsProbabilityMeasure A₀.probability := A₀.hypotheses.2.2.2.1
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae A₀.probability A₀.noise A₀.hypotheses.2.2.2.2.1 Z hZ B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  -- Use the same invariant signed-coordinate event at the same shift.
  have hzero := KPZErgodicity.busemann_totally_ergodic_provider
    ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ r z hrz A hA hinv
  -- The paired equality identifies the events almost surely on the ambient space.
  have hBπ : B =ᵐ[A₀.probability] B₀ ∘ π := hpair.mono fun _ h => h.2
  let : MeasurableSpace HDual := completedSigma P.1
  have hmass : A₀.probability (B ⁻¹' A) = busemannLaw P.1 B₀ A := calc
    A₀.probability (B ⁻¹' A) = A₀.probability (π ⁻¹' (B₀ ⁻¹' A)) :=
      measure_congr (hBπ.preimage A)
    _ = completedMeasure P.1 (B₀ ⁻¹' A) :=
      hπ.measure_preimage (hB₀.1 hA).nullMeasurableSet
    _ = busemannLaw P.1 B₀ A := (Measure.map_apply hB₀.1 hA).symm
  rwa [hmass]

end KPZErgodicity.RealizationTransfer.Proofs

end
