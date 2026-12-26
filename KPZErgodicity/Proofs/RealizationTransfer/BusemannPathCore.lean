module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.PolymerSpeed.SemiInfinitePolymers
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import HermiteSobolev.Space.Inclusion

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

private theorem exists_canonical_pair :
    ∃ (ι : Inclusion) (P : CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HDual) (Z : GreensCDRP.NormalizedGreenField HDual)
      (B : HDual → SignedCocycle),
      GreensCDRP.IsWhiteNoise P.1 W ∧ (∀ f ω, W (ι.1 f) ω = evaluation f ω) ∧
      GreensCDRP.IsNormalizedGreenField P.1 W Z ∧ is_original_noise_busemann P.1 W Z B := by
  -- Choose the canonical noise and its test evaluations as in `sec:WNsetting`.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W, hW, hrecall⟩ := exists_white_noise_extension_provider ι P
  -- Construct the Green field and its original-noise Busemann field on that law.
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  exact ⟨ι, P, W, Z, B, hW, hrecall, hZ, hB⟩

set_option linter.unusedVariables false in
/-- The common cocycle identity of `main:Bus` and `cocycle` holds for the supplied
version after completing the ambient law, conditional on `canonical_pair_ae`
(KM-PROVE-RT-PAIR-WIRE). -/
theorem original_noise_busemann_cocycle_ae_provider_of_deps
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
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B) :
    ∀ᵐ ω ∂P, busemann_cocycle_identity (B ω) := by
  -- Complete the ambient law while keeping the same noise, Green field, and dense set.
  let : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  have hBc : ∃ D, Reconstructs D P.completion Z B := by
    obtain ⟨D, hne, hcount, hdense, hlimits⟩ := hB
    refine ⟨D, hne, hcount, hdense, ?_⟩
    exact hlimits
  -- Use the same canonical pair for the projection and the cocycle event.
  obtain ⟨ι, P₀, W₀, Z₀, B₀, hW₀, hrecall, hZ₀, hB₀⟩ := exists_canonical_pair
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae P.completion W hWc Z hZc B hBc ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨E₀, hmeas, hprob, hprops⟩ :=
    (original_busemann_properties_provider ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀).2.2.2
  let : MeasurableSpace HDual := completedSigma P₀.1
  let : IsProbabilityMeasure (completedMeasure P₀.1) :=
    ⟨(Measure.completion_apply P₀.1 Set.univ).trans P₀.2.1.measure_univ⟩
  have hE₀ := (mem_ae_iff_prob_eq_one hmeas).2 hprob
  -- Pull back the common event and rewrite by equality of the signed fields.
  have hcocycle : ∀ᵐ ω ∂P.completion, busemann_cocycle_identity (B ω) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hE₀, hpair] with ω hω heq
    rw [heq.2]
    exact (hprops (π ω) hω).2.2.1
  -- Completion preserves the almost-everywhere filter.
  exact hcocycle

set_option linter.unusedVariables false in
/-- Transfer the common event of `lm:sem-pol` and select one family of laws
characterized by `pi`, conditional on `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE). -/
theorem semi_infinite_polymers_provider_of_deps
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
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧ ∀ ω ∈ E,
    ∃ Q : ℝ → BusemannSign → (t : ℝ) → ℝ → BackwardPolymerLaw t,
      (∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        is_backward_polymer (Z ω) (B ω) lam sig t y (Q lam sig t y) ∧
        (∀ R, is_backward_polymer (Z ω) (B ω) lam sig t y R → R = Q lam sig t y) ∧
        ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
          ∀ᵐ X ∂(Q lam sig t y).toMeasure, backward_path_locally_holder t α X) ∧
      (∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign),
              point_polymer_window_limit (Z ω) s t y hst p (Q lam sig t y) ∧
              line_polymer_window_limit (Z ω) s t y hst f (Q lam sig t y)) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign),
        (Q lam sig t y).toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign), backward_polymer_root_limit t y (Q lam sig t)) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        signed_polymer_window_limit (Z ω) (B ω) s t y lam side (Q lam side t y) := by
  classical
  -- The standing admissibility assumptions give the complete ambient noise law.
  let : TopologicalSpace Ω := A.topology
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  have hW : GreensCDRP.IsWhiteNoise A.probability A.noise := A.hypotheses.2.2.2.2.1
  -- Use one canonical pair for both the projection and the joint polymer event.
  obtain ⟨ι, P₀, W₀, Z₀, B₀, hW₀, hrecall, hZ₀, hB₀⟩ := exists_canonical_pair
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae A.probability A.noise hW Z hZ B hB ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨E₀, hmeas, hprob, hprops⟩ :=
    KPZErgodicity.semi_infinite_polymers_provider ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  let : MeasurableSpace HDual := completedSigma P₀.1
  let : IsProbabilityMeasure (completedMeasure P₀.1) :=
    ⟨(Measure.completion_apply P₀.1 Set.univ).trans P₀.2.1.measure_univ⟩
  have hE₀ := (mem_ae_iff_prob_eq_one hmeas).2 hprob
  -- Take one measurable full event where the pullback and both field identities hold.
  obtain ⟨E, hE, hEm, hEprops⟩ :=
    ((hπ.quasiMeasurePreserving.ae hE₀).and hpair).exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).1 hE, ?_⟩
  intro ω hω
  obtain ⟨hω₀, hgreen, hbusemann⟩ := hEprops ω hω
  rw [hgreen, hbusemann]
  obtain ⟨hLaw, hThermo, hSpeed, hRoot, hSigned⟩ := hprops (π ω) hω₀
  -- Select the unique law at every slope, sign, and root in this environment.
  let Q (lam : ℝ) (sig : BusemannSign) (t y : ℝ) : BackwardPolymerLaw t :=
    ((hLaw lam sig t y).1).choose
  have hQ (lam : ℝ) (sig : BusemannSign) (t y : ℝ) :
      is_backward_polymer (Z₀ (π ω)) (B₀ (π ω)) lam sig t y (Q lam sig t y) :=
    ((hLaw lam sig t y).1).choose_spec.1
  -- Apply all canonical clauses to those very laws, including the whole root family.
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam sig t y
    exact ⟨hQ lam sig t y, ((hLaw lam sig t y).1).choose_spec.2,
      (hLaw lam sig t y).2 _ (hQ lam sig t y)⟩
  · intro lam hlam t y f hf p hp s hst sig
    exact hThermo lam hlam t y f hf p hp s hst sig _ (hQ lam sig t y)
  · intro t y lam sig
    exact hSpeed t y lam sig _ (hQ lam sig t y)
  · intro t y lam sig
    exact hRoot t y lam sig (Q lam sig t) (hQ lam sig t)
  · intro s t y lam hst side
    exact hSigned s t y lam hst side _ (hQ lam side t y)

set_option linter.unusedVariables false in
/-- The laws in `sem-pol.a` exist uniquely on the same event as the full polymer
family, conditional on `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE). -/
theorem exists_unique_backward_polymer_provider_of_deps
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
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧ ∀ ω ∈ E,
      ∀ lam sig t y, ∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q := by
  -- Keep the event and family from the joint polymer theorem.
  obtain ⟨E, hEm, hE, hfamily⟩ := semi_infinite_polymers_provider_of_deps
    h_canonical_pair_ae A Z hZ B hB
  refine ⟨E, hEm, hE, ?_⟩
  intro ω hω lam sig t y
  obtain ⟨Q, hLaw, _⟩ := hfamily ω hω
  exact ⟨Q lam sig t y, (hLaw lam sig t y).1, (hLaw lam sig t y).2.1⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
