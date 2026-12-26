module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasForwardLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasSampledPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.BusemannPathProperties
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastGreenField
public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

-- Use the supplied reference fields in the canonical model for the growth theorem.
private theorem canonical_minus_growth
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HDual) (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle) (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂completedMeasure P.1, ∃ v : State,
      is_attractor_state (B ω) lam .minus v ∧ state_has_slope_growth v lam := by
  -- The canonical actions furnish the completed SHE model.
  obtain ⟨U₀, hU, _⟩ := exists_unique_l2_actions_provider
  let U : L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := exists_unique_test_actions_provider ι U
  let R : TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι U R
  obtain ⟨_, _, _, M, _, _, hMP, hMW, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U R P W G hW hrecall hG
  -- Completion preserves the reference Green law for the model's noise.
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HDual := completedSigma P.1
  have hZmodel : GreensCDRP.IsNormalizedGreenField M.probability M.noise Z := by
    rw [hMP, hMW]
    exact hZc
  let M' : SHEModel HDual := { M with green := Z, rnField := hZmodel }
  have hrecall' : ∀ f ω, M'.noise (ι.1 f) ω = evaluation f ω := by
    change ∀ f ω, M.noise (ι.1 f) ω = evaluation f ω
    rw [hMW]
    exact hrecall
  have hB' : is_original_noise_busemann P.1 M'.noise M'.green B := by
    change is_original_noise_busemann P.1 M.noise Z B
    rw [hMW]
    exact hB
  have hg := signed_growth_initial_data ι P M' hMP hrecall' B hB'
  change ∀ᵐ ω ∂M.probability, _ at hg
  rw [hMP] at hg
  refine hg.mono ?_
  intro _ hω
  obtain ⟨_, _, _, _, _, _, v, hv, hvg⟩ := hω lam .minus
  exact ⟨v, hv, hvg⟩

-- At time zero, the physical cocycle formula and recovery use the same Green kernel.
private theorem fixed_slope_evolution_at_sample {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) {N : AppendixE.WhiteNoiseBase M.probability} (D : SHECocycle N)
    (ω : Ω) (t : ℝ≥0) (ht : 0 < t) (b : SignedCocycle) (lam : ℝ) (f v : State)
    (hadd : busemann_cocycle_identity b) (hrec : busemann_green_recovery (M.green ω) b)
    (hf : is_attractor_state b lam .minus f)
    (hv : ∀ x : ℝ, v.1.1 x = Real.exp (b lam .minus ((t, 0), (t, x))))
    (hphysical : ∃ d : ℝ, GreensCDRP.she_solution_value (M.green ω) 1 0 t 0 ht f.1.1 d ∧
      ∀ x : ℝ, ∃ n : ℝ, GreensCDRP.she_solution_value (M.green ω) 1 0 t x ht f.1.1 n ∧
        (sheCocyclePhi D t ω f).1.1 x = n / d) :
    sheCocyclePhi D t ω f = v := by
  obtain ⟨d, hd, hnum⟩ := hphysical
  -- Recovery identifies each physical solution value, including the denominator at zero.
  have hvalue (x a : ℝ) (ha : GreensCDRP.she_solution_value (M.green ω) 1 0 t x ht f.1.1 a) :
      a = Real.exp (b lam .minus ((0, 0), (t, x))) := by
    have hf' : (f.1.1 : ℝ → ℝ) =
        fun y => Real.exp (b lam .minus ((0, 0), (0, y))) := funext hf
    have hval := ha.2.2.2.2.2.2
    rw [hf'] at hval
    exact hval.trans (hrec 0 t 0 0 x lam .minus ht).2.2.symm
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨n, hn, hratio⟩ := hnum x
  -- Additivity cancels the exponential at the terminal spatial origin.
  calc
    _ = n / d := hratio
    _ = Real.exp (b lam .minus ((t, 0), (t, x))) := by
      rw [hvalue x n hn, hvalue 0 d hd, ← hadd lam .minus 0 0 t 0 t x,
        Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    _ = _ := (hv x).symm

set_option linter.unusedVariables false in
/-- For `cor:1f1s`, the minus attractor at a fixed slope gives the invariant class,
and this class attracts the Borel inputs forward and along the sampled pullback.
The assumptions are `exists_past_attractor_family` (KM-PROVE-RT-SYNC-FAMILY-WIRE),
`shifted_profile_coordinates` (KM-PROVE-RT-SYNC-SHIFT-WIRE),
`invariant_competitor_eq` (KM-PROVE-RT-SYNC-COMP-WIRE),
`fixed_slope_borel_limits` (KM-PROVE-RT-SYNC-BOREL-WIRE), and
`canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE). -/
theorem fixed_slope_synchronization_of_cocycle_provider_of_deps
    (h_exists_past_attractor_family :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B),
      ∃ A : Ω → AttractorFamily,
            @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
            (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
            ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (h_shifted_profile_coordinates :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B) (r : ℝ),
      ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
            B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) =
              B ω lam sig ((r, 0), (r, x)))
    (h_invariant_competitor_eq :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B)
          (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
          (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
          (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
          (lam : ℝ) (g : Ω → State) (hg : is_she_invariant_graph D g)
          (hgrowth : ∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam),
      g =ᵐ[M.probability] fun ω => A ω lam .minus)
    (h_fixed_slope_borel_limits :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B)
          (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
          (hD : is_she_cocycle M N D) (lam : ℝ) (f : Ω → State)
          (hf : ∀ᵐ ω ∂M.probability,
            IsAttractorClass (B ω) lam .minus (f ω) ∧ IsAttractorClass (B ω) lam .plus (f ω))
          (hgraph : is_she_invariant_graph D f),
      (∀ g ∈ borelSlopeClass lam, HasForwardLimit M D hD.1 g f) ∧
          ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
            ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
              ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
                HasSampledPullbackLimit M T hunbounded ω g (f ω))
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
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (lam : ℝ) :
    ∃ f : Ω → AppendixCExtension.State,
      (∀ᵐ ω ∂M.probability,
        IsAttractorClass (B ω) lam .minus (f ω) ∧
        IsAttractorClass (B ω) lam .plus (f ω)) ∧
      is_she_invariant_graph D f ∧
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam) ∧
      (∀ g : Ω → AppendixCExtension.State,
        is_she_invariant_graph D g →
        (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam,
        HasForwardLimit M D hD.1 g f) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            HasSampledPullbackLimit M T hunbounded ω g (f ω)
    := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Choose the minus member once for all conclusions of cor:1f1s.
  obtain ⟨A, _, hAm, hA⟩ := h_exists_past_attractor_family M B hB
  let f : Ω → State := fun ω => A ω lam .minus
  -- Use one canonical reference triple and its paired projection.
  obtain ⟨ι₀, hι, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨ι₀, hι⟩
  obtain ⟨P₀, hP, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨P₀, hP⟩
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀, hproperties⟩ := exists_busemann_process_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, _, hfields⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  -- Pull the common path event and the fixed-slope sign event back through π.
  obtain ⟨E, hEm, hEone, hE⟩ := hproperties.2.2.2
  let : MeasurableSpace HDual := completedSigma P.1
  have hEae : ∀ᵐ ξ ∂completedMeasure P.1, ξ ∈ E := by
    let : IsProbabilityMeasure (completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
    exact (mem_ae_iff_prob_eq_one hEm).mpr hEone
  have hpath : ∀ᵐ ω ∂M.probability, BusemannPathProperties (M.green ω) (B ω) := by
    filter_upwards [hfields, hπ.quasiMeasurePreserving.ae hEae] with ω hω hωE
    rw [hω.1, hω.2]
    exact hE (π ω) hωE
  have hsign : ∀ᵐ ω ∂M.probability, lam ∈ equalSignDomain (B ω) := by
    filter_upwards [hfields, hπ.quasiMeasurePreserving.ae (hproperties.2.1 lam)] with ω hω hs
    rw [hω.2]
    exact hs
  have hf : ∀ᵐ ω ∂M.probability,
      IsAttractorClass (B ω) lam .minus (f ω) ∧ IsAttractorClass (B ω) lam .plus (f ω) := by
    filter_upwards [hA, hsign] with ω ha hs
    change B ω lam .minus = B ω lam .plus at hs
    obtain ⟨g, hg, hnorm⟩ := ha lam .minus
    refine ⟨⟨g, hg, hnorm⟩, ⟨g, ?_, hnorm⟩⟩
    intro x
    rw [hg x]
    simp only [attractorProfile, normalizedBusemannSpatialProfile, hs]
  -- Identify the normalized representative using additivity at the origin.
  have hstate : ∀ᵐ ω ∂M.probability, is_attractor_state (B ω) lam .minus (f ω) := by
    filter_upwards [hpath, hA] with ω hp ha
    exact (is_attractor_state_iff_normalize_provider (B ω) hp.2.2.1 lam .minus (f ω)).mpr
      (ha lam .minus)
  -- At each positive time, shift the representative event and apply recovery.
  have hgraph : is_she_invariant_graph D f := by
    refine ⟨hAm lam .minus, ?_⟩
    intro t ht
    have hshiftState := (M.shiftPreserving (t : ℝ)).quasiMeasurePreserving.ae hstate
    filter_upwards [hpath, hstate, hshiftState, h_shifted_profile_coordinates M B hB t,
      hD.2.2.2.2] with ω hp hs hst hc hphysical
    have hv (x : ℝ) :
        (f (M.noiseShift (t : ℝ) ω)).1.1 x = Real.exp (B ω lam .minus ((t, 0), (t, x))) :=
      (hst x).trans (congrArg Real.exp (hc lam .minus x))
    change sheCocyclePhi D t ω (f ω) = f (N.theta (t : ℝ) ω)
    rw [hD.2.1]
    exact fixed_slope_evolution_at_sample M D ω t ht (B ω) lam (f ω) _ hp.2.2.1 hp.2.2.2.2
      hs hv (hphysical t ht (f ω))
  -- Transfer growth and identify its normalized state with the chosen family member.
  have hgrowth : ∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam := by
    have hg := hπ.quasiMeasurePreserving.ae (canonical_minus_growth ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ lam)
    filter_upwards [hfields, hstate, hg] with ω hω hs hgrow
    obtain ⟨v, hv, hvg⟩ := hgrow
    rw [← hω.2] at hv
    have heq : f ω = v := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact (hs x).trans (hv x).symm
    rwa [heq]
  -- Use this graph for both uniqueness and the two Borel attraction conclusions.
  obtain ⟨hforward, hpullback⟩ := h_fixed_slope_borel_limits M B hB N D hD lam f hf hgraph
  exact ⟨f, hf, hgraph, hgrowth, h_invariant_competitor_eq M B hB N D hD A hA lam,
    hforward, hpullback⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
