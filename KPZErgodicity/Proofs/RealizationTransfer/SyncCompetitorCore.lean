module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncCompetitorCoreAux
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBasinPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Gaussian.CanonicalLaw
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import KPZErgodicity.State.NormalizedProfiles
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter Set HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

private theorem measure_dist_ge_le_of_retained
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → X} {U : ℕ → Ω → X} {discard : ℕ → Set Ω} {η : ℝ≥0∞}
    (hU : ∀ n, Measurable (U n))
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (f ω)))
    (hMass : ∀ n, μ (discard n) ≤ η)
    (hRetained : ∀ n, ∀ᵐ ω ∂μ, ω ∉ discard n → U n ω = g ω)
    (ε : ℝ) (hε : 0 < ε) :
    μ {ω | ε ≤ dist (g ω) (f ω)} ≤ η := by
  -- Split the discrepancy event into discarded samples and pullback errors.
  have hBound (n : ℕ) :
      μ {ω | ε ≤ dist (g ω) (f ω)} ≤ η + μ {ω | ε ≤ dist (U n ω) (f ω)} := by
    have hCover : {ω | ε ≤ dist (g ω) (f ω)} ≤ᵐ[μ]
        discard n ∪ {ω | ε ≤ dist (U n ω) (f ω)} := by
      filter_upwards [hRetained n] with ω hω hdist
      by_cases hd : ω ∈ discard n
      · exact Or.inl hd
      · apply Or.inr
        change ε ≤ dist (U n ω) (f ω)
        rw [hω hd]
        exact hdist
    exact (measure_mono_ae hCover).trans
      ((measure_union_le _ _).trans (add_le_add_left (hMass n) _))
  -- Almost-sure pullback convergence sends the second probability to zero.
  have hSmall := (tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_of_tendsto_ae (fun n => (hU n).aestronglyMeasurable) hLimit)) ε hε
  have hTend : Tendsto (fun n => η + μ {ω | ε ≤ dist (U n ω) (f ω)}) atTop (𝓝 η) := by
    simpa only [add_zero] using tendsto_const_nhds.add hSmall
  exact ge_of_tendsto' hTend hBound

set_option linter.unusedVariables false in
/-- At a fixed slope every invariant competitor with the required growth equals
the minus attractor almost surely (`cor:1f1s`, KE20). The proof assumes
`basin_pullback_ae` from KM-PROVE-RT-SYNC-BASIN-WIRE and
`canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE. -/
theorem invariant_competitor_eq_of_deps
    (h_basin_pullback_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B)
          (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
          (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
          (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
          (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T),
      ∀ᵐ ω ∂M.probability, ∀ lam sig, lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig))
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
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (lam : ℝ) (g : Ω → State) (hg : is_she_invariant_graph D g)
    (hgrowth : ∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) :
    g =ᵐ[M.probability] fun ω => A ω lam .minus := by
  let := M.isProbability
  let := M.complete
  let f : Ω → State := fun ω => A ω lam .minus
  -- Choose one canonical noise, Green field, and reference Busemann field.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W₀, hW₀', hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).mp hW₀'
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  -- Pull back sign agreement through the projection identifying the supplied Busemann field.
  obtain ⟨π, hπ, _, hFields⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  have hSign : ∀ᵐ ω ∂M.probability, lam ∈ equalSignDomain (B₀ (π ω)) := by
    have hCanonical :=
      original_noise_busemann_fixed_slope_sign_eq ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ lam
    let : MeasurableSpace HDual := completedSigma P.1
    exact hπ.quasiMeasurePreserving.ae hCanonical
  have hSlope : ∀ᵐ ω ∂M.probability, lam ∉ exceptionalSlopes (B ω) := by
    filter_upwards [hSign, hFields] with ω hSign hField
    rw [hField.2]
    rintro ⟨s, x, t, y, hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) hSign)
  -- Use an unbounded sequence of positive integer restarts in the prescribed sample set.
  let T : Set ℝ≥0 := range fun n : ℕ => (n : ℝ≥0)
  have hUnbounded : ¬ BddAbove T := by
    refine not_bddAbove_iff.mpr fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt a
    exact ⟨n, mem_range_self n, hn⟩
  let time (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  let sample (n : ℕ) : T := ⟨time n, ⟨n + 1, Nat.cast_add_one n⟩⟩
  have hSample : Tendsto sample atTop (sampledPositiveInfinity T) := by
    apply tendsto_comap_iff.mpr
    change Tendsto time atTop atTop
    exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right
      (show (0 : ℝ≥0) ≤ 1 from zero_le_one)) tendsto_natCast_atTop_atTop
  have hBasinLimit := h_basin_pullback_ae M B hB N D hD A hA T (countable_range _) hUnbounded
  have hSecondCountable : SecondCountableTopology State := by
    let : PolishSpace State := normalized_profile_polish.1
    infer_instance
  let : MetricSpace State := D.1
  have hBorelMetric : @BorelSpace State D.1.toUniformSpace.toTopologicalSpace
      instMeasurableSpaceState := by
    rw [hD.1]
    exact instBorelSpaceState
  have hSecondCountableMetric :
      @SecondCountableTopology State D.1.toUniformSpace.toTopologicalSpace := by
    rw [hD.1]
    exact hSecondCountable
  let shift (n : ℕ) := M.noiseShift (-(time n : ℝ))
  -- Pull back the graph identity at each restart and intersect over the integers.
  have hGraph : ∀ᵐ ω ∂M.probability, ∀ n : ℕ,
      sheCocyclePhi D (time n) (shift n ω) (g (shift n ω)) = g ω := by
    refine ae_all_iff.mpr fun n => ?_
    have hpos : 0 < time n := by dsimp [time]; positivity
    filter_upwards [(M.shiftPreserving (-(time n : ℝ))).quasiMeasurePreserving.ae
      (hg.2 (time n) hpos)] with ω hω
    change sheCocyclePhi D (time n) (shift n ω) (g (shift n ω)) =
      g (N.theta (time n : ℝ) (shift n ω)) at hω
    have hReturn : N.theta (time n : ℝ) (shift n ω) = ω := by
      rw [hD.2.1]
      change M.noiseShift (time n : ℝ) (M.noiseShift (-(time n : ℝ)) ω) = ω
      rw [← M.shift_add, add_neg_cancel, M.shift_zero]
    rwa [hReturn] at hω
  -- It suffices to show that every positive threshold event has zero mass.
  have hZero (ε : ℝ) (hε : 0 < ε) :
      M.probability {ω | ε ≤ dist (g ω) (f ω)} = 0 := by
    apply le_antisymm _ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    change M.probability {ω | ε ≤ dist (g ω) (f ω)} ≤ 0 + (η : ℝ≥0∞)
    rw [zero_add]
    -- Replace discarded competitor profiles by the retained state.
    classical
    obtain ⟨K, hK, hDiscard, u₀, hu₀, hFamily⟩ :=
      ambient_moving_competitor_control M lam g hg.1 hgrowth η (ENNReal.coe_pos.mpr hη)
    let p : Ω → State := (g ⁻¹' K).piecewise g (fun _ => u₀)
    have hpm : Measurable p := hg.1.piecewise (hK.preimage hg.1) measurable_const
    have hpK (ω : Ω) : p ω ∈ K := by
      by_cases h : g ω ∈ K
      · rwa [show p ω = g ω from piecewise_eq_of_mem _ _ _ h]
      · rw [show p ω = u₀ from piecewise_eq_of_notMem _ _ _ h]
        exact hu₀
    -- Every orbit of the patched graph has admissible sampled slices.
    have hpBasin : p ∈ globalAttractorBasin (fun r ω => M.noiseShift r ω) lam T := by
      refine ⟨fun ω => (p ω).1, fun ω => ?_, fun ω => ?_⟩
      · apply Subtype.ext
        apply Subtype.ext
        funext x
        change (p ω).1.1 x / (p ω).1.1 0 = (p ω).1.1 x
        rw [(p ω).2, div_one]
      · exact hFamily (fun t : T => p (M.noiseShift (-(t.1 : ℝ)) ω)) (fun _ => hpK _)
    let U (n : ℕ) (ω : Ω) := sheCocyclePhi D (time n) (shift n ω) (p (shift n ω))
    have hU (n : ℕ) : Measurable (U n) :=
      ((D.2.phi_measurable (time n)).mono
        (sup_le_sup (MeasurableSpace.comap_mono (N.slab_le 0 (time n : ℝ))) le_rfl)
        le_rfl).comp
        ((shift n).measurable.prodMk (hpm.comp (shift n).measurable))
    -- Basin attraction gives convergence along the positive integer restarts.
    have hLimit : ∀ᵐ ω ∂M.probability, Tendsto (fun n => U n ω) atTop
        (@nhds State D.1.toUniformSpace.toTopologicalSpace (f ω)) := by
      filter_upwards [hBasinLimit, hSlope] with ω hBasin hω
      rw [hD.1]
      exact (hBasin lam .minus hω p hpBasin).comp hSample
    let discard (n : ℕ) := shift n ⁻¹' (g ⁻¹' K)ᶜ
    -- Shift preservation transfers the discarded probability to each restart.
    have hMass (n : ℕ) : M.probability (discard n) ≤ η := by
      change M.probability (shift n ⁻¹' (g ⁻¹' K)ᶜ) ≤ η
      rw [(M.shiftPreserving (-(time n : ℝ))).measure_preimage
        ((hK.preimage hg.1).compl.nullMeasurableSet)]
      exact hDiscard
    -- On retained samples the patched input equals the invariant input.
    have hRetained (n : ℕ) : ∀ᵐ ω ∂M.probability, ω ∉ discard n → U n ω = g ω := by
      filter_upwards [hGraph] with ω hω hKeep
      have hIn : g (shift n ω) ∈ K := not_not.mp hKeep
      have hp : p (shift n ω) = g (shift n ω) := piecewise_eq_of_mem _ _ _ hIn
      simpa only [U, hp] using hω n
    exact @measure_dist_ge_le_of_retained Ω State _ D.1 _ hBorelMetric
      hSecondCountableMetric _ _ f g U discard η hU hLimit hMass hRetained ε hε
  -- Letting the discarded mass go to zero at countably many thresholds gives equality.
  have hNear : ∀ᵐ ω ∂M.probability, ∀ k : ℕ, dist (g ω) (f ω) < 1 / (k + 1) :=
    ae_all_iff.mpr fun k => ae_iff.mpr (by
      simpa only [not_lt] using hZero (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hNear] with ω hω
  apply dist_eq_zero.mp
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
  exact (not_lt_of_ge hk.le) (hω k)

end KPZErgodicity.RealizationTransfer.Proofs

end
