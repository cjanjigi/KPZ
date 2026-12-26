module

public import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
public import KPZErgodicity.Main.Synchronization.MovingCompetitorControl
public import KPZErgodicity.Main.Synchronization.InvariantGraphDeterministicSlope
public import KPZErgodicity.State.NormalizedProfiles
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set AppendixCExtension HermiteSobolev
open scoped ENNReal NNReal Topology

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

/-- The graph at a deterministic slope is almost surely equal to every measurable
invariant competitor with that slope growth (`cor:1f1s`, KM-E8/KE20). The graph
is the minus member of the family used in `invariant_graph_deterministic_slope`. -/
theorem invariant_competitor_identification
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : SHEModel HDual), M.probability = completedMeasure P.1 →
      (∀ (h : H) (ω : HDual), M.noise (ι.1 h) ω = evaluation h ω) →
    ∀ (B : HDual → SignedCocycle), is_original_noise_busemann P.1 M.noise M.green B →
    ∀ (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N),
      is_she_cocycle M N D →
    ∀ (A : HDual → AttractorFamily),
      (∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)) →
    ∀ (lam : ℝ) (g : HDual → State), is_she_invariant_graph D g →
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) →
      g =ᵐ[M.probability] (fun ω => A ω lam .minus) := by
  intro M hP hRecall B hB N D hD A hA lam g hg hGrowth
  let : MeasurableSpace HDual := completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  let f : HDual → State := fun ω => A ω lam .minus
  -- Transfer fixed-slope sign agreement to the supplied fields, as in F1.
  obtain ⟨W, Z, B₀, hW, hRec, hZ, hB₀, _, hFields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hRecall B hB
  have hSlope : ∀ᵐ ω ∂M.probability, lam ∉ exceptionalSlopes (B ω) := by
    have hSign := original_noise_busemann_fixed_slope_sign_eq ι P W hW hRec Z hZ B₀ hB₀ lam
    rw [← hP] at hSign
    filter_upwards [hSign, hFields] with ω hSign hField
    rw [← hField.2]
    rintro ⟨s, x, t, y, hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) hSign)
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
  have hBasinLimit :=
    global_basin_state_convergence ι P M hP hRecall B hB N D hD A hA T
      (countable_range _) hUnbounded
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
      moving_competitor_control ι P M lam g hg.1 hGrowth η (ENNReal.coe_pos.mpr hη)
    let p : HDual → State := (g ⁻¹' K).piecewise g (fun _ => u₀)
    have hpm : Measurable p := hg.1.piecewise (hK.preimage hg.1) measurable_const
    have hpK (ω : HDual) : p ω ∈ K := by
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
    let shift (n : ℕ) := M.noiseShift (-(time n : ℝ))
    let U (n : ℕ) (ω : HDual) := sheCocyclePhi D (time n) (shift n ω) (p (shift n ω))
    have hU (n : ℕ) : Measurable (U n) :=
      ((D.2.phi_measurable (time n)).mono
        (sup_le_sup (MeasurableSpace.comap_mono (N.slab_le 0 (time n : ℝ))) le_rfl)
        le_rfl).comp
        ((shift n).measurable.prodMk (hpm.comp (shift n).measurable))
    -- S9 gives convergence along the positive integer restarts.
    have hLimit : ∀ᵐ ω ∂M.probability, Tendsto (fun n => U n ω) atTop
        (@nhds State D.1.toUniformSpace.toTopologicalSpace (f ω)) := by
      filter_upwards [hBasinLimit, hSlope] with ω hBasin hω
      rw [hD.1]
      exact (hBasin lam hω .minus p hpBasin).comp hSample
    let discard (n : ℕ) := shift n ⁻¹' (g ⁻¹' K)ᶜ
    -- Shift preservation transfers the discarded probability to each restart.
    have hMass (n : ℕ) : M.probability (discard n) ≤ η := by
      change M.probability (shift n ⁻¹' (g ⁻¹' K)ᶜ) ≤ η
      rw [(M.shiftPreserving (-(time n : ℝ))).measure_preimage
        ((hK.preimage hg.1).compl.nullMeasurableSet)]
      exact hDiscard
    -- Pull the graph identity back to the restart and cancel the opposite shifts.
    have hRetained (n : ℕ) : ∀ᵐ ω ∂M.probability, ω ∉ discard n → U n ω = g ω := by
      have hpos : 0 < time n := by dsimp [time]; positivity
      filter_upwards [(M.shiftPreserving (-(time n : ℝ))).quasiMeasurePreserving.ae
        (hg.2 (time n) hpos)] with ω hGraph hKeep
      have hIn : g (shift n ω) ∈ K := by
        by_contra hOut
        exact hKeep hOut
      have hp : p (shift n ω) = g (shift n ω) := piecewise_eq_of_mem _ _ _ hIn
      change sheCocyclePhi D (time n) (shift n ω) (g (shift n ω)) =
        g (N.theta (time n : ℝ) (shift n ω)) at hGraph
      have hReturn : N.theta (time n : ℝ) (shift n ω) = ω := by
        rw [hD.2.1]
        change M.noiseShift (time n : ℝ) (M.noiseShift (-(time n : ℝ)) ω) = ω
        rw [← M.shift_add, add_neg_cancel, M.shift_zero]
      simpa only [U, hp, hReturn] using hGraph
    exact @measure_dist_ge_le_of_retained HDual State _ D.1 _ hBorelMetric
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

end KPZErgodicity

end
