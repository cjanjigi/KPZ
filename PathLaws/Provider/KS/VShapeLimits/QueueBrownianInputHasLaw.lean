module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.State.QuotientReadouts
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import PathLaws.Frozen.KS.Spaces.Y0Borel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw

public import PathLaws.Frozen.KS.VShapeLimits.Y0ToHeightPairEmbedding
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
import PathLaws.Frozen.BI.P6MaximalTail.BrownianTwoSidedAeLinearGrowth
import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

namespace VShapeLimitsLocal

private theorem muTheta_probability (ρ : ℝ) : IsProbabilityMeasure (muTheta ρ) := by
  let h := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists
  have : IsProbabilityMeasure h.choose := h.choose_spec.1
  have hQ := (isTwoSidedBrownianReal_iff_drift_one_zero h.choose id).mpr h.choose_spec.2
  have := brownian_state_law_probability h.choose hQ ρ
  exact (Measure.isProbabilityMeasure_map_iff
    exp_log_homeomorphisms.2.2.2.2.2.2.2.measurable.aemeasurable).2 inferInstance

private theorem continuous_heightPath :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ TopologicalSpace.induced _ _
  rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem muTheta_slopes (ρ : ℝ) :
    ∀ᵐ f ∂muTheta ρ, Tendsto (fun x => f.1.1 x / x) atTop (𝓝 ρ) ∧ has_left_slope f.1.1 ρ := by
  let law := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists
  let Q := law.choose
  let : IsProbabilityMeasure Q := law.choose_spec.1
  have hQ := (isTwoSidedBrownianReal_iff_drift_one_zero Q id).mpr law.choose_spec.2
  let read : brownianProfileDomain ρ → HeightState := fun b =>
    logDensityState (AppendixCExtension.normalize
      ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩)
  have hread : Measurable read :=
    exp_log_homeomorphisms.2.2.2.2.2.2.2.measurable.comp
      (measurable_brownian_normalized_profile ρ)
  let pull := Q.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
  change ∀ᵐ f ∂(pull.map _).map logDensityState, _
  rw [Measure.map_map exp_log_homeomorphisms.2.2.2.2.2.2.2.measurable
    (measurable_brownian_normalized_profile ρ)]
  change ∀ᵐ f ∂pull.map read, _
  -- Both slope tests use continuous evaluations and countable tail thresholds.
  have heval (x : ℝ) : Continuous (fun f : HeightState => f.1.1 x / x - ρ) :=
    (((continuous_eval_const x).comp
      (continuous_heightPath.comp continuous_subtype_val)).div_const x).sub continuous_const
  have htest (f : HeightState) (l : Filter ℝ) :
      Tendsto (fun x : ℝ => f.1.1 x / x - ρ) l (𝓝 0) ↔
        Tendsto (fun x : ℝ => f.1.1 x / x) l (𝓝 ρ) := by
    simpa only [sub_self] using
      tendsto_sub_const_iff ρ (c := ρ) (f := fun x => f.1.1 x / x) (l := l)
  have hright (f : HeightState) :
      Tendsto (fun x : ℝ => f.1.1 (-x) / (-x) - ρ) atBot (𝓝 0) ↔
        Tendsto (fun x => f.1.1 x / x) atTop (𝓝 ρ) := by
    rw [← htest]
    refine ⟨fun h => ?_, fun h => h.comp tendsto_neg_atBot_atTop⟩
    simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atTop_atBot
  have hset : MeasurableSet {f : HeightState | Tendsto (fun x => f.1.1 x / x) atTop (𝓝 ρ) ∧
      has_left_slope f.1.1 ρ} := by
    simp_rw [← hright, has_left_slope, ← htest]
    exact (measurableSet_tendsto_zero_atBot _ (fun x => heval (-x))).inter
      (measurableSet_tendsto_zero_atBot _ heval)
  apply (ae_map_iff hread.aemeasurable hset).mpr
  -- Pull the Brownian growth event back to the domain used in the KM law.
  have he := MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain ρ)
  have hg := brownian_two_sided_ae_linear_growth Q (fun _ : Unit => id)
    (fun _ => hQ.1) (fun _ => hQ.2.1)
  have hg' : ∀ᵐ b ∂pull, ∀ a : ℝ, 0 < a →
      EventuallyTwoSidedLinearBound (fun _ : Unit => b.1) a := by
    refine (he.ae_map_iff (p := fun b => ∀ a : ℝ, 0 < a →
      EventuallyTwoSidedLinearBound (fun _ : Unit => b) a) (μ := pull)).mp ?_
    dsimp only [pull]
    rw [he.map_comap]
    exact ae_restrict_of_ae (hg.mono fun b hb a ha => (hb a ha).1)
  filter_upwards [hg'] with b hb
  have hsublinear (l : Filter ℝ) (hlarge : Tendsto (fun x : ℝ => |x|) l atTop) :
      Tendsto (fun x : ℝ => b.1 x / x) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := hb (ε / 2) (half_pos hε)
    filter_upwards [hlarge.eventually (eventually_ge_atTop (R : ℝ)),
      hlarge.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hx₀
    rw [Real.dist_eq, sub_zero, abs_div]
    exact (div_le_iff₀ hx₀).mpr (hR () x hx) |>.trans_lt (half_lt_self hε)
  have hlimit (l : Filter ℝ) (hlarge : Tendsto (fun x : ℝ => |x|) l atTop)
      (hc : Tendsto (fun x : ℝ => b.1 0 / x) l (𝓝 0))
      (hne : ∀ᶠ x : ℝ in l, x ≠ 0) :
      Tendsto (fun x : ℝ => (read b).1.1 x / x) l (𝓝 ρ) := by
    have ht := ((hsublinear l hlarge).sub hc).add_const ρ
    rw [sub_self, zero_add] at ht
    apply ht.congr'
    filter_upwards [hne] with x hx
    change b.1 x / x - b.1 0 / x + ρ =
      Real.log ((AppendixCExtension.normalize
        ⟨fun y => KPZInvariance.initialProfile b.1 ρ y, b.2⟩).1.1 x) / x
    rw [brownian_initial_state_pointwise, Real.log_exp, add_div, sub_div, mul_div_cancel_right₀ _ hx]
  exact ⟨hlimit atTop tendsto_abs_atTop_atTop (tendsto_id.const_div_atTop _) (eventually_ne_atTop 0),
    hlimit atBot tendsto_abs_atBot_atTop (tendsto_id.const_div_atBot _) (eventually_ne_atBot 0)⟩

/-- The input law in S Definition 2.9 has the independent Brownian
product law on pinned pairs. -/
theorem queueBrownianInput_hasLaw_provider (θ : Ioi (0 : ℝ)) :
    HasLaw (Y0.toHeightPair (θ := θ)) ((muTheta (-θ.1)).prod (muTheta θ.1))
      (queueBrownianInput θ) := by
  let _ := muTheta_probability (-θ.1)
  let _ := muTheta_probability θ.1
  have he := Y0_toHeightPair_embedding θ
  have hfst := measurePreserving_fst (μ := muTheta (-θ.1)) (ν := muTheta θ.1)
  have hsnd := measurePreserving_snd (μ := muTheta (-θ.1)) (ν := muTheta θ.1)
  have hminus := ae_of_ae_map hfst.aemeasurable (hfst.map_eq.symm ▸ muTheta_slopes (-θ.1))
  have hplus := ae_of_ae_map hsnd.aemeasurable (hsnd.map_eq.symm ▸ muTheta_slopes θ.1)
  have hfull : ∀ᵐ p ∂(muTheta (-θ.1)).prod (muTheta θ.1), p ∈ range (Y0.toHeightPair (θ := θ)) := by
    filter_upwards [hminus, hplus] with p hp hm
    exact ⟨⟨(p.1.1, p.2.1), ⟨hp.1, hp.2, hm.1, hm.2⟩,
      (mem_pinned_iff _).mpr p.1.2, (mem_pinned_iff _).mpr p.2.2⟩, rfl⟩
  exact ⟨he.measurable.aemeasurable,
    (he.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem hfull)⟩

end VShapeLimitsLocal

end PathLaws.KS

end
