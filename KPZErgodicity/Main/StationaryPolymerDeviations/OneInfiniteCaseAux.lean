module

public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericGreen
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import GreensCDRP.Topology.CICM.Coordinates
public import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The compact-velocity Green shape bounds used in `Qb-LDP2` hold for the
physical Green coordinate by the marginal in `UUdef` and `b379`. -/
theorem one_infinite_green_bounds
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G)
    (hphys : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability) :
    ∀ᵐ γ ∂ν, ∀ C : ℕ, ∃ N : ℕ, ∀ (t : ℝ) (ht : 0 < t), (N : ℝ) ≤ t →
      ∀ x : ℝ, |x| ≤ C * t →
        GreensCDRP.heat t (-x) * Real.exp (-t / 24 - t / 4) ≤
            genericGreen γ 0 x t 0 ht ∧
        genericGreen γ 0 x t 0 ht ≤ GreensCDRP.heat t (-x) * Real.exp (-t / 24 + t / 4) := by
  let K := C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)
  let B (C N : ℕ) : Set K := {g | ∀ (t : ℝ) (ht : 0 < t), (N : ℝ) ≤ t →
    ∀ x : ℝ, |x| ≤ C * t →
      g ⟨(0, x, t, 0), ht⟩ ∈ Icc
        (GreensCDRP.heat t (-x) * Real.exp (-t / 24 - t / 4))
        (GreensCDRP.heat t (-x) * Real.exp (-t / 24 + t / 4))}
  -- Each bound is closed in the continuous physical Green coordinate.
  have hB (C N : ℕ) : IsClosed (B C N) := by
    simp only [B, ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_Icc.preimage (continuous_eval_const (⟨(0, x, t, 0), ht⟩ : GreensCDRP.strictTimeOrderedQuadruples))
  let A : Set K := ⋂ C : ℕ, ⋃ N : ℕ, B C N
  have hA : MeasurableSet A :=
    MeasurableSet.iInter fun C => MeasurableSet.iUnion fun N => (hB C N).measurableSet
  let := M.isProbability
  have hω : ∀ᵐ ω ∂M.probability, G ω ∈ A := by
    filter_upwards [green_shape_provider M.probability M.noise M.whiteNoise M.green M.rnField]
      with ω hshape
    obtain ⟨hpos, hshape⟩ := hshape
    apply mem_iInter.2
    intro C
    let δ : ℝ := 1 / (4 * ((C : ℝ) + 2))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R, _, herror⟩ :=
      greenShapeLogError_le_coordinate_sum ⟨M.green ω, hpos⟩ (hshape 1 one_pos) δ hδ
    obtain ⟨N, hN⟩ := exists_nat_ge R
    apply mem_iUnion.2
    refine ⟨N, ?_⟩
    intro t ht hNt x hx
    have herr := herror 0 x t 0 ht.le
    have hsum : R + |(0 : ℝ)| + |x| + |t| + |(0 : ℝ)| ≤ ((C : ℝ) + 2) * t := by
      rw [abs_zero, abs_of_pos ht]
      linarith [hN.trans hNt]
    have hscale : δ * (((C : ℝ) + 2) * t) = t / 4 := by
      dsimp [δ]
      have hne : (C : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have hb := (herr.trans (mul_le_mul_of_nonneg_left hsum hδ.le)).trans_eq hscale
    change |Real.log (GreensCDRP.normalizedGreen (M.green ω) 1 0 x t 0 ht.le) +
      (t - 0) / 24| ≤ t / 4 at hb
    have hp := hpos ⟨(0, x, t, 0), ht.le⟩
    change 0 < GreensCDRP.normalizedGreen (M.green ω) 1 0 x t 0 ht.le at hp
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    rw [hphys]
    simp only [AppendixC.green, GreensCDRP.greenFunction, sub_zero, zero_sub]
    have hh := (GreensCDRP.HeatKernel.heat_pos ht (-x)).le
    refine ⟨mul_le_mul_of_nonneg_left ?_ hh, mul_le_mul_of_nonneg_left ?_ hh⟩
    · rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr (by linarith)
  -- Transfer the measurable event through the full strict-time marginal.
  have hmap := (ae_map_iff hG.aemeasurable hA).2 hω
  rw [← hlaw] at hmap
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hmap] with γ hγ C
  obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter.1 hγ C)
  exact ⟨N, hN⟩

private theorem measurableSet_slope_limit (l : Filter ℝ) (s : ℕ → Set SpatialSlopePoint)
    (hs : (Filter.comap Subtype.val l).HasBasis (fun _ : ℕ => True) s) (a : EReal) :
    MeasurableSet {f : C(ℝ, ℝ) | Tendsto
      (fun x : SpatialSlopePoint => ((f x.1 / x.1 : ℝ) : EReal))
      (Filter.comap Subtype.val l) (𝓝 a)} := by
  let : MetricSpace EReal := TopologicalSpace.metrizableSpaceMetric EReal
  rw [show {f : C(ℝ, ℝ) | Tendsto
      (fun x : SpatialSlopePoint => ((f x.1 / x.1 : ℝ) : EReal))
      (Filter.comap Subtype.val l) (𝓝 a)} =
      ⋂ k : ℕ, ⋃ n : ℕ, {f | ∀ x ∈ s n,
        ((f x.1 / x.1 : ℝ) : EReal) ∈ Metric.closedBall a (1 / ((k : ℝ) + 1))} by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion,
      hs.tendsto_iff Metric.nhds_basis_closedBall_inv_nat_succ, true_and,
      true_implies]]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => Metric.isClosed_closedBall.preimage ?_
  exact continuous_coe_real_ereal.comp ((continuous_eval_const x.1).div_const x.1)

/-- The stationary profile marginal in `431` transfers the two limits of
`la-pm` to the time-zero cocycle used in `Qb-LDP2`. -/
theorem one_infinite_slope_limits
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma) [IsProbabilityMeasure ν]
    (hlaw : Measure.map (fun γ => genericProfile γ 0) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (lamMinus lamPlus : EReal)
    (hslopes : is_deterministic_extended_slopes P lamMinus lamPlus) :
    ∀ᵐ γ ∂ν,
      Tendsto (fun x : SpatialSlopePoint =>
        ((genericCocycle γ 0 0 0 x.1 / x.1 : ℝ) : EReal))
        (Filter.comap Subtype.val atBot) (𝓝 lamMinus) ∧
      Tendsto (fun x : SpatialSlopePoint =>
        ((genericCocycle γ 0 0 0 x.1 / x.1 : ℝ) : EReal))
        (Filter.comap Subtype.val atTop) (𝓝 lamPlus) := by
  let L : AppendixCExtension.State → C(ℝ, ℝ) := fun f =>
    ⟨fun x => Real.log (f.1.1 x), Real.continuousOn_log.comp_continuous f.1.2.1
      (fun x => (f.1.2.2.1 x).ne')⟩
  let U : AppendixCExtension.Gamma → C(ℝ, ℝ) := fun γ =>
    ⟨genericCocycle γ 0 0 0, γ.2.continuous.comp (by fun_prop)⟩
  let repr : AppendixCExtension.Profile → C(ℝ, ℝ) := fun f => ⟨f.1, f.2.1⟩
  have hrepr : Measurable repr :=
    (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable
  have hEval (x : ℝ) : Measurable (fun f : AppendixCExtension.State => f.1.1 x) :=
    ((ContinuousMap.measurable_eval x).comp hrepr).comp continuous_subtype_val.measurable
  have hL : Measurable L := ContinuousMap.measurable_iff_eval.2 fun x =>
    Real.measurable_log.comp (hEval x)
  have hU : Measurable U := ContinuousMap.measurable_iff_eval.2 fun x =>
    (ContinuousMap.measurable_eval (0, 0, 0, x)).comp measurable_snd
  have hPr : Measurable (fun f : AppendixCExtension.State => f.1.1) :=
    Measurable.of_eval hEval
  have hUr : Measurable (fun γ : AppendixCExtension.Gamma => genericProfile γ 0) :=
    Measurable.of_eval fun x => Real.measurable_exp.comp
      ((ContinuousMap.measurable_eval (0, 0, 0, x)).comp measurable_snd)
  -- Obtain the law of continuous log profiles from the raw profile marginal.
  have hUL : Measure.map U ν = Measure.map L P := by
    apply (PathLaws.identDistrib_continuous_of_fin_eval hU.aemeasurable hL.aemeasurable ?_).map_eq
    intro n x
    let F : (ℝ → ℝ) → Fin n → ℝ := fun f i => Real.log (f (x i))
    have hF : Measurable F := Measurable.of_eval fun i =>
      Real.measurable_log.comp (measurable_pi_apply (x i))
    refine ⟨Measurable.of_eval (fun i => (ContinuousMap.measurable_eval (x i)).comp hU)
        |>.aemeasurable,
      Measurable.of_eval (fun i => (ContinuousMap.measurable_eval (x i)).comp hL)
        |>.aemeasurable, ?_⟩
    have h := congrArg (Measure.map F) hlaw
    rw [Measure.map_map hF hUr, Measure.map_map hF hPr] at h
    change Measure.map (fun γ i => genericCocycle γ 0 0 0 (x i)) ν =
      Measure.map (fun f : AppendixCExtension.State => fun i => Real.log (f.1.1 (x i))) P
    simpa only [F, Function.comp_def, genericProfile,
      Real.log_exp] using h
  have hBot : (atBot : Filter ℝ).HasBasis (fun _ : ℕ => True) (fun n => Iic (-(n : ℝ))) :=
    atBot_basis.to_hasBasis (fun r _ => by
      obtain ⟨n, hn⟩ := exists_nat_ge (-r)
      exact ⟨n, trivial, Iic_subset_Iic.mpr (by linarith)⟩)
      (fun n _ => ⟨-(n : ℝ), trivial, Subset.rfl⟩)
  have hTop : (atTop : Filter ℝ).HasBasis (fun _ : ℕ => True) (fun n => Ici (n : ℝ)) :=
    atTop_basis.to_hasBasis (fun r _ => by
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, trivial, Ici_subset_Ici.mpr hn⟩)
      (fun n _ => ⟨(n : ℝ), trivial, Subset.rfl⟩)
  have hleft := measurableSet_slope_limit atBot _ (hBot.comap _) lamMinus
  have hright := measurableSet_slope_limit atTop _ (hTop.comap _) lamPlus
  have hl : ∀ᵐ f ∂P, has_stationary_left_slope f lamMinus :=
    (ae_mem_iff_measure_eq (hleft.preimage hL).nullMeasurableSet).2
      (hslopes.2.trans (measure_univ : P univ = 1).symm)
  have hr : ∀ᵐ f ∂P, has_stationary_right_slope f lamPlus :=
    (ae_mem_iff_measure_eq (hright.preimage hL).nullMeasurableSet).2
      (hslopes.1.trans (measure_univ : P univ = 1).symm)
  have hla := (ae_map_iff hL.aemeasurable hleft).2 hl
  have hra := (ae_map_iff hL.aemeasurable hright).2 hr
  rw [← hUL] at hla hra
  exact (ae_of_ae_map hU.aemeasurable hla).and (ae_of_ae_map hU.aemeasurable hra)

end KPZErgodicity

end
