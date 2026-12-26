module

public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightEvolution
public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightEvolution
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZHorizon.Frozen.SHE.InvariantHeight.HeightSlopeState
public import KPZHorizon.SHE.NormalizedBoundaryReadout
public import KPZHorizon.OCY.ScalingReadouts
public import KPZHorizon.Provider.SHE.HorizonInvariant.SheHorizonInvariant
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightStationary
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import PathLaws.Measure.FiniteEvaluationExt
public import PathLaws.Brownian.MaximalTail
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-! Measurable height and density readouts for H `thm:Busedrift`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology NNReal

namespace KPZHorizon

private theorem measurable_green_field {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z) (β : ℝ) :
    Measurable (fun ω => GreensCDRP.sheGreen (Z ω) β) := by
  let _ : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
      continuous_snd.snd.fst).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact (measurable_she_green_readout Z hZ β).comp
    (f := fun ω : Ω => (q, ω)) (measurable_const.prodMk measurable_id)

/-- H `joint_invar`: the exponentiated tuple is a measurable density. -/
theorem height_density_measurable {k : ℕ} (a : Fin k → ℝ) (β : PositiveTemperature) :
    Measurable (fun F : HeightSlopeState a =>
      PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  have hFi : Measurable (fun F : HeightSlopeState a => (F.1 i).1) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact Real.measurable_exp.comp (measurable_const.mul ((ContinuousMap.measurable_eval y).comp hFi))

/-- H `joint_invar`: finite readouts of the pinned height evolution, using
`normalized_she_boundary_integral_formula` at each positive time. -/
theorem height_forward_finite_readout
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZm : Measurable Z)
    (β : PositiveTemperature) {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2))
    (hS : ∀ F : HeightSlopeState lam, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1)
    (ν : ProbabilityMeasure (HeightSlopeState lam)) (n m : ℕ)
    (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < (t j : ℝ)) (y : Fin m → ℝ) :
    ∀ᵐ p ∂ μ.prod (ν : Measure (HeightSlopeState lam)), ∀ j,
      (fun i l => Real.exp (β.1 * (S p.1 (t j) p.2).1 i (y l))) =
        normalizedSheFiniteEvaluation (k := k) (t j : ℝ) (ht j) y
          (GreensCDRP.sheGreen (Z p.1) β.1,
            PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (p.2.1 i).1)) := by
  -- Use product measurability to integrate the pointwise evolution event.
  apply ae_all_iff.mpr
  intro j
  let den (F : HeightSlopeState lam) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)
  have hden : Measurable den := height_density_measurable lam β
  let A (p : Ω × HeightSlopeState lam) := fun i l =>
    Real.exp (β.1 * (S p.1 (t j) p.2).1 i (y l))
  let D (p : Ω × HeightSlopeState lam) :=
    normalizedSheFiniteEvaluation (k := k) (t j : ℝ) (ht j) y
      (GreensCDRP.sheGreen (Z p.1) β.1, den p.2)
  have hA : Measurable A := Measurable.of_eval fun i => Measurable.of_eval fun l =>
    Real.measurable_exp.comp (measurable_const.mul ((ContinuousMap.measurable_eval (y l)).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp (hSm (t j)))))))
  have hD : Measurable D := (measurable_normalizedSheFiniteEvaluation (k := k) _ (ht j) y).comp
    (((measurable_green_field Z hZm β.1).comp measurable_fst).prodMk (hden.comp measurable_snd))
  have hM : MeasurableSet {p | A p = D p} := measurableSet_eq_fun hA hD
  change A =ᵐ[μ.prod (ν : Measure (HeightSlopeState lam))] D
  apply (Measure.ae_prod_iff_ae_ae hM).2
  apply (Measure.ae_ae_comm hM).2
  refine Eventually.of_forall fun F => (hS F).mono fun ω hω => ?_
  -- At positive time, exponentiating the logarithmic solution gives the ratio.
  rcases hω (t j) with ⟨hz, _⟩ | ⟨_, V, hV, hVpos, hlog⟩
  · exact ((ht j).ne' (by rw [hz]; rfl)).elim
  · funext i l
    change Real.exp (β.1 * (S ω (t j) F).1 i (y l)) = D (ω, F) i l
    rw [hlog (y l), ← mul_div_assoc, mul_div_cancel_left₀ _ β.2.ne', Real.exp_log (hVpos _ _)]
    exact (normalized_she_boundary_integral_formula (Z ω) β (t j) (ht j) (den F) _ hV).2.2 _ _

/-- H `thm:Busedrift` and KH-E34. The measurable logarithmic inverse on
positive densities recovers the law on the pinned slope state. -/
theorem map_height_density_injective {k : ℕ} (lam : Fin k → ℝ) (β : PositiveTemperature) :
    Function.Injective (Measure.map (fun F : HeightSlopeState lam =>
      PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1))) := by
  let den (F : HeightSlopeState lam) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)
  have hden : Measurable den := height_density_measurable lam β
  -- Logarithmic recovery makes every slope-state event a density preimage.
  have hc : (borel C(ℝ, Fin k → ℝ)).comap den =
      (inferInstance : MeasurableSpace (HeightSlopeState lam)) := by
    apply le_antisymm hden.comap_le
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    apply measurable_iff_comap_le.mp
    let : MeasurableSpace (HeightSlopeState lam) := (borel C(ℝ, Fin k → ℝ)).comap den
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have hm := ((Real.measurable_log.comp ((measurable_pi_apply i).comp
      ((ContinuousMap.measurable_eval x).comp (comap_measurable den)))).div_const β.1)
    convert hm using 1
    funext a
    change a.1 i x = Real.log (Real.exp (β.1 * a.1 i x)) / β.1
    rw [Real.log_exp, mul_div_cancel_left₀ _ β.2.ne']
  intro μ ν hlaw
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet[(borel C(ℝ, Fin k → ℝ)).comap den] A := hc.symm ▸ hA
  obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  rw [← Measure.map_apply hden hE, ← Measure.map_apply hden hE]
  exact congrArg (fun m : Measure C(ℝ, Fin k → ℝ) => m E) hlaw

/-- H `joint_invar` and `thm:SHEinvar`. Apply
`she_horizon_invariant_provider` to the independent horizon and noise,
and recover the stationary pinned height law by the logarithm. -/
theorem height_stationary_of_horizon_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) {k : ℕ} (lam : OrderedDrifts k)
    (S : KpzHeightEvolution Ω lam.1)
    (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2))
    (hS : ∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1)
    (ν : ProbabilityMeasure (HeightSlopeState lam.1))
    (θ : Measure HorizonPath) (hθ : is_kpz_horizon_law β θ)
    (hνden : (ν : Measure (HeightSlopeState lam.1)).map (fun F : HeightSlopeState lam.1 =>
      PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)) =
        θ.map (horizonExpProjection β lam.1)) :
    is_kpz_height_stationary P lam.1 S ν := by
  intro t
  refine ⟨hSm t, ?_⟩
  let R := P.prod (ν : Measure (HeightSlopeState lam.1))
  let flow (p : Ω × HeightSlopeState lam.1) := S p.1 t p.2
  have hflow : Measurable flow := hSm t
  let den (F : HeightSlopeState lam.1) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)
  have hden : Measurable den := height_density_measurable lam.1 β
  -- At zero the measurable evolution is the identity on the initial tuple.
  rcases eq_or_lt_of_le t.2 with ht | ht
  · have ht0 : t = 0 := Subtype.ext ht.symm
    have hEq : den ∘ flow =ᵐ[R] den ∘ Prod.snd := by
      have hm := measurableSet_eq_fun (hden.comp hflow) (hden.comp measurable_snd)
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply (Measure.ae_ae_comm hm).mpr
      refine Eventually.of_forall fun F => (hS F).mono fun ω hω => ?_
      rcases hω t with ⟨_, h⟩ | ⟨hpos, _⟩
      · exact congrArg den (Subtype.ext h)
      · exact (hpos.ne' (congrArg NNReal.toReal ht0)).elim
    have hsnd : MeasurePreserving Prod.snd R (ν : Measure (HeightSlopeState lam.1)) :=
      measurePreserving_snd
    apply map_height_density_injective lam.1 β
    rw [Measure.map_map hden hflow, Measure.map_congr hEq,
      ← Measure.map_map hden measurable_snd, hsnd.map_eq]
  -- At positive time apply Theorem 4.2 on the independent horizon and noise.
  let : IsProbabilityMeasure θ := hθ.1
  let T := P.prod θ
  let K := fun ω => GreensCDRP.sheGreen (Z ω) β.1
  let e := horizonExpProjection β lam.1
  have hK : Measurable K := measurable_green_field Z hZ.1 β.1
  have he : Measurable e := measurable_horizonExpProjection β lam.1
  have hT : MeasurePreserving Prod.snd T θ := measurePreserving_snd
  obtain ⟨A, _, _, PA, hPAprob, hPA, U, hUm, hU, hUlaw⟩ :=
    she_horizon_invariant_provider T β θ hθ Prod.snd measurable_snd hT.map_eq
      (fun f p => W f p.1)
      (GreensCDRP.isWhiteNoise_comp_measurePreserving measurePreserving_fst hW)
      (fun p => Z p.1) (GreensCDRP.isNormalizedGreenField_prod_fst θ hZ)
      (indepFun_prod hK measurable_id).symm t ht k lam
  let : IsProbabilityMeasure PA := hPAprob
  -- The finite horizon prescription gives the same joint density and kernel law
  -- on the height product and on the full subtype used by Theorem 4.2.
  let input (p : Ω × HeightSlopeState lam.1) := (K p.1, den p.2)
  let inputH (p : Ω × HorizonPath) := (K p.1, e p.2)
  have hinput : Measurable input := (hK.comp measurable_fst).prodMk (hden.comp measurable_snd)
  have hinputH : Measurable inputH := (hK.comp measurable_fst).prodMk (he.comp measurable_snd)
  have hin : IdentDistrib input (inputH ∘ (Subtype.val : A → Ω × HorizonPath)) R PA := by
    refine ⟨hinput.aemeasurable, (hinputH.comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [← Measure.map_map hinputH measurable_subtype_coe, hPA]
    change R.map (Prod.map K den) = T.map (Prod.map K e)
    rw [← Measure.map_prod_map P _ hK hden, ← Measure.map_prod_map P θ hK he, hνden]
  -- Compare the two normalized solutions by their guarded Green integrals.
  have hOut : IdentDistrib (den ∘ flow) U R PA := by
    apply PathLaws.identDistrib_continuous_of_fin_eval (hden.comp hflow).aemeasurable
      hUm.aemeasurable
    intro n y
    let eval p := fun j i => normalizedSheFiniteEvaluation (k := k) t ht y p i j
    have heval : Measurable eval := Measurable.of_eval fun j => Measurable.of_eval fun i =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_normalizedSheFiniteEvaluation t ht y))
    have hLeft : eval ∘ input =ᵐ[R] fun p j => (den (flow p)) (y j) := by
      filter_upwards [height_forward_finite_readout P Z hZ.1 β lam.1 S hSm hS ν 1 n
        (fun _ => t) (fun _ => ht) y] with p hp
      funext j i
      exact (congrFun (congrFun (hp (0 : Fin 1)) i) j).symm
    have hRight : eval ∘ inputH ∘ (Subtype.val : A → Ω × HorizonPath) =ᵐ[PA]
        fun p j => U p (y j) := Eventually.of_forall fun p => by
      funext j i
      exact ((normalized_she_boundary_integral_formula (Z p.1.1) β t ht
        (e p.1.2) (U p) (hU p)).2.2 (y j) i).symm
    have hid := hin.comp heval
    exact (IdentDistrib.of_ae_eq hid.aemeasurable_fst hLeft).symm.trans
      (hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd hRight))
  -- Invariance of the exponentiated tuple gives invariance on the slope state.
  apply map_height_density_injective lam.1 β
  rw [Measure.map_map hden hflow, (hOut.trans hUlaw).map_eq]
  exact hνden.symm

private def linearTail (f : C(ℝ, ℝ)) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ |x| →
    |f x - d * x| ≤ (1 / ((m : ℝ) + 1)) * |x|

open AppendixC in
private theorem slope_of_linearTail (f : C(ℝ, ℝ)) (d : ℝ) (h : linearTail f d) :
    height_drift_condition f d := by
  have ha {X : Type} (l : Filter X) (x : X → ℝ) (hx : Tendsto (fun n => |x n|) l atTop)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, |f (x n) - d * x n| / |x n| < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    filter_upwards [hx.eventually (eventually_ge_atTop (N : ℝ)),
      hx.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hn'
    exact ((div_le_iff₀ hn').mpr (hN _ hn)).trans_lt hm
  have hlabs : Tendsto (fun x : NegativeReal => |(x : ℝ)|) negativeInfinity atTop :=
    (tendsto_neg_atBot_atTop.comp (tendsto_comap :
      Tendsto (fun x : NegativeReal => (x : ℝ)) negativeInfinity atBot)).congr'
      (Eventually.of_forall fun x => (abs_of_neg x.2).symm)
  have hrabs : Tendsto (fun x : PositiveReal => |(x : ℝ)|) positiveInfinity atTop :=
    (tendsto_comap : Tendsto (fun x : PositiveReal => (x : ℝ)) positiveInfinity atTop).congr'
      (Eventually.of_forall fun x => (abs_of_pos x.2).symm)
  -- Control both tails by the prescribed linear drift.
  have hL : Tendsto (fun x : NegativeReal => f x / |(x : ℝ)|) negativeInfinity (𝓝 (-d)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha negativeInfinity Subtype.val hlabs ε hε] with x hx
    rw [Real.dist_eq, show f x / |(x : ℝ)| - -d = (f x - d * x) / |(x : ℝ)| by
      rw [abs_of_neg x.2]; field_simp [x.2.ne]; ring, abs_div, abs_abs]
    exact hx
  have hR : Tendsto (fun x : PositiveReal => f x / (x : ℝ)) positiveInfinity (𝓝 d) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha positiveInfinity Subtype.val hrabs ε hε] with x hx
    rw [Real.dist_eq, show f x / (x : ℝ) - d = (f x - d * x) / (x : ℝ) by
      field_simp [x.2.ne'], abs_div]
    exact hx
  refine ⟨fun hd => ⟨?_, hR⟩, fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
  · have he := (hL.eventually (gt_mem_nhds (neg_lt_zero.mpr hd))).mono fun _ hx =>
      EReal.coe_le_coe_iff.mpr hx.le
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt (EReal.coe_lt_coe_iff.mpr hd)
  · rwa [abs_of_neg hd]
  · have he := (hR.eventually (gt_mem_nhds hd)).mono fun _ hx =>
      EReal.coe_le_coe_iff.mpr hx.le
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt
      (EReal.coe_lt_coe_iff.mpr (abs_pos.mpr hd.ne))
  · apply (limsup_le_iff').mpr
    intro y hy
    obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
    have he := ha (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) Subtype.val
      tendsto_comap ε (EReal.coe_lt_coe_iff.mp hε)
    filter_upwards [he] with x hx
    rw [hd, zero_mul, sub_zero] at hx
    apply le_trans _ hεy.le
    exact EReal.coe_le_coe_iff.mpr
      ((div_le_div_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hx.le)

/-- H `eqn:SHE_drift_cond_intro`: lift an almost sure slope tuple measurably. -/
theorem lift_height_slope_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {k : ℕ} (a : Fin k → ℝ)
    (f : Ω → Fin k → PinnedPath) (hfm : Measurable f)
    (hf : ∀ᵐ ω ∂μ, ∀ i, height_drift_condition (f ω i).1 (a i)) :
    ∃ U : Ω → HeightSlopeState a, Measurable U ∧ (fun ω => (U ω).1) =ᵐ[μ] f := by
  classical
  -- A measurable conull subset permits a measurable lift of the original tuple.
  obtain ⟨N, hsub, hNm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hf)
  let E := Nᶜ
  let v (i : Fin k) : PinnedPath := ⟨PathLaws.linearDriftPath (a i), mul_zero _⟩
  have hv (i : Fin k) : height_drift_condition (v i).1 (a i) := by
    apply slope_of_linearTail
    intro j
    refine ⟨0, fun x _ => ?_⟩
    change |a i * x - a i * x| ≤ (1 / ((j : ℝ) + 1)) * |x|
    simp only [sub_self, abs_zero]
    positivity
  let u (ω : Ω) := E.piecewise f (fun _ => v) ω
  have hu (ω : Ω) (i : Fin k) : height_drift_condition (u ω i).1 (a i) := by
    by_cases hω : ω ∈ E
    · rw [show u ω = f ω from Set.piecewise_eq_of_mem E f _ hω]
      exact not_not.mp (fun h => hω (hsub h)) i
    · rw [show u ω = v from Set.piecewise_eq_of_notMem E f _ hω]
      exact hv i
  let U (ω : Ω) : HeightSlopeState a := ⟨u ω, hu ω⟩
  refine ⟨U, (hfm.piecewise hNm.compl measurable_const).subtype_mk, ?_⟩
  have hE : ∀ᵐ ω ∂μ, ω ∈ E := by
    apply mem_ae_iff.mpr
    change μ Eᶜ = 0
    simpa only [E, compl_compl] using hn
  exact hE.mono fun ω h => show u ω = f ω from Set.piecewise_eq_of_mem E f _ h

/-- Brownian coordinates obey the slope condition of H `eqn:SHE_drift_cond_intro`
by `brownian_two_sided_ae_linear_growth_provider`. -/
theorem finite_brownian_heights_ae {k : ℕ} (a : Fin k → ℝ)
    (m : Measure (Fin k → PinnedPath)) [IsProbabilityMeasure m]
    (h : ∀ i, PathLaws.is_two_sided_brownian_with_drift
      (fun Y : Fin k → PinnedPath => (Y i).1) m 1 (a i)) :
    ∀ᵐ Y ∂m, ∀ i, height_drift_condition (Y i).1 (a i) := by
  -- Subtract each drift and apply the simultaneous Brownian growth bound.
  let W (i : Fin k) (Y : Fin k → PinnedPath) := (Y i).1 - PathLaws.linearDriftPath (a i)
  have hW (i : Fin k) : PathLaws.IsTwoSidedBrownianReal (W i) m := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using (h i).2
  have htail := PathLaws.brownian_two_sided_ae_linear_growth_provider m W
    (fun i => (hW i).1) (fun i => (hW i).2.1)
  filter_upwards [htail] with Y hY i
  apply slope_of_linearTail
  intro j
  have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
  obtain ⟨R, hR⟩ := (hY _ hj).1
  obtain ⟨N, hN⟩ := exists_nat_gt (R : ℝ)
  exact ⟨N, fun x hx => hR i x (hN.le.trans hx)⟩

end KPZHorizon

end
