module

public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightEvolution
public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightEvolution
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZHorizon.SHE.StaticInitialDataAdmissibility
public import KPZHorizon.SHE.NormalizedBoundaryReadout
public import KPZHorizon.OCY.ScalingReadouts
public import KPZHorizon.SHE.Final.HeightSlopePreservation
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology NNReal

universe u

namespace KPZHorizon

private theorem measurable_height_density {k : ℕ} (lam : Fin k → ℝ) (β : PositiveTemperature) :
    Measurable (fun F : HeightSlopeState lam =>
      PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  have hFi : Measurable (fun F : HeightSlopeState lam => (F.1 i).1) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact Real.measurable_exp.comp (measurable_const.mul ((ContinuousMap.measurable_eval y).comp hFi))
set_option linter.unusedVariables false in
/-- The measurable shared-noise evolution in H `joint_invar` and
`thm:Busedrift`, assuming `height_slope_preservation` and
`exp_height_static_class` from KH-PROVE-FINAL-HEIGHT-SLOPES, and using
the universal SHE solution event `she_solution_from_data_exists_general`. -/
theorem exists_kpz_height_slope_evolution_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
    (ZΩ : GreensCDRP.NormalizedGreenField Ω)
    (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (h_exp_height_static_class : ∀ (β : PositiveTemperature) (lam : ℝ)
      (F : C(ℝ, ℝ)) (hF : height_drift_condition F lam),
      (fun x => (⟨Real.exp (β.1 * F x), Real.exp_pos _⟩ : AppendixC.PositiveReal)) ∈
        sheStaticInitialDataClass (β.1 * lam))
    (h_height_slope_preservation : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
      (ZΩ : GreensCDRP.NormalizedGreenField Ω)
      (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
      (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ),
      ∀ᵐ ω ∂μ, ∀ (F : HeightSlopeState lam) (t : ℝ≥0) (U : Fin k → PinnedPath),
        is_kpz_height_evolution (ZΩ ω) β F.1 t U →
          ∀ i, height_drift_condition (U i).1 (lam i)) :
    ∃ S : KpzHeightEvolution Ω lam,
      (∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
        is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1) := by
  classical
  -- The solution and slope-preservation events hold for all initial data.
  have hsol := GreensCDRP.she_solution_from_data_exists_general μ WΩ hWΩ ZΩ hZΩ
  have hslope := @h_height_slope_preservation Ω inferInstance μ inferInstance
    WΩ hWΩ ZΩ hZΩ β k lam
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp (hsol.and hslope))
  let E := Nᶜ
  let D : Set (Ω × HeightSlopeState lam) := {p | p.1 ∈ E}
  have hDm : MeasurableSet D := measurable_fst hNm.compl
  have hgood (p : D) := not_not.mp (fun hn => p.2 (hsub hn))
  have hdata (F : HeightSlopeState lam) (i : Fin k) :
      GreensCDRP.she_initial_data (fun x => Real.exp (β.1 * F.1 i x)) :=
    she_initial_data_of_mem_static_initial_data_class (h_exp_height_static_class β _ _ (F.2 i))
  have hfixed (t : ℝ≥0) : ∃ T : Ω × HeightSlopeState lam → HeightSlopeState lam,
      Measurable T ∧ ∀ p : D, is_kpz_height_evolution (ZΩ p.1.1) β p.1.2.1 t (T p.1).1 := by
    by_cases hz : t = 0
    · exact ⟨Prod.snd, measurable_snd, fun _ => Or.inl ⟨hz, rfl⟩⟩
    have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
    -- Restrict the universal SHE solution to the positive time t and normalize it.
    let f (p : D) := PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (p.1.2.1 i).1)
    have hex (p : D) (i : Fin k) :=
      ((hgood p).1 (fun x => f p x i) (hdata p.1.2 i) β.1 β.2 0).exists
    let Y (p : D) (i : Fin k) := Classical.choose (hex p i)
    let A (p : D) : C(ℝ, Fin k → ℝ) :=
      ⟨fun y i => Y p i (⟨t, ht⟩, y),
        continuous_pi fun i => (Y p i).continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hA (p : D) (i : Fin k) (y : ℝ) :
        GreensCDRP.she_solution_value (ZΩ p.1.1) β.1 0 t y ht (fun x => f p x i) (A p y i) :=
      Classical.choose_spec (hex p i) (⟨t, ht⟩, y)
    have hApos (p : D) (y : ℝ) (i : Fin k) : 0 < A p y i := (hA p i y).2.2.2.2.1
    let V (p : D) : C(ℝ, Fin k → ℝ) :=
      ⟨fun y i => A p y i / A p 0 i, continuous_pi fun i =>
        ((continuous_apply i).comp (A p).continuous).div_const _⟩
    have hV (p : D) : is_normalized_she_boundary (ZΩ p.1.1) β t ht (f p) (V p) :=
      ⟨A p, hA p, hApos p 0, fun _ _ => rfl⟩
    have hVp (p : D) (y : ℝ) (i : Fin k) : 0 < V p y i :=
      div_pos (hApos p y i) (hApos p 0 i)
    -- The measurable finite evaluation operator gives measurability of the whole normalized profile.
    let _ : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
      (isOpen_lt (continuous_fst : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.1))
        continuous_snd.snd.fst).locallyCompactSpace
    have hgreen : Measurable (fun p : D => GreensCDRP.sheGreen (ZΩ p.1.1) β.1) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact (measurable_she_green_readout ZΩ hZΩ.1 β.1).comp
        (f := fun p : D => (q, p.1.1))
        (measurable_const.prodMk (measurable_fst.comp measurable_subtype_coe))
    have hfm : Measurable f := (measurable_height_density lam β).comp
      (measurable_snd.comp measurable_subtype_coe)
    have hVm : Measurable V := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro y
      apply Measurable.of_eval
      intro i
      let e := normalizedSheFiniteEvaluation (k := k) t ht (fun _ : Fin 1 => y)
      have he := ((measurable_pi_apply (0 : Fin 1)).comp
        ((measurable_pi_apply i).comp (measurable_normalizedSheFiniteEvaluation
          (k := k) t ht (fun _ : Fin 1 => y)))).comp (hgreen.prodMk hfm)
      have heq : (fun p : D => V p y i) =
          (fun p : D => e (GreensCDRP.sheGreen (ZΩ p.1.1) β.1, f p) i 0) := by
        funext p
        exact (normalized_she_boundary_integral_formula (ZΩ p.1.1) β t ht (f p) _ (hV p)).2.2 y i
      rw [heq]
      exact he
    -- The pinned logarithm lies in the prescribed slope state on the same event.
    let H (p : D) (i : Fin k) : PinnedPath :=
      ⟨⟨fun y => Real.log (V p y i) / β.1,
        (((continuous_apply i).comp (V p).continuous).log
          (fun y => (hVp p y i).ne')).div_const _⟩, by
        change Real.log (A p 0 i / A p 0 i) / β.1 = 0
        rw [div_self (hApos p 0 i).ne', Real.log_one, zero_div]⟩
    have hH (p : D) : is_kpz_height_evolution (ZΩ p.1.1) β p.1.2.1 t (H p) :=
      Or.inr ⟨ht, V p, hV p, hVp p, fun _ _ => rfl⟩
    let J (p : D) : HeightSlopeState lam := ⟨H p, (hgood p).2 _ _ _ (hH p)⟩
    have hJ : Measurable J := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro i
      apply Measurable.subtype_mk
      apply ContinuousMap.measurable_iff_eval.mpr
      intro y
      exact (Real.measurable_log.comp ((measurable_pi_apply i).comp
        ((ContinuousMap.measurable_eval y).comp hVm))).div_const _
    obtain ⟨T, hT, hText⟩ :=
      (MeasurableEmbedding.subtype_coe hDm).exists_measurable_extend hJ (fun p => ⟨p.2⟩)
    refine ⟨T, hT, fun p => ?_⟩
    have hTp : T p.1 = J p := congrFun hText p
    rw [hTp]
    exact hH p
  choose T hTm hT using hfixed
  refine ⟨fun ω t F => T t (ω, F), hTm, fun F => ?_⟩
  have hE : ∀ᵐ ω ∂μ, ω ∈ E := by
    change E ∈ ae μ
    rw [mem_ae_iff, show Eᶜ = N from compl_compl N]
    exact hN
  exact hE.mono fun ω hω t => hT t ⟨(ω, F), hω⟩

/-- The measurable shared-noise evolution in H `joint_invar` and
`thm:Busedrift`, using the established height slope preservation and
exponential static-class results. -/
theorem exists_kpz_height_slope_evolution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
    (ZΩ : GreensCDRP.NormalizedGreenField Ω)
    (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ) :
    ∃ S : KpzHeightEvolution Ω lam,
      (∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
        is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1) := by
  exact exists_kpz_height_slope_evolution_of_deps μ WΩ hWΩ ZΩ hZΩ β k lam
    exp_height_static_class height_slope_preservation

end KPZHorizon

end
