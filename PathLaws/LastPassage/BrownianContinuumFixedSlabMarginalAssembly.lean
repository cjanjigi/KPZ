module

public import PathLaws.LastPassage.BrownianContinuumFixedSlabLimit
public import PathLaws.LastPassage.BrownianContinuumLimitSpatialStationarity
public import PathLaws.LastPassage.ContinuumFiniteMetricReconstruction
public import PathLaws.LastPassage.BrownianUnitSheetSlabWeakTransfer
public import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

private theorem exists_literal_fixed_slab_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    {m : ℕ} (p : Fin m → ℝ × ℝ) (t s : ℝ) (hts : t < s) :
    ∃ Z : ℕ → Ω → Fin m → ℝ,
      (∀ n, AEMeasurable (Z n) μ) ∧
      (∀ (n : ℕ) (hn : 1 ≤ (n : ℝ))
        (hd : 0 ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋)
        (ho : ∀ i, t + 2 * (p i).1 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
          s + 2 * (p i).2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω) (i : Fin m),
        Z n ω i = brownianPublicContinuumReadout W n (p i).1 (p i).2 t s
          hn hts (by omega) (ho i) ω) ∧
      ∀ᶠ n : ℕ in atTop,
        μ.map (Z n) = μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
          brownianFiniteContinuumEvaluation W
            (fun i => continuumMetricPoint (p i).1 (p i).2 t s hts) n ω) := by
  classical
  let q : Fin m → X := fun i => continuumMetricPoint (p i).1 (p i).2 t s hts
  -- Use the literal readout at every guarded index, and zero elsewhere.
  let Z : ℕ → Ω → Fin m → ℝ := fun n ω i =>
    if h : (1 : ℝ) ≤ n ∧ 0 ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ ∧
      ∀ i, t + 2 * (p i).1 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        s + 2 * (p i).2 * (n : ℝ) ^ (-(1 : ℝ) / 3) then
      brownianPublicContinuumReadout W n (p i).1 (p i).2 t s h.1 hts (by omega) (h.2.2 i) ω
    else 0
  -- The row array is almost everywhere measurable, so each readout is too.
  have hZ : ∀ n, AEMeasurable (Z n) μ := by
    intro n
    apply AEMeasurable.of_eval
    intro i
    dsimp only [Z]
    split
    next h =>
      have hm := measurable_continuumReadout_rows n (p i).1 (p i).2 t s h.1 hts
        (by omega) (h.2.2 i)
      have hw : AEMeasurable (fun ω j => W j ω) μ :=
        AEMeasurable.of_eval fun j => (hW j).aemeasurable_and_zero_provider.1
      change AEMeasurable ((fun v : ℤ → C(ℝ, ℝ) =>
        brownianPublicContinuumReadout (fun j (_ : Unit) => v j) n (p i).1 (p i).2
          t s h.1 hts (by omega) (h.2.2 i) ()) ∘ (fun ω j => W j ω)) μ
      exact hm.comp_aemeasurable hw
    next _ => exact aemeasurable_const
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro n hn hd ho ω i
    dsimp only [Z]
    split
    · rfl
    · rename_i h; exact (h ⟨hn, hd, ho⟩).elim
  · -- A separate positive gap covers even the empty family of test points.
    filter_upwards [finiteContinuumEvaluation_eventually_guards q,
      brownian_fixed_slab_rows_eventually_pos t s hts] with n hg hd
    have ho : ∀ i, t + 2 * (p i).1 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        s + 2 * (p i).2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      intro i
      simpa [q, continuumMetricPoint] using (hg.2 i).2.2
    have he : (fun ω => Z n ω) = fun ω => brownianFiniteContinuumEvaluation W q n ω := by
      funext ω i
      rw [show Z n ω i = brownianPublicContinuumReadout W n (p i).1 (p i).2 t s
        hg.1 hts (by omega) (ho i) ω by
          dsimp only [Z]
          split
          · rfl
          · rename_i h; exact (h ⟨hg.1, by omega, ho⟩).elim]
      symm
      simpa [q, continuumMetricPoint] using
        brownianFiniteContinuumEvaluation_eq_readout W q n i (hg.2 i).1 hg.1
          (hg.2 i).2.1 (hg.2 i).2.2 ω
    -- Completion does not change the pushforward of this almost everywhere measurable vector.
    have hc : μ.completion.map (fun ω : NullMeasurableSpace Ω μ => Z n ω) = μ.map (Z n) := by
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply (hZ n).nullMeasurable hA, Measure.map_apply_of_aemeasurable (hZ n) hA]
      rfl
    rw [← hc]
    congr 1

local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4)) (continuous_apply (3 : Fin 4))).isLocallyClosed.locallyCompactSpace

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The conditional fixed-slab law follows from the literal preliminary field
limit and `brownian_fixed_slab_marginal_limit` (DOV §11). -/
theorem brownian_limit_fixed_slab_marginal_of_preliminary_tendsto
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    (hind : iIndepFun W μ) (V : Ω' → C(ℝ × ℝ, ℝ))
    (hpre : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => W (-(i.val : ℤ)) ω))
      atTop V (fun _ => μ) ν)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) =>
          brownianFiniteContinuumEvaluation W q (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (q j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ (t s : ℝ) (hts : t < s),
      let e : C(ℝ × ℝ, X) :=
        ⟨fun p => continuumMetricPoint p.1 p.2 t s hts, by
          unfold continuumMetricPoint
          apply Continuous.subtype_mk
          apply continuous_pi
          intro j
          fin_cases j <;> simp <;> fun_prop⟩
      let a : C(ℝ × ℝ, ℝ × ℝ) :=
        ⟨fun p => (p.1 * (s - t) ^ (-(2 : ℝ) / 3),
          p.2 * (s - t) ^ (-(2 : ℝ) / 3)), by fun_prop⟩
      P.toMeasure.map (fun g => g.comp e) =
        ν.map (fun ω => (s - t) ^ ((1 : ℝ) / 3) • (V ω).comp a) := by
  intro t s hts e a
  -- Transfer preliminary convergence to literal unit-slab readouts.
  have hu := brownianUnitSlabField_weak_transfer μ ν W V hpre
  have hA : AEMeasurable (fun g : C(X, ℝ) => g.comp e) P.toMeasure :=
    (ContinuousMap.continuous_precomp e).measurable.aemeasurable
  have hB : AEMeasurable (fun ω => (s - t) ^ ((1 : ℝ) / 3) • (V ω).comp a) ν := by
    apply aemeasurable_continuousMap_of_eval
    intro x
    exact (aemeasurable_const.mul ((continuous_eval_const (a x)).measurable.comp_aemeasurable
      hpre.aemeasurable_limit))
  -- Continuous fields are determined by their finite evaluation laws.
  apply (identDistrib_continuous_of_fin_eval hA hB ?_).map_eq
  intro m p
  obtain ⟨Z, hZ, hread, hlaw⟩ := exists_literal_fixed_slab_test μ W hW p t s hts
  -- Apply the fixed-slab scaling limit to the same literal finite vector.
  have hz := brownian_fixed_slab_marginal_limit μ ν W hW hind
    (brownianUnitSlabField W) V hu.1 hu.2 (fun i => (p i).1) (fun i => (p i).2)
    t s hts Z hZ hread
  let q : Fin m → X := fun i => e (p i)
  -- Pull both laws back along the original subsequence and compare their limits.
  have hc : TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
      atTop (fun ω i => (s - t) ^ ((1 : ℝ) / 3) *
        V ω ((p i).1 * (s - t) ^ (-(2 : ℝ) / 3),
          (p i).2 * (s - t) ^ (-(2 : ℝ) / 3))) (fun _ => μ.completion) ν := by
    refine ⟨(hlim m q).forall_aemeasurable, hz.aemeasurable_limit, ?_⟩
    apply (hz.tendsto.comp hφ.tendsto_atTop).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hlaw] with n hn
    apply Subtype.ext
    exact hn
  refine ⟨(Measurable.of_eval fun i => (continuous_eval_const (e (p i))).measurable).aemeasurable,
    AEMeasurable.of_eval (fun i => (continuous_eval_const (p i)).measurable.comp_aemeasurable hB), ?_⟩
  exact tendstoInDistribution_unique _ (hlim m q) hc

end PathLaws.DL
