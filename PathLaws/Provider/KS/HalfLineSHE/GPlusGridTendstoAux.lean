module

public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeEvent
public import PathLaws.Frozen.KS.HalfLineGrid.BridgeGridNonnegative
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridEqBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set Topology

private lemma eventually_ioi_coe_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : Set.Ioi (0 : ℝ) in
      Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0),
      (ε : ℝ) < δ := by
  refine Filter.mem_comap.mpr ⟨Set.Iio δ, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  · intro ε hε
    exact hε

private lemma exists_int_grid_point (a : ℝ) {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    ∃ k : ℤ, a < (k : ℝ) * ε ∧ (k : ℝ) * ε < a + r := by
  -- The first integer strictly above a/ε gives a grid point at most ε beyond a.
  let q : ℝ := a / ε
  let k : ℤ := ⌊q⌋ + 1
  have hqε : q * ε = a := by
    dsimp [q]
    field_simp [ne_of_gt hε]
  have hk_lower : q < (k : ℝ) := by
    have hk : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
    simpa only [k, Int.cast_add, Int.cast_one] using hk
  have hk_upper : (k : ℝ) ≤ q + 1 := by
    have hk : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
    simp only [k, Int.cast_add, Int.cast_one]
    linarith
  refine ⟨k, ?_, ?_⟩
  · have hm := mul_lt_mul_of_pos_right hk_lower hε
    rw [hqε] at hm
    exact hm
  · have hm := mul_le_mul_of_nonneg_right hk_upper hε.le
    rw [add_mul, hqε, one_mul] at hm
    linarith

private theorem bridge_grid_indicator_tendsto (s t : ℝ) (hst : s < t)
    (Y : C(Set.Icc s t, ℝ)) :
    Filter.Tendsto
      (fun ε : Set.Ioi (0 : ℝ) =>
        (bridgeGridNonnegative ε s ⟨t, hst⟩).indicator
          (fun _ => (1 : ℝ)) Y)
      (Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0))
      (𝓝 ((bridgeNonnegativeEvent s t).indicator (fun _ => (1 : ℝ)) Y)) := by
  classical
  by_cases h : Y ∈ bridgeNonnegativeEvent s t
  · -- A nonnegative path passes every interior grid test.
    have h' := h
    simp only [bridgeNonnegativeEvent, Set.mem_ofPred_eq] at h'
    have hgrid : ∀ ε : Set.Ioi (0 : ℝ),
        Y ∈ bridgeGridNonnegative ε s ⟨t, hst⟩ := by
      intro ε n hn _
      exact h' (⟨(n : ℝ), hn⟩ : Set.Ioo s t)
    have hfun :
        (fun ε : Set.Ioi (0 : ℝ) =>
          (bridgeGridNonnegative ε s ⟨t, hst⟩).indicator
            (fun _ => (1 : ℝ)) Y) =
        (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ)) := by
      funext ε
      simp only [Set.indicator_of_mem (hgrid ε)]
    rw [hfun, Set.indicator_of_mem h]
    exact tendsto_const_nhds
  · -- A negative value gives an open interval of negative values inside (s, t).
    have h' := h
    simp only [bridgeNonnegativeEvent, Set.mem_ofPred_eq] at h'
    push Not at h'
    rcases h' with ⟨w, hwneg⟩
    let x : Set.Icc s t :=
      ⟨(w : ℝ), w.property.1.le, w.property.2.le⟩
    have hxs : s < (x : ℝ) := w.property.1
    have hxt : (x : ℝ) < t := w.property.2
    have hxneg : Y x < 0 := by
      exact hwneg
    have hc : ContinuousAt (fun u : Set.Icc s t => Y u) x :=
      Y.continuous.continuousAt
    have hnhd :
        (fun u : Set.Icc s t => Y u) ⁻¹' Set.Iio (0 : ℝ) ∈ 𝓝 x :=
      hc (Iio_mem_nhds hxneg)
    rcases Metric.mem_nhds_iff.mp hnhd with ⟨δ, hδ, hball⟩
    let rad : ℝ := min δ ((x : ℝ) - s)
    have hr : 0 < rad := by
      dsimp [rad]
      exact lt_min hδ (sub_pos.mpr hxs)
    have hrδ : rad ≤ δ := by
      dsimp [rad]
      exact min_le_left _ _
    have hrx : rad ≤ (x : ℝ) - s := by
      dsimp [rad]
      exact min_le_right _ _
    have ha_s : s ≤ (x : ℝ) - rad := by
      linarith
    -- Every mesh finer than this interval's length tests a negative value.
    have hgrid :
        ∀ᶠ ε : Set.Ioi (0 : ℝ) in
          Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] 0),
          Y ∉ bridgeGridNonnegative ε s ⟨t, hst⟩ := by
      filter_upwards [eventually_ioi_coe_lt hr] with ε hε
      intro hmem
      obtain ⟨k, hka, hkx⟩ :=
        exists_int_grid_point ((x : ℝ) - rad) ε.property hε
      let z : ℝ := (k : ℝ) * (ε : ℝ)
      have hza : (x : ℝ) - rad < z := hka
      have hzx : z < (x : ℝ) := by
        dsimp [z]
        linarith [hkx]
      have hzs : s < z := lt_of_le_of_lt ha_s hza
      have hzt : z < t := hzx.trans hxt
      let u : Set.Icc s t := ⟨z, hzs.le, hzt.le⟩
      have hdist : dist u x < δ := by
        have hdist_r : dist u x < rad := by
          change dist z (x : ℝ) < rad
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzx)]
          linarith [hza]
        exact hdist_r.trans_le hrδ
      have hun : Y u < 0 := hball hdist
      have hunn : 0 ≤ Y u := by
        refine hmem u ⟨hzs, hzt⟩ ⟨k, ?_⟩
        rfl
      exact (not_le_of_gt hun) hunn
    have hzero :
        (bridgeNonnegativeEvent s t).indicator (fun _ => (1 : ℝ)) Y = 0 := by
      simp [Set.indicator, h]
    rw [hzero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgrid] with ε hε
    simp [Set.indicator, hε]

private theorem measurableSet_bridgeNonnegativeEvent (s t : ℝ) :
    MeasurableSet (bridgeNonnegativeEvent s t) := by
  -- The event is an intersection of closed coordinate constraints.
  have hevent : bridgeNonnegativeEvent s t =
      ⋂ r : Ioo s t, {Y : C(Icc s t, ℝ) | 0 ≤ Y ⟨r, r.property.1.le, r.property.2.le⟩} := by
    ext Y
    simp only [bridgeNonnegativeEvent, mem_ofPred_eq, mem_iInter]
  rw [hevent]
  exact (isClosed_iInter fun r : Ioo s t =>
    isClosed_le continuous_const
      (continuous_eval_const (⟨r, r.property.1.le, r.property.2.le⟩ : Icc s t))).measurableSet

/-- The survival probabilities of the interior grids converge to the bridge
survival probability on the open time interval, as in Dunlap–Sørensen
`eq:Gepslimit`. The grid events are measurable by `GPlusGrid_eq_bridge`. -/
theorem bridge_grid_probability_tendsto (t x s y : ℝ) (hst : s < t) :
    Tendsto (fun ε : Ioi (0 : ℝ) =>
      (bridgeLaw t x s y hst).toMeasure.real (bridgeGridNonnegative ε s ⟨t, hst⟩))
      (Filter.comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0))
      (𝓝 ((bridgeLaw t x s y hst).toMeasure.real (bridgeNonnegativeEvent s t))) := by
  let μ := (bridgeLaw t x s y hst).toMeasure
  let l := Filter.comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)
  let F (ε : Ioi (0 : ℝ)) : C(Icc s t, ℝ) → ℝ :=
    (bridgeGridNonnegative ε s ⟨t, hst⟩).indicator 1
  let f : C(Icc s t, ℝ) → ℝ := (bridgeNonnegativeEvent s t).indicator 1
  have hGrid (ε : Ioi (0 : ℝ)) : MeasurableSet (bridgeGridNonnegative ε s ⟨t, hst⟩) :=
    (GPlusGrid_eq_bridge ε t x s y hst).1
  have hSurvival : MeasurableSet (bridgeNonnegativeEvent s t) :=
    measurableSet_bridgeNonnegativeEvent s t
  -- The indicators are bounded by the integrable constant one under the bridge law.
  have hMeas : ∀ᶠ ε in l, AEStronglyMeasurable (F ε) μ :=
    Eventually.of_forall fun ε => (measurable_const.indicator (hGrid ε)).aestronglyMeasurable
  have hBound : ∀ᶠ ε in l, ∀ᵐ Y ∂μ, ‖F ε Y‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun ε => ae_of_all μ fun Y => by
      by_cases hY : Y ∈ bridgeGridNonnegative ε s ⟨t, hst⟩
      · simp [F, indicator_of_mem hY]
      · simp [F, indicator_of_notMem hY]
  have hOne : Integrable (fun _ : C(Icc s t, ℝ) => (1 : ℝ)) μ := integrable_const 1
  have hLim : ∀ᵐ Y ∂μ, Tendsto (fun ε => F ε Y) l (𝓝 (f Y)) :=
    ae_of_all μ (bridge_grid_indicator_tendsto s t hst)
  -- Bounded convergence applies to the mesh filter, and the integrals are event masses.
  have hIntegral : Tendsto (fun ε => ∫ Y, F ε Y ∂μ) l (𝓝 (∫ Y, f Y ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => 1) hMeas hBound hOne hLim
  simpa only [F, f, integral_indicator_one (hGrid _), integral_indicator_one hSurvival]
    using hIntegral

end PathLaws.KS

end
