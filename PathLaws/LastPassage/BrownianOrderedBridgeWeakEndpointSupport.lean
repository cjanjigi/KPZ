module

public import PathLaws.Convergence.CompactHolderTightness
public import PathLaws.LastPassage.AiryBridgeRepresentationLaw
public import PathLaws.LastPassage.BrownianOrderedBridgeCentralMixture
public import PathLaws.LastPassage.DVConditionedIncrementSuffix
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Logarithmic compactness and comparison for strictly pinned bridges. -/

@[expose] public section

namespace PathLaws.DL

open Set
open scoped ENNReal NNReal

/-- The logarithmic modulus in `dv_varianceTwo_bridge_log_modulus` is bounded on
finite time intervals and vanishes uniformly at zero, as required by
`isTightMeasureSet_of_modulus_tails`. -/
theorem bridge_log_modulus_compact_bounds (T : ℝ≥0) :
    (∃ B : ℝ, ∀ u v : Icc (0 : ℝ) (T : ℝ),
      Real.sqrt (dist u v * Real.log (2 * T) - dist u v * Real.log (dist u v)) +
        dist u v ≤ B) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : Icc (0 : ℝ) (T : ℝ), dist u v < δ →
        Real.sqrt (dist u v * Real.log (2 * T) - dist u v * Real.log (dist u v)) +
          dist u v < ε) := by
  let φ : ℝ → ℝ := fun h => Real.sqrt (h * Real.log (2 * T) - h * Real.log h) + h
  have hc : Continuous φ :=
    (Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).sub
      Real.continuous_mul_log)).add continuous_id
  have hz : φ 0 = 0 := by simp [φ]
  constructor
  · -- Distances in the compact time interval form a bounded compact image.
    obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) (T : ℝ) × Icc (0 : ℝ) (T : ℝ)))).bddAbove_image
      (hc.comp (continuous_fst.dist continuous_snd)).continuousOn
    refine ⟨B, fun u v => ?_⟩
    exact hB (mem_image_of_mem _ (mem_univ (u, v)))
  · -- Continuity at zero makes the modulus uniformly small for short increments.
    intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun u v huv => ?_⟩
    have h := hδprop (x := dist u v) (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using huv)
    rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [φ]; positivity)] at h
    exact h

/-- For positive increments, the continuous modulus has the logarithmic factor
appearing in `dv_varianceTwo_bridge_log_modulus`. -/
theorem bridge_log_modulus_eq (T h : ℝ) (hT : 0 < T) (hh : 0 < h) :
    Real.sqrt (h * Real.log (2 * T) - h * Real.log h) =
      Real.sqrt (h * Real.log (2 * T / h)) := by
  rw [Real.log_div (by positivity : 2 * T ≠ 0) (ne_of_gt hh)]
  congr 1
  ring

/-- The centered increment bound in `dv_varianceTwo_bridge_log_modulus` gives
a modulus for the physical row at all time pairs when its chord pins are bounded. -/
theorem bridge_log_modulus_of_centered {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (f : C(Icc (0 : ℝ) (T : ℝ), ℝ)) {x y B m : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hm : 0 ≤ m)
    (hcentered : ∀ u v : Icc (0 : ℝ) (T : ℝ), (u : ℝ) < v →
      |f v - f u - (y - x) * ((v : ℝ) - u) / T| ≤
        m * Real.sqrt (((v : ℝ) - u) * Real.log (2 * T / ((v : ℝ) - u)))) :
    ∀ u v : Icc (0 : ℝ) (T : ℝ),
      dist (f u) (f v) ≤ (m + 2 * B / T) *
        (Real.sqrt (dist u v * Real.log (2 * T) - dist u v * Real.log (dist u v)) +
          dist u v) := by
  -- Bounded pins give a bound on the absolute slope of the chord.
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  have hslope : |y - x| / T ≤ 2 * B / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    calc
      |y - x| ≤ |y| + |x| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le y 0 x
      _ ≤ B + B := add_le_add hy hx
      _ = 2 * B := (two_mul B).symm
  have hpositive (u v : Icc (0 : ℝ) (T : ℝ)) (huv : (u : ℝ) < v) :
      |f v - f u| ≤ (m + 2 * B / T) *
        (Real.sqrt (dist v u * Real.log (2 * T) - dist v u * Real.log (dist v u)) +
          dist v u) := by
    let h : ℝ := (v : ℝ) - u
    have hh : 0 < h := sub_pos.mpr huv
    have hdist : dist v u = h := abs_of_pos hh
    let s := Real.sqrt (h * Real.log (2 * T) - h * Real.log h)
    have hcenter : |f v - f u - (y - x) * h / T| ≤ m * s := by
      rw [show s = Real.sqrt (h * Real.log (2 * T / h)) from
        bridge_log_modulus_eq T h hT hh]
      exact hcentered u v huv
    have hchord : |(y - x) * h / T| ≤ (2 * B / T) * h := by
      rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hT, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hslope hh.le
    -- Split the increment into the centered part and the affine part.
    rw [hdist]
    calc
      |f v - f u| ≤ |f v - f u - (y - x) * h / T| + |(y - x) * h / T| := by
        simpa only [sub_zero] using abs_sub_le (f v - f u) ((y - x) * h / T) 0
      _ ≤ m * s + (2 * B / T) * h := add_le_add hcenter hchord
      _ ≤ (m + 2 * B / T) * (s + h) := by
        have hs : 0 ≤ s := Real.sqrt_nonneg _
        have ha : 0 ≤ 2 * B / (T : ℝ) := by positivity
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) hs)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm) hh.le)
  -- Reverse the time order by symmetry, and use the zero increment at equality.
  intro u v
  rw [Real.dist_eq]
  rcases lt_trichotomy (u : ℝ) (v : ℝ) with huv | huv | hvu
  · rw [abs_sub_comm, dist_comm u v]
    exact hpositive u v huv
  · have heq : u = v := Subtype.ext huv
    subst v
    simp
  · exact hpositive v u hvu

open MeasureTheory ProbabilityTheory BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeRepresentationLaw

private abbrev BridgeRows (n : ℕ) (T : ℝ) :=
  Fin n → C(Icc (0 : ℝ) T, ℝ)

private theorem map_orderedBrownianBridgeKernel_add_path {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y a b : Fin n → ℝ) (hy : StrictMono y) (hb : StrictMono b)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hprod : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map (fun X i => X i + g) =
      Measure.pi (fun i => (brownianBridgeLaw hT (a i) (b i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
        (fun X i => X i + g) = orderedBrownianBridgeKernel T hT a ⟨b, hb⟩ := by
  apply map_ordered_transport T hT x y a b hy hb
  · fun_prop
  · intro X
    simp only [ContinuousMap.add_apply, StrictMono, add_lt_add_iff_right]
  · exact hprod

private theorem map_orderedBrownianBridgeKernel_add_const {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hy : StrictMono y) (c : ℝ) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
        (fun X i => X i + ContinuousMap.const _ c) =
      orderedBrownianBridgeKernel T hT (fun i => x i + c)
        ⟨fun i => y i + c, fun _ _ hij => add_lt_add_left (hy hij) c⟩ :=
  map_orderedBrownianBridgeKernel_add_path T hT x y _ _ hy _ _
    (map_brownianBridge_product_add_const hT x y (fun _ => c))

/-- Adding the common affine chord changes both pin vectors by its endpoint
values. This carries the affine bridge construction `brownianBridgePath`
through ordered conditioning for the coalesced specialization of
Dauvergne–Virág, Definition 2.2 and equation (2). -/
theorem map_orderedBrownianBridgeKernel_add_common_chord {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hy : StrictMono y) (a b : ℝ) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X i => X i + brownianBridgePath hT a b (ContinuousMap.const _ 0)) =
    orderedBrownianBridgeKernel T hT (fun i => x i + a)
      ⟨fun i => y i + b, fun _ _ hij => add_lt_add_left (hy hij) b⟩ := by
  have hchord : brownianBridgePath hT a b (ContinuousMap.const _ 0) = pinChord T a b := by
    ext u
    change (0 : ℝ) - ((u : ℝ) - 0) / ((T : ℝ) - 0) * 0 + a +
      ((u : ℝ) - 0) / ((T : ℝ) - 0) * (b - a) = a + (u : ℝ) / T * (b - a)
    ring
  rw [hchord]
  exact map_ordered_add_chord T hT x y hy a b

/-- Common constant translation of a variance-two ordered bridge shifts both pin
vectors by the same constant. This is the translation step in the limiting
convention of Dauvergne–Virág, Definition 2.2, using
`map_brownianBridge_product_add_const` and `varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel`. -/
theorem map_varianceTwoBridgeLaw_add_const {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : {z : Fin n → ℝ // StrictMono z}) (c : ℝ) :
    (varianceTwoBridgeLaw T hT x y).map (fun X i => X i + ContinuousMap.const _ c) =
      varianceTwoBridgeLaw T hT
        ⟨fun i => x.1 i + c, fun _ _ hij => add_lt_add_left (x.2 hij) c⟩
        ⟨fun i => y.1 i + c, fun _ _ hij => add_lt_add_left (y.2 hij) c⟩ := by
  let s := Real.sqrt 2
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  let S : BridgeRows n T → BridgeRows n T := fun X i => s • X i
  let R (a : ℝ) : BridgeRows n T → BridgeRows n T :=
    fun X i => X i + ContinuousMap.const _ a
  have hS : Measurable S := by dsimp [S]; fun_prop
  have hR (a : ℝ) : Measurable (R a) := by dsimp [R]; fun_prop
  -- Translate at variance one by the divided shift, then multiply all paths back.
  rw [varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel,
    varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel]
  change ((orderedBrownianBridgeKernel T hT _ _).map S).map (R c) = _
  have hshift := map_orderedBrownianBridgeKernel_add_const T hT
    (fun i => x.1 i / s) (fun i => y.1 i / s)
    (fun _ _ hij => div_lt_div_of_pos_right (y.2 hij) (Real.sqrt_pos.2 (by norm_num))) (c / s)
  simp only [add_div]
  rw [← hshift, Measure.map_map (hR c) hS, Measure.map_map hS (hR (c / s))]
  congr 1
  funext X i
  ext u
  change s * X i u + c = s * (X i u + c / s)
  rw [mul_add, mul_div_cancel₀ _ hs]

private theorem bridgeUnitTime_inverseBridgeClock (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) :
    bridgeUnitTime hT (inverseBridgeClock T hT u) = u := by
  apply Subtype.ext
  simp only [bridgeUnitTime, inverseBridgeClock, ContinuousMap.coe_mk, iccHomeoI_apply_coe]
  simp only [zero_add, sub_zero, mul_div_cancel₀ _ hT.ne']

/-- Ordered strict pins give pointwise ordered variance-two physical bridges.
This transports `brownian_avoiding_bridge_ordered_coupling_no_wall` using
`map_orderedBrownianBridgeKernel_unitClock` and
`varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel` (Dauvergne–Virág,
Lemma 2.5 and its tied-pin limit convention). -/
theorem exists_varianceTwoBridgeLaw_ordered_coupling {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y a b : {z : Fin (n + 1) → ℝ // StrictMono z})
    (hx : x.1 ≤ a.1) (hy : y.1 ≤ b.1) :
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ))),
      (Q.map Prod.fst : Measure _) = varianceTwoBridgeLaw T hT x y ∧
      (Q.map Prod.snd : Measure _) = varianceTwoBridgeLaw T hT a b ∧
      (Q : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) ×
        (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let pins (p : {z : Fin (n + 1) → ℝ // StrictMono z}) :
      {z : Fin (n + 1) → ℝ // StrictMono z} :=
    ⟨fun i => p.1 i / s, fun _ _ hij => div_lt_div_of_pos_right (p.2 hij) hs⟩
  -- Couple at the normalized clock and variance one.
  obtain ⟨P, h₁, h₂, hord⟩ := brownian_avoiding_bridge_ordered_coupling_no_wall
    T hT n (pins x).1 (pins y).1 (pins a).1 (pins b).1
    (pins x).2 (pins y).2 (pins a).2 (pins b).2
    (fun i => div_le_div_of_nonneg_right (hx i) hs.le)
    (fun i => div_le_div_of_nonneg_right (hy i) hs.le)
  let U : BridgeRows (n + 1) T → BridgeRows (n + 1) 1 :=
    fun X i => bridgeTimeChange hT (X i)
  let S : BridgeRows (n + 1) T → BridgeRows (n + 1) T := fun X i => s • X i
  let F : BridgeRows (n + 1) 1 → BridgeRows (n + 1) T :=
    fun X i => s • (X i).comp (inverseBridgeClock T hT)
  have hU : Measurable U := .of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hF : Measurable F := .of_eval fun i =>
    ((ContinuousMap.continuous_precomp (inverseBridgeClock T hT)).const_smul s).measurable.comp
      (measurable_pi_apply i)
  have hFU : F ∘ U = S := by
    funext X i
    ext u
    change s * X i (bridgeUnitTime hT (inverseBridgeClock T hT u)) = s * X i u
    rw [bridgeUnitTime_inverseBridgeClock]
  -- Invert the clock in both marginals and restore variance two.
  have hmargin (p q : {z : Fin (n + 1) → ℝ // StrictMono z}) :
      (cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
        (⟨(T : ℝ), hT⟩, ((pins p).1 i, (pins q).1 i)))
        {X | ∀ u, StrictMono (fun i => X i u)}).map F = varianceTwoBridgeLaw T hT p q := by
    rw [← map_orderedBrownianBridgeKernel_unitClock T hT (pins p).1 (pins q).1 (pins q).2]
    change ((orderedBrownianBridgeKernel T hT (pins p).1 (pins q)).map U).map F = _
    rw [Measure.map_map hF hU, hFU]
    exact (varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT p q).symm
  let J := fun z : BridgeRows (n + 1) 1 × BridgeRows (n + 1) 1 => (F z.1, F z.2)
  have hJ : Measurable J := (hF.comp measurable_fst).prodMk (hF.comp measurable_snd)
  refine ⟨P.map J, ?_, ?_, ?_⟩
  · simp only [ProbabilityMeasure.toMeasure_map] at h₁ ⊢
    rw [Measure.map_map measurable_fst hJ]
    change Measure.map (F ∘ Prod.fst) P.toMeasure = _
    rw [← Measure.map_map hF measurable_fst, h₁, hmargin]
  · simp only [ProbabilityMeasure.toMeasure_map] at h₂ ⊢
    rw [Measure.map_map measurable_snd hJ]
    change Measure.map (F ∘ Prod.snd) P.toMeasure = _
    rw [← Measure.map_map hF measurable_snd, h₂, hmargin]
  · rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hJ (AvoidingWalk.isClosed_interpolated_order (n + 1) T).measurableSet]
    apply le_antisymm ((measure_mono (subset_univ _)).trans measure_univ.le)
    rw [← hord]
    exact measure_mono fun z hz i t =>
      mul_le_mul_of_nonneg_left (hz i (inverseBridgeClock T hT t)) hs.le

end PathLaws.DL
