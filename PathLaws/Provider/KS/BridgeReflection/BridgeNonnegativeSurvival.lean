module

public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeEvent
public import PathLaws.LastPassage.CHScalarFirstHitSurvival

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.KS

private theorem bridgeNonnegativeEvent_eq_closed_interval {s t : ℝ} (hst : s < t) :
    bridgeNonnegativeEvent s t = {p | ∀ u, 0 ≤ p u} := by
  -- The open interval is dense in the closed interval of path times.
  let I : Set (Set.Icc s t) := Subtype.val ⁻¹' Set.Ioo s t
  have himage : Subtype.val '' I = Set.Ioo s t := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      exact ⟨⟨u, hu.1.le, hu.2.le⟩, hu, rfl⟩
  have hdense : Dense I := by
    intro u
    rw [closure_subtype, himage, closure_Ioo hst.ne]
    exact u.property
  -- Nonnegativity is closed under limits along a continuous path.
  ext p
  constructor
  · intro hp
    have hclosed : IsClosed {u | 0 ≤ p u} :=
      isClosed_le continuous_const p.continuous
    have hsub : I ⊆ {u | 0 ≤ p u} := fun u hu => hp ⟨u, hu⟩
    exact fun u => closure_minimal hsub hclosed (hdense u)
  · exact fun hp r => hp ⟨r, r.property.1.le, r.property.2.le⟩

private theorem measurableSet_bridge_above (s t a : ℝ) :
    MeasurableSet {p : C(Set.Icc s t, ℝ) | ∀ u, a < p u} := by
  apply IsOpen.measurableSet
  simpa only [Set.range_subset_iff, Set.mem_Ioi] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc s t)
      (show IsOpen (Set.Ioi a) from isOpen_Ioi))

private theorem bridge_above_reflection {s t : ℝ} (hst : s < t) (x y δ : ℝ)
    (hx : 0 < x + δ) (hy : 0 < y + δ) :
    (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).real
      {p | ∀ u, -δ < p u} =
      1 - Real.exp (-2 * (x + δ) * (y + δ) / (t - s)) := by
  let T : ℝ≥0 := ⟨t - s, sub_nonneg.mpr hst.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr hst
  let elapsed (u : Set.Icc s t) : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨u.1 - s, sub_nonneg.mpr u.2.1, sub_le_sub_right u.2.2 s⟩
  have hsurj : Function.Surjective elapsed := by
    intro v
    refine ⟨⟨v.1 + s, ?_, ?_⟩, ?_⟩
    · linarith [v.2.1]
    · have hv : v.1 ≤ t - s := v.2.2
      linarith
    · exact Subtype.ext (add_sub_cancel_right _ _)
  -- Subtracting the initial time preserves the Brownian inputs in the sampler.
  -- Adding δ to both endpoints adds δ to the sampled path.
  have hsample (w : C(ℝ≥0, ℝ)) (u : Set.Icc s t) :
      brownianBridgePath hT (y + δ) (x + δ) w (elapsed u) =
        brownianBridgePath hst y x w u + δ := by
    simp only [brownianBridgePath, ContinuousMap.coe_mk, elapsed, T, sub_zero]
    let r : ℝ≥0 := ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩
    let a : ℝ := (u.1 - s) / (t - s)
    change w r - a * w T + (y + δ) + a * ((x + δ) - (y + δ)) =
      w r - a * w T + y + a * (x - y) + δ
    ring
  -- Both event probabilities are measured on the same Wiener sample space.
  have hpre :
      brownianBridgePath hst y x ⁻¹' {p | ∀ u, -δ < p u} =
        brownianBridgePath hT (y + δ) (x + δ) ⁻¹' {p | ∀ v, 0 < p v} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hw v
      obtain ⟨u, rfl⟩ := hsurj v
      rw [hsample]
      linarith [hw u]
    · intro hw u
      have hu := hw (elapsed u)
      rw [hsample] at hu
      linarith
  have hmass :
      (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)) {p | ∀ u, -δ < p u} =
        (brownianBridgeLaw hT (y + δ) (x + δ) DL.standardWienerPathLaw :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∀ v, 0 < p v} := by
    simp only [bridgeLaw, brownianBridgeLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_brownianBridgePath hst y x)
        (measurableSet_bridge_above s t (-δ)),
      Measure.map_apply (measurable_brownianBridgePath hT (y + δ) (x + δ))
        (measurableSet_bridge_above 0 T 0), hpre]
  -- Use the scalar specialization of the reflected chamber kernel.
  have hreflect := DL.ch_scalar_bridge_strict_survival T hT (y + δ) (x + δ) hy hx
  have hexp : -2 * (y + δ) * (x + δ) / (T : ℝ) =
      -2 * (x + δ) * (y + δ) / (t - s) := by
    change -2 * (y + δ) * (x + δ) / (t - s) = _
    ring
  have hnonneg : 0 ≤ 1 - Real.exp (-2 * (x + δ) * (y + δ) / (t - s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx.le) hy.le) hT.le))
  rw [Measure.real, hmass, hreflect, hexp, ENNReal.toReal_ofReal hnonneg]

/-- The bridge survival probability on the open time interval, in exponential
form from the reflection identity in `eq:Gepslimit` of Dunlap–Sørensen.
The strict survival input is `PathLaws.DL.ch_scalar_bridge_strict_survival`. -/
theorem bridge_nonnegative_survival_provider (t s x y : ℝ) (hst : s < t) :
    (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).real (bridgeNonnegativeEvent s t) =
      if 0 ≤ x ∧ 0 ≤ y then 1 - Real.exp (-2 * x * y / (t - s)) else 0 := by
  classical
  let μ : Measure C(Set.Icc s t, ℝ) := bridgeLaw t x s y hst
  have : IsProbabilityMeasure μ := inferInstance
  rw [bridgeNonnegativeEvent_eq_closed_interval hst]
  by_cases hxy : 0 ≤ x ∧ 0 ≤ y
  · rw [ite_eq_left hxy]
    -- Approximate the closed survival event by strict survival above lower walls.
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let E (n : ℕ) : Set C(Set.Icc s t, ℝ) := {p | ∀ u, -δ n < p u}
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hanti : Antitone E := by
      intro n m hnm p hp u
      have hle : δ m ≤ δ n := by
        apply one_div_le_one_div_of_le (by positivity)
        exact add_le_add (Nat.cast_le.mpr hnm) le_rfl
      exact (neg_le_neg hle).trans_lt (hp u)
    have hinter : (⋂ n, E n) = {p | ∀ u, 0 ≤ p u} := by
      ext p
      rw [Set.mem_iInter]
      constructor
      · intro hp u
        exact le_of_tendsto' (by simpa only [neg_zero] using hδlim.neg)
          (fun n => (hp n u).le)
      · exact fun hp n u => (neg_lt_zero.mpr (hδ n)).trans_le (hp u)
    -- Probability is continuous from above along this decreasing sequence.
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurableSet_bridge_above s t (-δ n)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hreal : Tendsto (fun n => μ.real (E n)) atTop
        (𝓝 (μ.real {p | ∀ u, 0 ≤ p u})) := by
      rw [← hinter]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
    -- The reflected density ratio converges also when an endpoint is zero.
    have hform (n : ℕ) : μ.real (E n) =
        1 - Real.exp (-2 * (x + δ n) * (y + δ n) / (t - s)) :=
      bridge_above_reflection hst x y (δ n)
        (add_pos_of_nonneg_of_pos hxy.1 (hδ n))
        (add_pos_of_nonneg_of_pos hxy.2 (hδ n))
    have hcont : Continuous (fun d : ℝ => 1 - Real.exp (-2 * (x + d) * (y + d) / (t - s))) :=
      continuous_const.sub (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_const.add continuous_id)).mul
          (continuous_const.add continuous_id)).div_const _))
    have hlim' : Tendsto (fun n => μ.real (E n)) atTop
        (𝓝 (1 - Real.exp (-2 * x * y / (t - s)))) := by
      have h := hcont.continuousAt.tendsto.comp hδlim
      simpa only [add_zero] using h.congr (fun n => (hform n).symm)
    exact tendsto_nhds_unique hreal hlim'
  · rw [ite_eq_right hxy]
    -- Almost every path has the prescribed endpoints, which rule out survival.
    have hend := Provider.brownianBridgeLaw_endpoints_ae DL.standardWienerPathLaw
      DL.standardWienerPathLaw_isBrownian hst y x
    have hnull : {p : C(Set.Icc s t, ℝ) | ∀ u, 0 ≤ p u} =ᵐ[μ] ∅ := by
      filter_upwards [hend] with p hp
      change (∀ u, 0 ≤ p u) = False
      refine propext (iff_false_intro (fun h => hxy ⟨?_, ?_⟩))
      · rw [← hp.2]
        exact h ⟨t, hst.le, le_rfl⟩
      · rw [← hp.1]
        exact h ⟨s, le_rfl, hst.le⟩
    exact (congrArg ENNReal.toReal (measure_congr hnull)).trans
      (by simp only [measure_empty, ENNReal.toReal_zero])

end PathLaws.KS
