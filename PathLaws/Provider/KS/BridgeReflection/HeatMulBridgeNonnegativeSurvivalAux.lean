module

public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
import PathLaws.Brownian.BridgeDisintegrationAux
import PathLaws.Brownian.BridgePath
import PathLaws.Brownian.BridgeSpatialScale
import PathLaws.Brownian.KilledHalfLine
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import PathLaws.LastPassage.CHMelonRankLowerStep
import PathLaws.LastPassage.DVUpperBridgeRowRemoval

/-! # Bridge reflection with a weak barrier -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.KS

local notation "W" => DL.standardWienerPathLaw
local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓒[" T "]" => C(Icc (0 : ℝ) (T : ℝ), ℝ)

private theorem measurableSet_positive_paths (T : ℝ≥0) :
    MeasurableSet {p : 𝓒[T] | ∀ u, 0 < p u} := by
  apply IsOpen.measurableSet
  simpa only [range_subset_iff, mem_Ioi] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (T : ℝ))
      (isOpen_Ioi (a := (0 : ℝ))))

private theorem varianceTwo_bridge_ae_density (T : ℝ≥0) (hT : (0 : ℝ) < T) (a : ℝ≥0) :
    ∀ᵐ b ∂(volume : Measure ℝ),
      ENNReal.ofReal (gaussianPDFReal a (2 * T) b) *
          (brownianBridgeLaw hT (a : ℝ) b (scaledPathLaw 2 W) :
            Measure 𝓒[T]) {p | ∀ u, 0 < p u} =
        ENNReal.ofReal (killedHalfLineDensity ⟨(T : ℝ), hT⟩ a b) := by
  let A : Set 𝓒[T] := {p | ∀ u, 0 < p u}
  let v : Ioi (0 : ℝ) := ⟨(T : ℝ), hT⟩
  let p (b : ℝ) := (brownianBridgeLaw hT (a : ℝ) b (scaledPathLaw 2 W) :
    Measure 𝓒[T]) A
  let g := gaussianPDFReal (a : ℝ) (2 * T)
  let k := killedHalfLineDensity v a
  have hA := measurableSet_positive_paths T
  have hv : v.1.toNNReal = T := Real.toNNReal_coe
  have hp : Measurable p := by
    let B (q : ℝ × 𝓦) := brownianBridgePath hT (a : ℝ) q.1 q.2
    have hI : Measurable (A.indicator (1 : 𝓒[T] → ℝ≥0∞)) := measurable_const.indicator hA
    have hm := hI.comp (measurable_bridge_joint hT (a : ℝ))
    have hi := (show Measurable (Function.uncurry
      (fun b w => A.indicator (1 : 𝓒[T] → ℝ≥0∞) (B (b, w)))) from hm).lintegral_prod_right
        (ν := (scaledPathLaw 2 W : Measure 𝓦))
    convert hi using 1
    funext b
    change (Measure.map (brownianBridgePath hT (a : ℝ) b)
      (scaledPathLaw 2 W : Measure 𝓦)) A = _
    rw [← lintegral_indicator_one (s := A) hA]
    exact lintegral_map hI (measurable_brownianBridgePath hT (a : ℝ) b)
  have hg : Measurable (fun b => ENNReal.ofReal (g b)) := measurable_gaussianPDF _ _
  have hk : Measurable (fun b => ENNReal.ofReal (k b)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold k killedHalfLineDensity
    exact (((measurable_gaussianPDFReal _ _).comp (measurable_id.sub measurable_const)).sub
      ((measurable_gaussianPDFReal _ _).comp (measurable_id.add measurable_const))).indicator
        measurableSet_Ioi
  -- Compare the two endpoint densities on every measurable set of terminal pins.
  change (fun b => ENNReal.ofReal (g b) * p b) =ᵐ[volume] fun b => ENNReal.ofReal (k b)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hg.mul hp) hk
  intro D hD _
  let e := fun X : 𝓒[T] => X ⟨T, T.2, le_rfl⟩
  let S := A ∩ e ⁻¹' D
  have hS : MeasurableSet S := hA.inter (hD.preimage (ContinuousMap.measurable_eval _))
  have hF : Measurable (S.indicator (1 : 𝓒[T] → ℝ≥0∞)) := measurable_const.indicator hS
  have hbridge (b : ℝ) :
      (∫⁻ X, S.indicator (1 : 𝓒[T] → ℝ≥0∞) X
        ∂(brownianBridgeLaw hT (a : ℝ) b (scaledPathLaw 2 W) : Measure 𝓒[T])) =
        D.indicator p b := by
    rw [lintegral_indicator_one hS]
    have hpin (w : 𝓦) : e (brownianBridgePath hT (a : ℝ) b w) = b := by
      exact brownianBridgePath_end hT _ _ w
    change (Measure.map (brownianBridgePath hT (a : ℝ) b)
      (scaledPathLaw 2 W : Measure 𝓦)) S = _
    rw [Measure.map_apply (measurable_brownianBridgePath hT _ _) hS]
    by_cases hb : b ∈ D
    · rw [indicator_of_mem hb]
      change _ = (Measure.map (brownianBridgePath hT (a : ℝ) b)
        (scaledPathLaw 2 W : Measure 𝓦)) A
      rw [Measure.map_apply (measurable_brownianBridgePath hT _ _) hA]
      congr 1
      ext w
      change (brownianBridgePath hT (a : ℝ) b w ∈ A ∧
        e (brownianBridgePath hT (a : ℝ) b w) ∈ D) ↔ brownianBridgePath hT (a : ℝ) b w ∈ A
      rw [hpin, and_iff_left hb]
    · rw [indicator_of_notMem hb]
      have hempty : brownianBridgePath hT (a : ℝ) b ⁻¹' S = ∅ := by
        ext w
        simp [S, hpin, hb]
      rw [hempty, measure_empty]
  have hd := lintegral_brownian_endpoint_disintegration_provider W
    DL.standardWienerPathLaw_isBrownian 2 T (by norm_num) hT (a : ℝ) _ hF
  simp only [hbridge] at hd
  have hind (b : ℝ) :
      D.indicator (fun b => ENNReal.ofReal (g b) * p b) b =
        ENNReal.ofReal (g b) * D.indicator p b := by
    by_cases hb : b ∈ D <;> simp [hb]
  change (∫⁻ b in D, ENNReal.ofReal (g b) * p b) = _
  rw [← lintegral_indicator hD (fun b => ENNReal.ofReal (g b) * p b),
    lintegral_congr hind, ← hd]
  -- Evaluate the Brownian segment under the scaled Wiener law and identify first-hit survival.
  let L := fun w : 𝓦 => brownianSegment T (a : ℝ) (Real.sqrt 2 • w)
  have hL : Measurable L := (measurable_segment T (a : ℝ)).comp (by fun_prop)
  have hsegment (w : 𝓦) (u : Icc (0 : ℝ) (T : ℝ)) :
      L w u = varianceTwoPathEval a ⟨u.1, u.2.1⟩ w := rfl
  have hevent : L ⁻¹' S =ᵐ[(W : Measure 𝓦)] survivalEndpointEvent v a D := by
    filter_upwards [DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
    apply propext
    change (∀ u, 0 < L w u) ∧ e (L w) ∈ D ↔
      (v.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a w ∧
        varianceTwoPathEval a v.1.toNNReal w ∈ D
    rw [hv, show e (L w) = varianceTwoPathEval a T w from hsegment w _]
    refine and_congr_left' ?_
    constructor
    · intro h
      apply lt_of_not_ge
      intro hh
      have hc : Continuous (fun u => varianceTwoPathEval a u w) :=
        continuous_const.add (continuous_const.mul w.continuous)
      obtain ⟨u, hu, hzero⟩ :=
        (hittingAfter_le_iff_hitBy _ _ isClosed_singleton T w hc).mp hh
      exact (h ⟨u, u.2, hu⟩).ne' hzero
    · intro h u
      rw [hsegment]
      have hu : (⟨u.1, u.2.1⟩ : ℝ≥0) ≤ T := u.2.2
      exact varianceTwoPathEval_pos_of_survival a _ w hw
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu) h)
  change (∫⁻ w, S.indicator (1 : 𝓒[T] → ℝ≥0∞) (brownianSegment T (a : ℝ) w)
      ∂Measure.map (fun w : 𝓦 => Real.sqrt 2 • w) (W : Measure 𝓦)) = _
  have hm : Measurable (fun w => S.indicator (1 : 𝓒[T] → ℝ≥0∞)
      (brownianSegment T (a : ℝ) w)) := hF.comp (measurable_segment T (a : ℝ))
  rw [lintegral_map hm (show Measurable (fun w : 𝓦 => Real.sqrt 2 • w) by fun_prop)]
  have hLind (w : 𝓦) :
      S.indicator (1 : 𝓒[T] → ℝ≥0∞) (L w) = (L ⁻¹' S).indicator 1 w := by
    by_cases hw : L w ∈ S <;> simp [hw]
  change (∫⁻ w, S.indicator (1 : 𝓒[T] → ℝ≥0∞) (L w) ∂(W : Measure 𝓦)) = _
  rw [lintegral_congr hLind, lintegral_indicator_one (hS.preimage hL), measure_congr hevent]
  obtain ⟨hint, hkill⟩ := brownian_killedHalfLine_transition_provider W
    DL.standardWienerPathLaw_isBrownian v a D hD
  rw [hkill]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (killedHalfLineDensity_subprobability_provider v a).1)

private theorem monotone_eq_of_ae_eq_on_pos {p f : ℝ → ℝ} (hp : Monotone p)
    (hf : Continuous f) (hae : ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → p z = f z)
    {b : ℝ} (hb : 0 < b) : p b = f b := by
  let E : Set ℝ := {z | 0 < z → p z = f z}
  have hd : Dense E := Measure.dense_of_ae hae
  -- Good pins approach b through the positive interval on either side.
  have hleft : b ∈ closure (Ioo 0 b ∩ E) := by
    apply closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rw [closure_Ioo hb.ne]
    exact ⟨hb.le, le_rfl⟩
  have hright : b ∈ closure (Ioi b ∩ E) := by
    apply closure_minimal (hd.open_subset_closure_inter isOpen_Ioi) isClosed_closure
    rw [closure_Ioi]
    exact le_rfl
  apply le_antisymm
  · apply closure_minimal (t := {z | p b ≤ f z}) ?_
      (isClosed_le continuous_const hf) hright
    intro z hz
    change p b ≤ f z
    rw [← hz.2 (hb.trans hz.1)]
    exact hp hz.1.le
  · apply closure_minimal (t := {z | f z ≤ p b}) ?_
      (isClosed_le hf continuous_const) hleft
    intro z hz
    change f z ≤ p b
    rw [← hz.2 hz.1.1]
    exact hp hz.1.2.le

private theorem varianceTwo_bridge_strict_survival (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : ℝ≥0) (b : ℝ) (hb : 0 < b) :
    (brownianBridgeLaw hT (a : ℝ) b (scaledPathLaw 2 W) :
      Measure 𝓒[T]).real {p | ∀ u, 0 < p u} =
      1 - Real.exp (-2 * (a : ℝ) * b / (2 * (T : ℝ))) := by
  let A : Set 𝓒[T] := {p | ∀ u, 0 < p u}
  let μ : Measure 𝓦 := scaledPathLaw 2 W
  let p (z : ℝ) := (brownianBridgeLaw hT (a : ℝ) z (scaledPathLaw 2 W) :
    Measure 𝓒[T]).real A
  let f (z : ℝ) := 1 - Real.exp (-2 * (a : ℝ) * z / (2 * (T : ℝ)))
  have hp : Monotone p := by
    intro y z hyz
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    change (μ.map (brownianBridgePath hT (a : ℝ) y)) A ≤
      (μ.map (brownianBridgePath hT (a : ℝ) z)) A
    rw [Measure.map_apply (measurable_brownianBridgePath hT _ _) (measurableSet_positive_paths T),
      Measure.map_apply (measurable_brownianBridgePath hT _ _) (measurableSet_positive_paths T)]
    apply measure_mono
    intro w hw u
    have hd : brownianBridgePath hT (a : ℝ) z w u -
        brownianBridgePath hT (a : ℝ) y w u = ((u : ℝ) / T) * (z - y) := by
      dsimp [brownianBridgePath]
      ring
    have hnonneg := mul_nonneg (div_nonneg u.2.1 hT.le) (sub_nonneg.mpr hyz)
    exact (hw u).trans_le (sub_nonneg.mp (hd.symm ▸ hnonneg))
  have hf : Continuous f := by dsimp [f]; fun_prop
  apply monotone_eq_of_ae_eq_on_pos hp hf ?_ hb
  -- Divide the reflected density by the positive free density and simplify the ratio.
  filter_upwards [varianceTwo_bridge_ae_density T hT a] with z hz hzpos
  have hdensity := congrArg ENNReal.toReal hz
  have hnonneg := (killedHalfLineDensity_subprobability_provider ⟨(T : ℝ), hT⟩ a).1 z
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal hnonneg] at hdensity
  rw [killedHalfLineDensity, indicator_of_mem (mem_Ioi.mpr hzpos), Real.toNNReal_coe] at hdensity
  have hpos : 0 < gaussianPDFReal (a : ℝ) (2 * T) z :=
    gaussianPDFReal_pos _ _ _ (ne_of_gt (mul_pos (by norm_num) (NNReal.coe_pos.mp hT)))
  apply mul_left_cancel₀ hpos.ne'
  change gaussianPDFReal (a : ℝ) (2 * T) z * p z = _ at hdensity
  rw [hdensity]
  have hmul : gaussianPDFReal (a : ℝ) (2 * T) z *
      Real.exp (-2 * (a : ℝ) * z / (2 * (T : ℝ))) =
      gaussianPDFReal 0 (2 * T) (z + a) := by
    simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add, NNReal.coe_mul, NNReal.coe_ofNat]
    congr 2
    ring
  dsimp only [f]
  rw [mul_sub, mul_one, hmul]
  simp only [gaussianPDFReal, sub_zero]

private theorem bridge_strict_survival (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    (brownianBridgeLaw hT a b W : Measure 𝓒[T]) {p | ∀ u, 0 < p u} =
      ENNReal.ofReal (1 - Real.exp (-2 * a * b / T)) := by
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  let a₂ : ℝ≥0 := ⟨c * a, (mul_pos hc ha).le⟩
  let b₂ := c * b
  let A : Set 𝓒[T] := {p | ∀ u, 0 < p u}
  have hpre : (fun p : 𝓒[T] => c • p) ⁻¹' A = A := by
    ext p
    change (∀ u, 0 < c * p u) ↔ ∀ u, 0 < p u
    simp only [mul_pos_iff_of_pos_left hc]
  -- The positive spatial scaling preserves the barrier and converts the variance rate.
  have hlaw := map_smul_brownianBridgeLaw_variance_two
    (x := (a₂ : ℝ)) (y := b₂) hT W
  have ha₂ : (a₂ : ℝ) / c = a := mul_div_cancel_left₀ a hc.ne'
  have hb₂ : b₂ / c = b := mul_div_cancel_left₀ b hc.ne'
  rw [ha₂, hb₂] at hlaw
  change (brownianBridgeLaw hT a b W : Measure 𝓒[T]) A = _
  rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_positive_paths T), hlaw]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((brownianBridgeLaw hT (a₂ : ℝ) b₂ (scaledPathLaw 2 W) :
    Measure 𝓒[T]).real A) = _
  rw [varianceTwo_bridge_strict_survival T hT a₂ b₂ (mul_pos hc hb)]
  have hsq : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp : -2 * (a₂ : ℝ) * b₂ / (2 * (T : ℝ)) = -2 * a * b / T := by
    change -2 * (c * a) * (c * b) / (2 * (T : ℝ)) = _
    rw [show -2 * (c * a) * (c * b) = c ^ 2 * (-2 * a * b) by ring, hsq,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hexp]


/-- Translating the clock of the bridge law preserves its endpoints, by
`PathLaws.DL.bridge_time_translate`. -/
theorem bridge_law_time_translate (s t x y : ℝ) (hst : s < t) :
    (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).map
      (fun p : C(Set.Icc s t, ℝ) =>
        (⟨fun r : Set.Icc (0 : ℝ) (t - s) =>
          p ⟨s + r.1, by constructor <;> linarith [r.2.1, r.2.2]⟩,
          by fun_prop⟩ : C(Set.Icc (0 : ℝ) (t - s), ℝ))) =
      brownianBridgeLaw (sub_pos.mpr hst) y x DL.standardWienerPathLaw := by
  simpa only [bridgeLaw] using
    (DL.bridge_time_translate (sub_pos.mpr hst) hst s y x (by ring) (by ring))

/-- The weak barrier in Dunlap–Sørensen, `eq:Gepslimit`, follows from
`PathLaws.brownian_killedHalfLine_transition_provider` by disintegrating over
the terminal pin, then lowering the strict barrier to `-ε` and sending `ε` to zero. -/
theorem bridge_weak_survival (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (brownianBridgeLaw hT a b DL.standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).real {p | ∀ u, 0 ≤ p u} =
      1 - Real.exp (-2 * a * b / T) := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT a b DL.standardWienerPathLaw
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let E (n : ℕ) : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∀ u, -ε n < p u}
  let A : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∀ u, 0 < p u}
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hA : MeasurableSet A := by
    apply IsOpen.measurableSet
    simpa only [A, range_subset_iff, mem_Ioi] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (T : ℝ))
        (isOpen_Ioi (a := (0 : ℝ))))
  -- Shifting paths up moves the strict barrier to zero and shifts both pins.
  let shift (n : ℕ) (p : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    p + ContinuousMap.const _ (ε n)
  have hshift (n : ℕ) : Measurable (shift n) := measurable_id.add measurable_const
  have hpre (n : ℕ) : shift n ⁻¹' A = E n := by
    ext p
    simp only [shift, A, E, mem_preimage, mem_ofPred_eq, ContinuousMap.add_apply,
      ContinuousMap.const_apply, neg_lt_iff_pos_add]
  have hmass (n : ℕ) :
      μ (E n) = ENNReal.ofReal (1 - Real.exp (-2 * (a + ε n) * (b + ε n) / T)) := by
    have hlaw := DL.map_brownianBridge_add_const hT a b (ε n)
    change μ.map (shift n) = _ at hlaw
    rw [← hpre n, ← Measure.map_apply (hshift n) hA, hlaw]
    exact bridge_strict_survival T hT (a + ε n) (b + ε n)
      (add_pos_of_nonneg_of_pos ha (hε n)) (add_pos_of_nonneg_of_pos hb (hε n))
  -- The strict barrier events decrease to the weak barrier event.
  have hanti : Antitone E := by
    intro n m hnm p hp u
    have hden : (n : ℝ) + 1 ≤ (m : ℝ) + 1 :=
      add_le_add (Nat.cast_le.mpr hnm) le_rfl
    have hεle : ε m ≤ ε n := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    exact lt_of_le_of_lt (neg_le_neg hεle) (hp u)
  have hinter : (⋂ n, E n) = {p | ∀ u, 0 ≤ p u} := by
    ext p
    simp only [mem_iInter, E, mem_ofPred_eq]
    constructor
    · intro hp u
      by_contra! hpu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hpu)
      have hstrict := hp n u
      dsimp [ε] at hstrict
      linarith only [hn, hstrict]
    · intro hp n u
      exact (neg_neg_of_pos (hε n)).trans_le (hp u)
  have hlimMeasure : Tendsto (μ ∘ E) atTop (𝓝 (μ {p | ∀ u, 0 ≤ p u})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun n => (hpre n ▸ hA.preimage (hshift n)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
  -- Continuity of the explicit reflection factor gives the same limit.
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Continuous (fun d : ℝ =>
      ENNReal.ofReal (1 - Real.exp (-2 * (a + d) * (b + d) / (T : ℝ)))) := by
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlimFormula :
      Tendsto (μ ∘ E) atTop (𝓝 (ENNReal.ofReal (1 - Real.exp (-2 * a * b / T)))) := by
    simpa only [Function.comp_def, hmass, add_zero] using
      (hc.continuousAt (x := 0)).tendsto.comp hlimε
  have hnonneg : 0 ≤ 1 - Real.exp (-2 * a * b / (T : ℝ)) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha) hb) hT.le
  change (μ {p | ∀ u, 0 ≤ p u}).toReal = _
  rw [tendsto_nhds_unique hlimMeasure hlimFormula, ENNReal.toReal_ofReal hnonneg]

end PathLaws.KS
