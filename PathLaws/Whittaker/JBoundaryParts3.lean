module

public import PathLaws.Whittaker.JBoundaryParts2
import all PathLaws.Whittaker.JBoundaryParts2
import all PathLaws.Whittaker.BarnesFirst
import all PathLaws.Whittaker.CauchyFull
import all PathLaws.Whittaker.JBeta
import all PathLaws.Whittaker.JTest
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open MeasureTheory Set Filter
open PathLaws.Polymer.OCY
open scoped BigOperators Topology ContDiff ENNReal

namespace PathLaws.Whittaker

noncomputable section
private def jTimeDifferenceChart (N : ℕ) : (TodaState N × ℝ) × ℝ ≃ᵐ JOuter N :=
  (show (TodaState N × ℝ) × ℝ ≃ᵐ (TodaState N × ℝ) × ℝ from
    { toFun := fun p => (p.1, p.1.2 - p.2)
      invFun := fun p => (p.1, p.1.2 - p.2)
      left_inv := fun p => by simp [sub_sub_cancel]
      right_inv := fun p => by simp [sub_sub_cancel]
      measurable_toFun := by
        change Measurable (fun p : (TodaState N × ℝ) × ℝ => (p.1, p.1.2 - p.2))
        fun_prop
      measurable_invFun := by
        change Measurable (fun p : (TodaState N × ℝ) × ℝ => (p.1, p.1.2 - p.2))
        fun_prop }).trans MeasurableEquiv.prodAssoc

private theorem jTimeDifferenceChart_preserving (N : ℕ) :
    MeasurePreserving (jTimeDifferenceChart N) volume volume :=
  volume_preserving_prodAssoc.comp
    ((MeasurePreserving.id (volume : Measure (TodaState N × ℝ))).skew_product
      (g := fun p u => p.2 - u) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun p => (volume.measurePreserving_sub_left p.2).map_eq))

private theorem j_pair_chart_integral {N : ℕ} (H : JOuter N → ℂ)
    (L : ℝ) (hL : 0 < L)
    (hH : Integrable (fun p => (jBeta L hL (p.2.1 - p.2.2) : ℂ) * H p))
    (_hsection : ∀ u, Integrable (fun p : TodaState N × ℝ => H (p.1, p.2, p.2 - u))) :
    (∫ p, (jBeta L hL (p.2.1 - p.2.2) : ℂ) * H p) =
      ∫ u, (jBeta L hL u : ℂ) * ∫ p : TodaState N × ℝ, H (p.1, p.2, p.2 - u) := by
  let e := jTimeDifferenceChart N
  have he := jTimeDifferenceChart_preserving N
  let g (p : JOuter N) := (jBeta L hL (p.2.1 - p.2.2) : ℂ) * H p
  have hg := (he.integrable_comp_of_integrable hH : Integrable (g ∘ e))
  calc
    _ = ∫ x, (g ∘ e) x := (he.integral_comp' g).symm
    _ = ∫ u, ∫ p : TodaState N × ℝ, (jBeta L hL u : ℂ) * H (p.1, p.2, p.2 - u) := by
      rw [Measure.volume_eq_prod] at hg ⊢
      rw [integral_prod_symm _ hg]
      simp [Function.comp_apply, e, jTimeDifferenceChart, g, MeasurableEquiv.prodAssoc]
    _ = _ := by simp_rw [integral_const_mul]

private theorem j_pair_beta_diagonal {N : ℕ} (H : JOuter N → ℂ)
    (hH : Continuous H) {A : ℝ} (hA : tsupport H ⊆ Metric.closedBall 0 A) :
    (∀ (L : {r : ℝ // 0 < r}),
      Integrable (fun p => (jBeta L L.property (p.2.1 - p.2.2) : ℂ) * H p)) ∧
    Integrable (fun p : TodaState N × ℝ => H (p.1, p.2, p.2)) ∧
    Tendsto (fun L : {r : ℝ // 0 < r} => ∫ p, (jBeta L L.property (p.2.1 - p.2.2) : ℂ) * H p)
      (comap Subtype.val atTop) (𝓝 (∫ p : TodaState N × ℝ, H (p.1, p.2, p.2))) := by
  let P := TodaState N × ℝ
  let K : Set P := Metric.closedBall 0 A
  have hK : IsCompact K := isCompact_closedBall _ _
  let f (u : ℝ) (p : P) := H (p.1, p.2, p.2 - u)
  have hcompact : HasCompactSupport H :=
    (isCompact_closedBall (0 : JOuter N) A).of_isClosed_subset (isClosed_tsupport H) hA
  obtain ⟨C, hC⟩ := hH.norm.bddAbove_range_of_hasCompactSupport hcompact.norm
  let G := K.indicator (fun _ => max C 0)
  have hG : Integrable G :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet
  have hG₀ (p : P) : 0 ≤ G p := indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hf (u : ℝ) (p : P) : ‖f u p‖ ≤ G p := by
    by_cases hp : p ∈ K
    · dsimp only [G]
      rw [indicator_of_mem hp]
      exact (hC (mem_range_self _)).trans (le_max_left _ _)
    · have he : (p.1, p.2, p.2 - u) ∉ Metric.closedBall (0 : JOuter N) A := by
        intro h
        apply hp
        rw [mem_closedBall_iff_norm, sub_zero, Prod.norm_def] at h ⊢
        exact max_le (le_max_left _ _ |>.trans h)
          ((le_max_left ‖p.2‖ ‖p.2 - u‖).trans ((le_max_right _ _).trans h))
      dsimp only [f]
      rw [image_eq_zero_of_notMem_tsupport (fun hx => he (hA hx)), norm_zero]
      exact hG₀ p
  have hfi (u : ℝ) : Integrable (f u) :=
    hG.mono' (hH.comp (show Continuous (fun p : P => (p.1, p.2, p.2 - u)) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (hf u))
  have hfc : Continuous (fun u => ∫ p, f u p) := by
    refine continuous_iff_continuousAt.mpr fun u => continuousAt_of_dominated (bound := G)
      (.of_forall fun x => (hfi x).aestronglyMeasurable)
      (.of_forall fun x => ae_of_all _ (hf x)) hG (ae_of_all _ fun p => ?_)
    rcases p with ⟨b, t⟩
    exact (hH.comp (show Continuous (fun x : ℝ => (b, t, t - x)) by fun_prop)).continuousAt
  have hfb (u : ℝ) : ‖∫ p, f u p‖ ≤ ∫ p, G p :=
    norm_integral_le_of_norm_le hG (ae_of_all _ (hf u))
  have hInt (L : {r : ℝ // 0 < r}) :
      Integrable (fun p => (jBeta L L.property (p.2.1 - p.2.2) : ℂ) * H p) := by
    let e := jTimeDifferenceChart N
    have he := jTimeDifferenceChart_preserving N
    refine (he.integrable_comp_emb e.measurableEmbedding).mp ?_
    have hk := (j_beta_concentration.1 L L.property).1
    have heq (p : P × ℝ) : p.1.2 - (e p).2.2 = p.2 := sub_sub_cancel _ _
    change Integrable (fun p : P × ℝ => (jBeta L L.property (p.1.2 - (e p).2.2) : ℂ) * H (e p))
    simp_rw [heq]
    rw [Measure.volume_eq_prod]
    refine (hG.mul_prod hk).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hk.aestronglyMeasurable.comp_snd).mul ((hH.measurable.comp e.measurable).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jBeta_nonneg _ _ _)]
      rw [mul_comm (jBeta L L.property x.2)]
      exact mul_le_mul_of_nonneg_right (hf x.2 x.1) (jBeta_nonneg _ _ _)
  refine ⟨hInt, by simpa only [f, sub_zero] using hfi 0, ?_⟩
  simp_rw [fun L : {r : ℝ // 0 < r} => j_pair_chart_integral H L L.property (hInt L) hfi]
  simpa only [f, sub_zero] using (tendsto_integral_jBeta _ hfc _ hfb).2

private theorem j_pair_beta_error {N : ℕ} (Q : ℕ → JOuter N → ℂ) (H : JOuter N → ℂ)
    (cutoff : ℕ → {r : ℝ // 0 < r}) (A : ℝ)
    (hQ : TendstoUniformlyOn Q H atTop (Metric.closedBall 0 A))
    (hzero : ∀ n p, p ∉ Metric.closedBall 0 A → Q n p - H p = 0)
    (_hi : ∀ n, Integrable (fun p => (jBeta (cutoff n) (cutoff n).property (p.2.1 - p.2.2) : ℂ) *
      (Q n p - H p))) :
    Tendsto (fun n => ∫ p, (jBeta (cutoff n) (cutoff n).property (p.2.1 - p.2.2) : ℂ) *
      (Q n p - H p)) atTop (𝓝 0) := by
  let P := TodaState N × ℝ
  let K : Set P := Metric.closedBall 0 A
  have hK : IsCompact K := isCompact_closedBall _ _
  let e := jTimeDifferenceChart N
  have he := jTimeDifferenceChart_preserving N
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 1 + (volume : Measure P).real K
  let δ := ε / (2 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQ δ hδ] with n hn
  let k := jBeta (cutoff n) (cutoff n).property
  let W := K.indicator (fun _ => δ)
  have hW : Integrable W :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet
  obtain ⟨hk, hmass⟩ := j_beta_concentration.1 (cutoff n) (cutoff n).property
  have hbound (x : P × ℝ) : ‖Q n (e x) - H (e x)‖ ≤ W x.1 := by
    by_cases hx : x.1 ∈ K
    · rw [show W x.1 = δ from indicator_of_mem hx _]
      by_cases hy : e x ∈ Metric.closedBall (0 : JOuter N) A
      · simpa only [dist_eq_norm, norm_sub_rev] using (hn _ hy).le
      · rw [hzero n (e x) hy, norm_zero]
        exact hδ.le
    · have hy : e x ∉ Metric.closedBall (0 : JOuter N) A := by
        intro hy
        apply hx
        change (x.1.1, x.1.2, x.1.2 - x.2) ∈ Metric.closedBall 0 A at hy
        change x.1 ∈ Metric.closedBall 0 A
        simp only [mem_closedBall_iff_norm, sub_zero, Prod.norm_def, max_le_iff] at hy
        rw [mem_closedBall_iff_norm, sub_zero]
        change max ‖x.1.1‖ ‖x.1.2‖ ≤ A
        exact max_le hy.1 hy.2.1
      rw [hzero n (e x) hy, norm_zero, show W x.1 = 0 from indicator_of_notMem hx _]
  rw [dist_zero_right, ← he.integral_comp' _]
  have hint : Integrable (fun x : P × ℝ => W x.1 * k x.2) := by
    rw [Measure.volume_eq_prod]
    exact hW.mul_prod hk
  have hnorm := norm_integral_le_of_norm_le hint (ae_of_all _ fun x => by
    change ‖(k (x.1.2 - (x.1.2 - x.2)) : ℂ) * (Q n (e x) - H (e x))‖ ≤ W x.1 * k x.2
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (jBeta_nonneg _ _ _), mul_comm (k x.2)]
    exact mul_le_mul_of_nonneg_right (hbound x) (jBeta_nonneg _ _ _))
  have heq : (∫ x : P × ℝ, W x.1 * k x.2) = δ * (volume : Measure P).real K := by
    rw [Measure.volume_eq_prod, integral_prod_mul, hmass, mul_one, integral_indicator hK.isClosed.measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm]
  refine hnorm.trans_lt ?_
  rw [heq]
  have hh : 2 * C * δ = ε := by dsimp [δ]; field_simp
  have hle : δ * (volume : Measure P).real K ≤ C * δ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le |>.trans_eq (mul_comm δ C)
  nlinarith only [hh, hε, hle]

private theorem jPairBase_outer_zero {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    {A : ℝ} (hA : tsupport R ⊆ Metric.closedBall 0 A)
    (p : JOuter N) (hp : p ∉ Metric.closedBall 0 A) (α : ℝ) (d : TodaState N) :
    jPairBase R r (α, p) d = 0 := by
  by_cases h : R (p.1, p.2.1) = 0
  · simp [jPairBase, h]
  by_cases h' : R (p.1 + d, p.2.2) = 0
  · simp [jPairBase, h']
  exfalso
  have h₁ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R h))
  have h₂ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R h'))
  simp only [sub_zero, Prod.norm_def, max_le_iff] at h₁ h₂
  apply hp
  rw [mem_closedBall_iff_norm, sub_zero]
  change max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ≤ A
  exact max_le h₁.1 (max_le h₁.2 h₂.2)

private theorem jPairLimit_diag {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (hr : ∀ b, (↑(vandermonde b ^ 2 * r b ^ 2) : ℂ) *
      (∏ j, ∏ k, Complex.Gamma (1 + Complex.I * ↑(b k - b j))) = ↑(rho b))
    (p : TodaState N × ℝ) :
    jPairLimit R r (p.1, p.2, p.2) 0 = ((rho p.1 * ‖R p‖^2 : ℝ) : ℂ) := by
  have hstar : R p * star (R p) = (‖R p‖^2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  have hγ : (↑(vandermonde p.1 ^ 2 * r p.1 ^ 2) : ℂ) *
      gammaProduct 1 p.1 p.1 = ↑(rho p.1) := by
    unfold gammaProduct
    simpa only [Complex.ofReal_one, Finset.prod_comm (f := fun j k => Complex.Gamma
      (1 + Complex.I * ↑(p.1 j - p.1 k)))] using hr p.1
  simp only [jPairLimit, jPairBase, add_zero, mul_zero, sub_self, zero_div, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, hstar]
  rw [show vandermonde p.1 * r p.1 * (vandermonde p.1 * r p.1) =
    vandermonde p.1 ^ 2 * r p.1 ^ 2 by ring, mul_assoc, hγ, Complex.ofReal_mul, mul_comm]


end

end PathLaws.Whittaker
