module

public import PathLaws.Analysis.ExpIntegrability
public import PathLaws.Whittaker.GammaStrip
public import PathLaws.Whittaker.Measure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Complex Filter MeasureTheory Set MeasureTheory.Measure
open scoped BigOperators ENNReal Interval Topology

namespace PathLaws.Whittaker.GustafsonShiftAux

noncomputable section

open PathLaws.Analysis (pow_le_exponential exp_abs_integrable)

/-- Astra (8) and `gamma_strip` at order zero give a uniform exponential bound
for each Gamma factor as the real part of its argument ranges over a positive strip. -/
private theorem gamma_add_strip_bound (a : ℂ) (l u δ : ℝ) (hl : 0 < a.re + l)
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ z : ℂ, l ≤ z.re → z.re ≤ u →
      ‖Gamma (a + z)‖ ≤ C * Real.exp ((-Real.pi / 2 + δ) * |z.im|) := by
  obtain ⟨C, m, hC, hb⟩ := gamma_strip (a.re + l) (a.re + u) hl 0
  let D := (m.factorial : ℝ) / δ^m * Real.exp δ
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C * D * Real.exp ((Real.pi / 2 - δ) * |a.im|), by positivity, ?_⟩
  intro z hz₁ hz₂
  have h := hb (a + z) (by simpa only [add_re] using add_le_add_right hz₁ a.re)
    (by simpa only [add_re] using add_le_add_right hz₂ a.re)
  rw [iteratedDeriv_zero] at h
  calc
    ‖Gamma (a + z)‖ ≤ C * (1 + |(a + z).im|)^m *
        Real.exp (-Real.pi * |(a + z).im| / 2) := h
    _ ≤ C * (D * Real.exp (δ * |(a + z).im|)) *
        Real.exp (-Real.pi * |(a + z).im| / 2) := by
      gcongr
      exact pow_le_exponential m hδ (abs_nonneg _)
    _ = C * D * Real.exp ((-Real.pi / 2 + δ) * |(a + z).im|) := by
      rw [mul_assoc C, mul_assoc D, ← Real.exp_add, ← mul_assoc C]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_assoc (C * D), ← Real.exp_add]
      gcongr
      have ht : |z.im| ≤ |(a + z).im| + |a.im| := by
        simpa only [add_im, add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (a.im + z.im) 0 a.im)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hδπ) (sub_nonneg.mpr ht)]

private lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hp : (z * I).re = -z.im := by simp
  have hm : (-z * I).re = z.im := by rw [neg_mul, neg_re, hp, neg_neg]
  calc
    ‖Complex.sin z‖ = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by
      rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [norm_exp, norm_exp, hp, hm]
      linarith only [Real.exp_le_exp.mpr (le_abs_self z.im),
        Real.exp_le_exp.mpr (neg_le_abs z.im)]

/-- The sine factor left by dividing the paired reflection formula by the coordinate difference
in Astra's derivation of (10). -/
def sineFactor (z : ℂ) : ℂ := -Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)

/-- The paired reflection factor in Astra §1 and the derivation of (10). -/
def pairFactor (z : ℂ) : ℂ := z * sineFactor z

/-- The sine and paired reflection factors in the derivation of (10) are entire,
including at coincidences. -/
theorem differentiable_pair_factors :
    Differentiable ℂ sineFactor ∧ Differentiable ℂ pairFactor := by
  have hs : Differentiable ℂ sineFactor := by
    unfold sineFactor
    fun_prop
  exact ⟨hs, differentiable_id.mul hs⟩

private lemma sineFactor_bound (z : ℂ) :
    ‖sineFactor z‖ ≤ Real.pi⁻¹ * Real.exp (Real.pi * |z.im|) := by
  rw [sineFactor, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sin_le_exp _).trans_eq ?_) (by positivity)
  simp [mul_im, abs_mul, abs_of_pos Real.pi_pos]

/-- The two paired factors in the derivation of (10), with the coincidence factor
either retained or canceled, have uniform exponential bounds across the shift strip. -/
theorem pair_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, |z.re| ≤ 1 →
      ‖pairFactor z‖ ≤ C * Real.exp ((Real.pi + δ) * |z.im|) ∧
      ‖sineFactor z‖ ≤ C * Real.exp ((Real.pi + δ) * |z.im|) := by
  obtain ⟨D, hD, hbound⟩ :
      ∃ D > 0, ∀ t : ℝ, 0 ≤ t → 1 + t ≤ D * Real.exp (δ * t) := by
    refine ⟨(1 : ℝ) / δ * Real.exp δ, by positivity, fun t ht => ?_⟩
    simpa using pow_le_exponential 1 hδ ht
  refine ⟨D * Real.pi⁻¹, by positivity, fun z hz => ?_⟩
  have hnorm : ‖z‖ ≤ 1 + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [re_add_im]
      _ ≤ |z.re| + |z.im| := by simpa using norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
      _ ≤ _ := add_le_add_left hz _
  have heq : (D * Real.exp (δ * |z.im|)) * (Real.pi⁻¹ * Real.exp (Real.pi * |z.im|)) =
      (D * Real.pi⁻¹) * Real.exp ((Real.pi + δ) * |z.im|) := by
    rw [add_mul, Real.exp_add]
    ring
  rw [← heq]
  exact ⟨by
    unfold pairFactor
    rw [norm_mul]
    exact mul_le_mul (hnorm.trans (hbound _ (abs_nonneg _))) (sineFactor_bound z)
      (norm_nonneg _) (by positivity),
    (sineFactor_bound z).trans (le_mul_of_one_le_left (by positivity)
      (le_trans (by simp) (hbound _ (abs_nonneg _))))⟩

private lemma rectangle_horizontal_limit (f : ℂ → ℂ)
    (hf : ContinuousOn f {z | z.re ∈ Icc (0 : ℝ) 1}) {C d : ℝ} (hd : 0 < d)
    (hb : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → ‖f z‖ ≤ C * Real.exp (-d * |z.im|)) :
    (∀ t : ℝ, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (t : ℂ) * I)) volume 0 1) ∧
    Tendsto (fun t : ℝ => ∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + ((-t : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  have hb' (t : ℝ) :
      ‖∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + (t : ℂ) * I)‖ ≤
        C * Real.exp (-d * |t|) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => f ((x : ℂ) + (t : ℂ) * I)) (a := 0) (b := 1)
      (C := C * Real.exp (-d * |t|)) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        simpa using hb ((x : ℂ) + (t : ℂ) * I) (by simpa using Ioc_subset_Icc_self hx))
    simpa using h
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-d * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd)))
  refine ⟨fun t => ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    apply hf.comp (by fun_prop)
    intro x hx
    change ((x : ℂ) + (t : ℂ) * I).re ∈ Icc (0 : ℝ) 1
    simpa [uIcc_of_le zero_le_one] using hx
  constructor <;> apply squeeze_zero_norm' (a := fun t : ℝ => C * Real.exp (-d * t)) _ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      (by simpa only [abs_of_nonneg ht] using hb' t)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      (by simpa only [abs_neg, abs_of_nonneg ht] using hb' (-t))

/-- The one-coordinate contour step in Astra's derivation of (10).
An exponential majorant gives absolute convergence of both vertical integrals and
makes the horizontal integrals of the Cauchy rectangle tend to zero. -/
theorem integral_vertical_shift (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {z | z.re ∈ Icc (0 : ℝ) 1})
    {C d : ℝ} (hd : 0 < d)
    (hb : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → ‖f z‖ ≤ C * Real.exp (-d * |z.im|)) :
    Integrable (fun y : ℝ => f ((y : ℂ) * I)) ∧
    Integrable (fun y : ℝ => f (1 + (y : ℂ) * I)) ∧
    (∫ y : ℝ, f ((y : ℂ) * I)) = ∫ y : ℝ, f (1 + (y : ℂ) * I) := by
  have hi (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) := by
    apply ((exp_abs_integrable hd).const_mul C).mono'
    · apply Continuous.aestronglyMeasurable
      exact hf.continuousOn.comp_continuous (by fun_prop) (fun y => by change ((a : ℂ) + (y : ℂ) * I).re ∈ Icc _ _; simpa using ha)
    · refine ae_of_all _ ?_
      intro y
      have hy : ((a : ℂ) + (y : ℂ) * I).re ∈ Icc (0 : ℝ) 1 := by simpa using ha
      simpa using (hb _ hy)
  have h0 := hi 0 (by simp)
  have h1 := hi 1 (by simp)
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  obtain ⟨_, ht, hb'⟩ := rectangle_horizontal_limit f hf.continuousOn hd hb
  have hv0 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hv1 := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hzero (t : ℝ) :
      (∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + ((-t : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + (t : ℂ) * I)) +
        I • (∫ y : ℝ in -t..t, f (((1 : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in -t..t, f (((0 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨0, -t⟩ ⟨1, t⟩ (hf.mono (by
        intro z hz
        have hr : z.re ∈ uIcc (0 : ℝ) 1 := (mem_reProdIm.mp hz).1
        change z.re ∈ Icc (0 : ℝ) 1
        simpa only [uIcc_of_le zero_le_one] using hr))
    exact hrect
  have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
  have hlim := ((hb'.sub ht).add (hI.smul hv1)).sub (hI.smul hv0)
  have hlim0 := hlim.congr (fun t => hzero t)
  have he := tendsto_nhds_unique hlim0 tendsto_const_nhds
  simp only [sub_self, zero_add, sub_eq_zero] at he
  have hcancel := mul_left_cancel₀ I_ne_zero he
  simpa using hcancel.symm


/-- The Gamma factors for a single integration variable in Kozlowski's
`ecriture integrale Gustafsen`. -/
def gammaRow {r : ℕ} (A B : Fin r → ℂ) (z : ℂ) : ℂ :=
  (∏ k, Gamma (A k + z)) * (∏ k, Gamma (B k - z))

/-- The Gamma factors in the contour argument for (10) are differentiable where
the arguments have positive real part. -/
theorem gammaRow_differentiableAt {r : ℕ} (A B : Fin r → ℂ) (z : ℂ)
    (hA : ∀ k, 0 < (A k + z).re) (hB : ∀ k, 0 < (B k - z).re) :
    DifferentiableAt ℂ (gammaRow A B) z := by
  have hΓ (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ Gamma w := by
    apply differentiableAt_Gamma
    intro m hm
    rw [hm, neg_re, natCast_re] at hw
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hw
  apply DifferentiableAt.mul
  · apply DifferentiableAt.fun_finsetProd
    intro k _
    exact (hΓ _ (hA k)).comp z (by fun_prop)
  · apply DifferentiableAt.fun_finsetProd
    intro k _
    exact (hΓ _ (hB k)).comp z (by fun_prop)

/-- Applying `gamma_strip` to both sets of Gamma factors gives the decay
in a single variable used for absolute convergence and the contour argument for (10). -/
theorem gammaRow_bound {r : ℕ} (A B : Fin r → ℂ) (l u δ : ℝ)
    (hA : ∀ k, 0 < (A k).re + l) (hB : ∀ k, 0 < (B k).re - u)
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ z : ℂ, l ≤ z.re → z.re ≤ u →
      ‖gammaRow A B z‖ ≤ C * Real.exp ((2 * r * (-Real.pi / 2 + δ)) * |z.im|) := by
  have h₁ (k : Fin r) := gamma_add_strip_bound (A k) l u δ (hA k) hδ hδπ
  have h₂ (k : Fin r) := gamma_add_strip_bound (B k) (-u) (-l) δ
    (by simpa only [sub_eq_add_neg] using hB k) hδ hδπ
  choose C₁ hp₁ hb₁ using h₁
  choose C₂ hp₂ hb₂ using h₂
  let c := -Real.pi / 2 + δ
  refine ⟨(∏ k, C₁ k) * (∏ k, C₂ k), by exact mul_pos (Finset.prod_pos fun k _ => hp₁ k) (Finset.prod_pos fun k _ => hp₂ k), fun z hz₁ hz₂ => ?_⟩
  have hneg (k : Fin r) :
      ‖Gamma (B k - z)‖ ≤ C₂ k * Real.exp (c * |z.im|) := by
    simpa only [sub_eq_add_neg, neg_im, abs_neg, c] using
      (hb₂ k (-z) (by simpa only [neg_re, neg_le_neg_iff] using hz₂)
        (by simpa only [neg_re, neg_le_neg_iff] using hz₁))
  calc
    ‖gammaRow A B z‖ ≤
        (∏ k, (C₁ k * Real.exp (c * |z.im|))) *
        (∏ k, (C₂ k * Real.exp (c * |z.im|))) := by
      simp only [gammaRow, norm_mul, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hb₁ k z hz₁ hz₂))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hneg k))
        (by positivity) (Finset.prod_nonneg fun k _ => mul_nonneg (hp₁ k).le (Real.exp_nonneg _))
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [← Real.exp_nat_mul]
      have he : (r : ℝ) * (c * |z.im|) + (r : ℝ) * (c * |z.im|) =
          (2 * r * (-Real.pi / 2 + δ)) * |z.im| := by dsimp [c]; ring
      rw [← he, Real.exp_add]
      ring

private lemma triangular_distance {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ k ∈ Finset.univ.filter (i < ·), |x i - x k|) ≤ n * ∑ i, |x i| := by
  classical
  calc
    _ ≤ ∑ i, ∑ k ∈ Finset.univ.filter (i < ·), (|x i| + |x k|) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => abs_sub _ _
    _ = ∑ i, ∑ k, ((if i < k then |x i| else 0) + (if k < i then |x i| else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      have he : (∑ i, ∑ k, if i < k then |x k| else 0) =
          ∑ i, ∑ k, if k < i then |x i| else 0 := Finset.sum_comm
      rw [he]
    _ ≤ ∑ i, ∑ _k : Fin n, |x i| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      rcases lt_trichotomy i k with h | h | h
      · simp [h, h.asymm]
      · simp [h]
      · simp [h, h.asymm]
    _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]

/-- The paired density bound in Astra's convergence argument for (10).
The same estimate covers factors with a coincidence factor canceled. -/
theorem triangular_product_bound {n : ℕ} (x : Fin n → ℝ) (q : Fin n → Fin n → ℂ)
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c)
    (hq : ∀ i k, i < k → ‖q i k‖ ≤ C * Real.exp (c * |x i - x k|)) :
    ‖∏ i, ∏ k ∈ Finset.univ.filter (i < ·), q i k‖ ≤
      (C^n)^n * Real.exp ((c * n) * ∑ i, |x i|) := by
  simp only [norm_prod]
  calc
    _ ≤ ∏ i, ∏ k ∈ Finset.univ.filter (i < ·), (C * Real.exp (c * |x i - x k|)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      exact fun i _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun k hk => hq i k (Finset.mem_filter.mp hk).2)
    _ ≤ ∏ i, C^n * ∏ k ∈ Finset.univ.filter (i < ·), Real.exp (c * |x i - x k|) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hp : (∏ _i : Fin n, C^n) = (C^n)^n := by simp
      rw [← hp]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      gcongr
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (i < ·)
    _ ≤ _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h := mul_le_mul_of_nonneg_left (triangular_distance x) hc
      rwa [← mul_assoc] at h

/-- The product of Gamma rows preserves the one-coordinate exponential estimates
in Astra's absolute convergence argument for (10). -/
theorem gamma_rows_product_bound {n : ℕ} (x : Fin n → ℝ) (q : Fin n → ℂ)
    (C : Fin n → ℝ) (g : ℝ) (hq : ∀ i, ‖q i‖ ≤ C i * Real.exp (g * |x i|)) :
    ‖∏ i, q i‖ ≤ (∏ i, C i) * Real.exp (g * ∑ i, |x i|) := by
  simp only [norm_prod]
  calc
    _ ≤ ∏ i, (C i * Real.exp (g * |x i|)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hq i)
    _ = _ := by simp only [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

/-- The separated exponential majorant in Astra's absolute convergence argument for (10)
is integrable by one-dimensional exponential integration and finite-product integration. -/
theorem integrable_exp_sum {n : ℕ} (C : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : Fin n → ℝ => C * Real.exp (-d * ∑ i, |x i|)) :=
  PathLaws.Analysis.integrable_exp_sum C hd

/-- The exponential estimate in Astra's convergence argument for (10) also permits
one linear factor in each coordinate, as used in the interpolation step. -/
theorem linear_factor_bound (a z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hz : |z.re| ≤ 1) :
    ‖a + z‖ ≤ ((‖a‖ + 1) * (1 / δ * Real.exp δ)) * Real.exp (δ * |z.im|) := by
  have hn : ‖z‖ ≤ 1 + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [re_add_im]
      _ ≤ |z.re| + |z.im| := by simpa using norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
      _ ≤ _ := add_le_add_left hz _
  have h := pow_le_exponential 1 hδ (abs_nonneg z.im)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  calc
    ‖a + z‖ ≤ ‖a‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (‖a‖ + 1) * (1 + |z.im|) := by
      have hp := mul_nonneg (norm_nonneg a) (abs_nonneg z.im)
      linarith only [hn, hp, show (‖a‖ + 1) * (1 + |z.im|) =
        ‖a‖ + 1 + |z.im| + ‖a‖ * |z.im| by ring]
    _ ≤ _ := by rw [mul_assoc]; gcongr


/-- Fubini in the contour argument for (10), splitting off the shifted coordinate
using the volume-preserving equivalence `volume_preserving_piFinSuccAbove`. -/
theorem integral_eq_of_coordinate {N : ℕ} (j : Fin (N + 1))
    (f g : (Fin (N + 1) → ℝ) → ℂ) (hf : Integrable f) (hg : Integrable g)
    (h : ∀ u : Fin N → ℝ,
      Integrable (fun t : ℝ => f (j.insertNth t u)) ∧
      Integrable (fun t : ℝ => g (j.insertNth t u)) ∧
      (∫ t : ℝ, f (j.insertNth t u)) = ∫ t : ℝ, g (j.insertNth t u)) :
    (∫ x, f x) = ∫ x, g x := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) j).symm
  have hf' := he.integrable_comp_of_integrable hf
  have hg' := he.integrable_comp_of_integrable hg
  rw [← he.integral_comp' f, ← he.integral_comp' g]
  exact (integral_prod_symm _ hf').trans ((integral_congr_ae
    (ae_of_all _ (fun u => (h u).2.2))).trans (integral_prod_symm _ hg').symm)

/-- The collision walls omitted in the interpolation step for (10) have zero
Lebesgue measure, by coordinate splitting and the null measure of singletons. -/
theorem ae_injective_coordinates (N : ℕ) :
    ∀ᵐ x : Fin (N + 1) → ℝ, Function.Injective x := by
  suffices h : ∀ᵐ x : Fin (N + 1) → ℝ, ∀ i k, i ≠ k → x i ≠ x k by
    filter_upwards [h] with x hx
    exact fun i k hik => Classical.not_not.mp (fun hn => hx i k hn hik)
  simp only [ae_all_iff]
  intro i k
  by_cases h : i = k
  · simp [h]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) i).symm
  intro _
  have hm : MeasurableSet {x : Fin (N + 1) → ℝ | x i ≠ x (i.succAbove l)} :=
    (isClosed_eq (by fun_prop : Continuous fun x : Fin (N + 1) → ℝ => x i)
      (by fun_prop : Continuous fun x : Fin (N + 1) → ℝ => x (i.succAbove l))).isOpen_compl.measurableSet
  rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable hm]
  have hp : MeasurableSet {p : ℝ × (Fin N → ℝ) | p.1 ≠ p.2 l} :=
    (isClosed_eq (by fun_prop : Continuous fun p : ℝ × (Fin N → ℝ) => p.1)
      (by fun_prop : Continuous fun p : ℝ × (Fin N → ℝ) => p.2 l)).isOpen_compl.measurableSet
  have hprod : ∀ᵐ p : ℝ × (Fin N → ℝ), p.1 ≠ p.2 l := by
    change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ)), p.1 ≠ p.2 l
    rw [ae_prod_iff_ae_ae hp, ae_ae_comm hp]
    · exact ae_of_all _ (fun u => (volume : Measure ℝ).ae_ne (u l))
  filter_upwards [hprod] with p hp'
  change @Fin.insertNth N (fun _ => ℝ) i p.1 p.2 i ≠
    @Fin.insertNth N (fun _ => ℝ) i p.1 p.2 (i.succAbove l)
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hp'

end

end PathLaws.Whittaker.GustafsonShiftAux
