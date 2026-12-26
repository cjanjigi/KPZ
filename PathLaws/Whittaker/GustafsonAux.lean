module

public import PathLaws.Whittaker.GustafsonShiftAux

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker.GustafsonAux

noncomputable section

/-- The paired density factor in Astra (G). -/
def gap (x : ℝ) : ℝ := x * Real.sinh (Real.pi * x) / Real.pi

/-- The Gamma pair for a real parameter in Astra (G). -/
def gammaPair (t x : ℝ) : ℂ := Gamma ((t : ℂ) + I * x) * Gamma ((t : ℂ) - I * x)

private theorem gamma_continuousAt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Gamma z := by
  apply continuousAt_Gamma
  intro n h
  rw [h, neg_re, natCast_re] at hz
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz

/-- Each paired factor in the Sklyanin density in Astra (G) is nonnegative. -/
theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := by
  unfold gap
  rcases le_total 0 x with hx | hx
  · exact div_nonneg (mul_nonneg hx (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hx)))
      Real.pi_pos.le
  · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hx
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx))) Real.pi_pos.le

private theorem gap_le (x : ℝ) : gap x ≤ x ^ 2 * Real.exp (Real.pi * |x|) := by
  have hs (a : ℝ) (ha : 0 ≤ a) : Real.sinh a ≤ a * Real.exp a := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * a))
      (Real.exp_nonneg a)
    rw [← Real.exp_add, show -2 * a + a = -a by ring] at h
    rw [Real.sinh_eq]
    linarith only [h, show (-2 * a + 1) * Real.exp a =
      -2 * (a * Real.exp a) + Real.exp a by ring]
  have hp (a : ℝ) (ha : 0 ≤ a) : gap a ≤ a ^ 2 * Real.exp (Real.pi * a) := by
    unfold gap
    apply (div_le_iff₀ Real.pi_pos).2
    calc
      a * Real.sinh (Real.pi * a) ≤ a * ((Real.pi * a) * Real.exp (Real.pi * a)) :=
        mul_le_mul_of_nonneg_left (hs _ (by positivity)) ha
      _ = _ := by ring
  have he : gap x = gap |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · simp only [abs_of_nonpos hx, gap, mul_neg, Real.sinh_neg]; ring
  rw [he, ← sq_abs x]
  exact hp _ (abs_nonneg _)

private theorem gammaPair_shift (t x : ℝ) (ht : 0 < t) :
    gammaPair t x = gammaPair (1 + t) x / ((t ^ 2 + x ^ 2 : ℝ) : ℂ) := by
  -- Recurrence regularizes both Gamma factors and pairs their linear denominators.
  have hp : ((t : ℂ) + I * x) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact ht.ne' this
  have hm : ((t : ℂ) - I * x) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact ht.ne' this
  have hd : ((t ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  apply (eq_div_iff hd).2
  have hprod : ((t : ℂ) + I * x) * ((t : ℂ) - I * x) =
      ((t ^ 2 + x ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(x : ℂ)^2 * I_mul_I
  rw [← hprod]
  simp only [gammaPair, ofReal_add, ofReal_one]
  rw [show 1 + (t : ℂ) + I * x = (t + I * x) + 1 by ring,
    show 1 + (t : ℂ) - I * x = (t - I * x) + 1 by ring,
    Gamma_add_one _ hp, Gamma_add_one _ hm]
  ring

private theorem shifted_pair_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s x : ℝ, 1 ≤ s → s ≤ 2 →
      ‖gammaPair s x‖ ≤ C * Real.exp ((-Real.pi + 2 * δ) * |x|) := by
  obtain ⟨A, m, hA, hG⟩ := gamma_strip 1 2 (by norm_num) 0
  -- Absorb the polynomial loss in a small exponential before taking products.
  let D : ℝ := (m.factorial : ℝ) / δ^m * Real.exp δ
  have hD : 0 < D := by dsimp [D]; positivity
  have hpol (x : ℝ) : (1 + |x|)^m ≤ D * Real.exp (δ * |x|) := by
    have h := Real.pow_div_factorial_le_exp (x := δ * (1 + |x|)) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
    dsimp [D]
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    convert h using 1 <;> ring
  refine ⟨(A * D)^2, by positivity, fun s x hs hS => ?_⟩
  have h1 := hG ((s : ℂ) + I * x) (by simpa using hs) (by simpa using hS)
  have h2 := hG ((s : ℂ) - I * x) (by simpa using hs) (by simpa using hS)
  simp only [iteratedDeriv_zero, add_im, sub_im, mul_im, I_re, I_im, ofReal_im,
    ofReal_re, zero_mul, one_mul, zero_add, zero_sub, abs_neg] at h1 h2
  calc
    ‖gammaPair s x‖ ≤ (A * (1 + |x|)^m * Real.exp (-Real.pi * |x| / 2))^2 := by
      rw [gammaPair, norm_mul, pow_two]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (A * (D * Real.exp (δ * |x|)) * Real.exp (-Real.pi * |x| / 2))^2 := by
      gcongr
      exact hpol x
    _ = _ := by
      rw [show (-Real.pi + 2 * δ) * |x| =
        (δ * |x| + -Real.pi * |x| / 2) + (δ * |x| + -Real.pi * |x| / 2) by ring]
      simp only [Real.exp_add]
      ring

private theorem norm_gammaPair_one_pow {δ : ℝ} {C : ℝ}
    (h : ∀ x : ℝ, ‖gammaPair 1 x‖ ≤ C * Real.exp ((-Real.pi + 2 * δ) * |x|))
    (r : ℕ) (x : ℝ) :
    ‖gammaPair 1 x ^ r‖ ≤ C^r * Real.exp ((-Real.pi + 2 * δ) * r * |x|) := by
  rw [norm_pow]
  calc
    _ ≤ (C * Real.exp ((-Real.pi + 2 * δ) * |x|))^r :=
      pow_le_pow_left₀ (norm_nonneg _) (h x) _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private theorem coupling_bound {δ C : ℝ}
    (h : ∀ s x : ℝ, 1 ≤ s → s ≤ 2 →
      ‖gammaPair s x‖ ≤ C * Real.exp ((-Real.pi + 2 * δ) * |x|))
    {t x y : ℝ} (ht : 0 < t) (hT : t ≤ 1) (hxy : |x| ≤ |y|) :
    ‖(gap (y - x) : ℂ) * gammaPair t y‖ ≤
      4 * C * Real.exp (Real.pi * |x| + 2 * δ * |y|) := by
  -- The smallest-coordinate inequality controls the quadratic gap relative
  -- to the pole denominator at the other coordinate.
  have hd : 0 < t^2 + y^2 := by positivity
  have hgap : gap (y - x) ≤ 4 * (t^2 + y^2) *
      Real.exp (Real.pi * (|y| + |x|)) := by
    refine (gap_le _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · have hl := (abs_sub y x).trans (add_le_add_right hxy _)
      have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs] at hh
      linarith only [hh, sq_nonneg t, sq_abs y]
    · gcongr
      exact abs_sub _ _
  rw [gammaPair_shift t y ht, norm_mul, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gap_nonneg _), norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ (4 * (t^2 + y^2) * Real.exp (Real.pi * (|y| + |x|))) *
        ((C * Real.exp ((-Real.pi + 2 * δ) * |y|)) / (t^2 + y^2)) :=
      mul_le_mul hgap (div_le_div_of_nonneg_right (h _ _ (by linarith) (by linarith)) hd.le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show Real.pi * |x| + 2 * δ * |y| =
        Real.pi * (|y| + |x|) + (-Real.pi + 2 * δ) * |y| by ring, Real.exp_add]
      field_simp

/-- After rescaling the smallest coordinate in Astra (G), Gamma recurrence extracts
the scalar Cauchy kernel and leaves shifted Gamma factors at that coordinate. -/
theorem rescale_pair (t u : ℝ) (ht : 0 < t) :
    ((t^2 : ℝ) : ℂ) * gammaPair t (t * u) =
      gammaPair (1 + t) (t * u) * (((1 + u^2)⁻¹ : ℝ) : ℂ) := by
  rw [gammaPair_shift t _ ht]
  have hd : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hu : ((1 + u^2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [show t^2 + (t * u)^2 = t^2 * (1 + u^2) by ring, ofReal_mul, ofReal_pow, ofReal_inv]
  field_simp

/-- The paired density cancels the pinched Gamma factors at each nonzero
remaining coordinate in Astra (G). -/
theorem gap_mul_gammaPair_zero {x : ℝ} (hx : x ≠ 0) :
    (gap x : ℂ) * gammaPair 0 x = 1 := by
  let z : ℂ := I * x
  have hz : z ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx)
  have hs : Complex.sin ((Real.pi : ℂ) * z) =
      ((Real.sinh (Real.pi * x) : ℝ) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * x : ℝ) : ℂ) * I by push_cast [z]; ring,
      Complex.sin_mul_I, ofReal_sinh]
  have hn : ((Real.sinh (Real.pi * x) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (fun h => mul_ne_zero Real.pi_ne_zero hx (Real.sinh_eq_zero.mp h))
  have hr := Gamma_add_one (-z) (neg_ne_zero.mpr hz)
  rw [show -z + 1 = 1 - z by ring] at hr
  have href := Gamma_mul_Gamma_one_sub z
  rw [hr, hs] at href
  unfold gammaPair gap
  simp only [ofReal_zero, zero_add, zero_sub, ofReal_div, ofReal_mul]
  change (x : ℂ) * (Real.sinh (Real.pi * x) : ℂ) / Real.pi * (Gamma z * Gamma (-z)) = 1
  field_simp [Real.pi_ne_zero]
  field_simp [hn, I_ne_zero] at href
  dsimp [z] at href
  linear_combination href + ((x : ℂ) * (Real.sinh (Real.pi * x) : ℂ) *
    Gamma z * Gamma (-z)) * I_mul_I

/-- The shifted Gamma pair is continuous at the points used in the pinching
limit of Astra (G), by continuity of Gamma away from its poles. -/
theorem gammaPair_continuousAt {t x : ℝ} (h : 0 < t ∨ x ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => gammaPair p.1 p.2) (t, x) := by
  have hΓ (z : ℂ) (hz : 0 < z.re ∨ z.im ≠ 0) : ContinuousAt Gamma z := by
    rcases hz with hp | hi
    · exact gamma_continuousAt_of_re_pos hp
    · apply continuousAt_Gamma
      intro n hn
      have he := congrArg Complex.im hn
      simp at he
      exact hi he
  unfold gammaPair
  apply ContinuousAt.mul
  · exact (hΓ _ (by simpa using h)).comp (by fun_prop)
  · exact (hΓ _ (by simpa using h)).comp (by fun_prop)

/-- The Lebesgue integrand on the smallest-coordinate region after rescaling
in Astra (G), with the factor of two and the measure constants kept outside. -/
def rescaledKernel {n : ℕ} (t : ℝ) (u : ℝ) (v : Fin n → ℝ) : ℂ :=
  ((1 + u^2)⁻¹ : ℝ) * gammaPair (1 + t) (t * u) * gammaPair 1 (t * u)^(n+1) *
    (rho v : ℂ) * ∏ i, (gap (v i - t * u) : ℂ) * gammaPair t (v i) * gammaPair 1 (v i)^(n+1)

private theorem rho_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D ≥ 1, ∀ v : Fin n → ℝ, ‖(rho v : ℂ)‖ ≤
      D * Real.exp ((Real.pi + δ) * n * ∑ i, |v i|) := by
  obtain ⟨D, _, hD⟩ := GustafsonShiftAux.pair_bounds hδ
  refine ⟨(max 1 D ^ n)^n, one_le_pow₀ (one_le_pow₀ (le_max_left _ _)), ?_⟩
  intro v
  simp only [rho, ofReal_prod]
  apply GustafsonShiftAux.triangular_product_bound v _ (le_max_left 1 D) (by positivity)
  intro i j _
  let x := v j - v i
  have he : GustafsonShiftAux.pairFactor ((x : ℂ) * I) = (gap x : ℂ) := by
    unfold GustafsonShiftAux.pairFactor GustafsonShiftAux.sineFactor gap
    push_cast
    rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    calc
      _ = -((x : ℂ) * (Real.sinh (Real.pi * x) : ℂ)) * (I * I) / (Real.pi : ℂ) := by ring
      _ = _ := by rw [I_mul_I]; ring
  change ‖(gap x : ℂ)‖ ≤ _
  rw [show |v i - v j| = |x| from abs_sub_comm _ _, ← he]
  have h := (hD ((x : ℂ) * I) (by simp [mul_re])).1
  simp only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- Astra (G), uniform domination after rescaling the smallest coordinate.
The bound retains the integrable Cauchy factor and the separated lower-rank decay. -/
theorem rescaledKernel_bound (n : ℕ) :
    ∃ M > 0, Integrable (fun p : ℝ × (Fin n → ℝ) =>
      M * (1 + p.1^2)⁻¹ * Real.exp (-(Real.pi / 2) * ∑ i, |p.2 i|)) ∧
      ∀ (t u : ℝ) (v : Fin n → ℝ), 0 < t → t ≤ 1 → (∀ i, |t * u| ≤ |v i|) →
        ‖rescaledKernel t u v‖ ≤
          M * (1 + u^2)⁻¹ * Real.exp (-(Real.pi / 2) * ∑ i, |v i|) := by
  let δ := Real.pi / (20 * ((n : ℝ) + 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : 20 * ((n : ℝ) + 2) * δ = Real.pi := by
    dsimp [δ]
    field_simp
  obtain ⟨C, hC, h⟩ := shifted_pair_bound hδ
  obtain ⟨D, hD, hρ⟩ := rho_bound n hδ
  simp only [norm_real, Real.norm_eq_abs] at hρ
  let M : ℝ := C * C^(n+1) * D * (4 * C * C^(n+1))^n
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_, ?_⟩
  · have htail := GustafsonShiftAux.integrable_exp_sum (n := n) 1
        (show 0 < Real.pi / 2 by positivity)
    simpa only [one_mul, MeasureTheory.Measure.volume_eq_prod] using
      (integrable_inv_one_add_sq.const_mul M).mul_prod htail
  intro t u v ht hT hv
  let g := -Real.pi + 2 * δ
  let x := t * u
  let s := ∑ i, |v i|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrow (y : ℝ) := norm_gammaPair_one_pow (fun z => h 1 z le_rfl (by norm_num)) (n+1) y
  simp only [Nat.cast_add, Nat.cast_one] at hrow
  have hhead := h (1 + t) x (by linarith) (by linarith)
  have htail :
      ‖∏ i, (gap (v i - x) : ℂ) * gammaPair t (v i) * gammaPair 1 (v i)^(n+1)‖ ≤
        (4 * C * C^(n+1))^n *
          Real.exp ((n : ℝ) * Real.pi * |x| + (2 * δ + g * (n+1)) * s) := by
    calc
      _ ≤ ∏ i : Fin n, (4 * C * C^(n+1)) *
          Real.exp (Real.pi * |x| + (2 * δ + g * (n+1)) * |v i|) := by
        rw [norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        rw [norm_mul]
        calc
          _ ≤ (4 * C * Real.exp (Real.pi * |x| + 2 * δ * |v i|)) *
              (C^(n+1) * Real.exp (g * (n+1) * |v i|)) :=
            mul_le_mul (coupling_bound h ht hT (hv i)) (hrow _) (norm_nonneg _) (by positivity)
          _ = _ := by
            rw [show Real.pi * |x| + (2 * δ + g * (n+1)) * |v i| =
              (Real.pi * |x| + 2 * δ * |v i|) + g * (n+1) * |v i| by ring, Real.exp_add]
            simp only [Real.exp_add]
            ring
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [mul_assoc (n : ℝ) Real.pi]
        simp only [mul_pow, s]
  have hcoeff (a : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ s) :
      (g * ((n : ℝ) + 2) + n * Real.pi) * a +
        ((Real.pi + δ) * n + (2 * δ + g * (n+1))) * s ≤ -(Real.pi / 2) * s := by
    -- The fixed Gamma pairs absorb the exponential growth from the gaps.
    have hdn : 0 ≤ (n : ℝ) * δ := by positivity
    have hc₁ : g * ((n : ℝ) + 2) + n * Real.pi ≤ 0 := by
      dsimp only [g]
      nlinarith only [hδeq, Real.pi_pos]
    have hc₂ : (Real.pi + δ) * n + (2 * δ + g * (n+1)) ≤ -(Real.pi / 2) := by
      dsimp only [g]
      nlinarith only [hδeq, Real.pi_pos, hdn, hδ]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hc₁ ha, mul_le_mul_of_nonneg_right hc₂ hv]
  calc
    ‖rescaledKernel t u v‖ ≤ (1 + u^2)⁻¹ * (C * Real.exp (g * |x|)) *
        (C^(n+1) * Real.exp (g * (n+1) * |x|)) *
        (D * Real.exp ((Real.pi + δ) * n * s)) *
        ((4 * C * C^(n+1))^n * Real.exp (n * Real.pi * |x| + (2 * δ + g * (n+1)) * s)) := by
      simp only [rescaledKernel, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (1 + u^2)⁻¹ by positivity)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hhead (by positivity))
          (hrow x) (norm_nonneg _) (by positivity)) (hρ v) (abs_nonneg _) (by positivity))
        htail (norm_nonneg _) (by positivity)
    _ = M * (1 + u^2)⁻¹ * Real.exp
        ((g * ((n : ℝ) + 2) + n * Real.pi) * |x| +
          ((Real.pi + δ) * n + (2 * δ + g * (n+1))) * s) := by
      dsimp only [M]
      rw [show (g * ((n : ℝ) + 2) + n * Real.pi) * |x| +
          ((Real.pi + δ) * n + (2 * δ + g * (n+1))) * s =
        g * |x| + g * (n+1) * |x| + (Real.pi + δ) * n * s +
          (n * Real.pi * |x| + (2 * δ + g * (n+1)) * s) by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hcoeff _ (abs_nonneg _) hs)) (by positivity)

end

end PathLaws.Whittaker.GustafsonAux
