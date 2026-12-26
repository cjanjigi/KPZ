module

public import PathLaws.Whittaker.BaxterExchange
public import PathLaws.Whittaker.KernelGrowth
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal

namespace PathLaws.Whittaker

noncomputable section

private theorem continuous_weighted_givental (N : ℕ) (b : TodaState N) (α : ℝ) :
    Continuous (fun τ : TodaState N =>
      Complex.exp (↑(α * trace τ)) * giventalIntegral N τ b) := by
  have hgiv := (givental_kernel_domain N).1.comp (continuous_id.prodMk
    (continuous_const (y := b)))
  exact Continuous.mul (by unfold trace; fun_prop) hgiv

private theorem norm_givental_zero (N : ℕ) (x : TodaState N) :
    ‖giventalIntegral N x 0‖ = (giventalIntegral N x 0).re :=
  le_antisymm ((givental_kernel_domain N).2 x 0) (Complex.re_le_norm _)

private theorem rowSpan_le_two_norm (N : ℕ) (x : TodaState N) :
    rowSpan x ≤ 2 * ‖x‖ := by
  have hb (i : Fin (N + 1)) : |x i| ≤ ‖x‖ := Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i
  have hsup : Finset.univ.sup' Finset.univ_nonempty x ≤ ‖x‖ :=
    Finset.sup'_le _ _ (fun i _ => (abs_le.mp (hb i)).2)
  have hinf : -‖x‖ ≤ Finset.univ.inf' Finset.univ_nonempty x :=
    Finset.le_inf' _ _ (fun i _ => (abs_le.mp (hb i)).1)
  unfold rowSpan
  linarith only [hsup, hinf]

private theorem weighted_givental_domain (N : ℕ) (x b : TodaState N)
    (y α : ℝ) (hα : 0 < α) :
    Integrable (fun τ =>
      baxterKernel N y x τ * (Complex.exp (↑(α * trace τ)) * giventalIntegral N τ b)) := by
  -- Astra (K) bounds the spatial factor in the weighted domain (12).
  obtain ⟨d, A, hA, hpoly⟩ : ∃ (d : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ τ : TodaState N, ‖giventalIntegral N τ b‖ ≤ A * (1 + ‖τ‖)^d := by
    cases N with
    | zero =>
        refine ⟨0, 1, zero_le_one, fun τ => ?_⟩
        rw [givental_rank_one]
        simp [Complex.norm_exp, Complex.mul_re]
    | succ N =>
        obtain ⟨C, hC, hCbound⟩ := givental_polynomial_gap_bound N
        let d := (N + 2) * (N + 1) / 2
        refine ⟨d, C * 2^d, by positivity, fun τ => ?_⟩
        have hspan : 0 ≤ rowSpan τ := sub_nonneg.mpr
          ((Finset.inf'_le τ (Finset.mem_univ 0)).trans (Finset.le_sup' τ (Finset.mem_univ 0)))
        have hgap : 0 ≤ rowGaps N τ := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
        calc
          _ ≤ (giventalIntegral (N + 1) τ 0).re := (givental_kernel_domain _).2 τ b
          _ ≤ C * (1 + rowSpan τ)^d * Real.exp (-rowGaps N τ) := hCbound τ
          _ ≤ C * (1 + rowSpan τ)^d := by
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hgap))
          _ ≤ C * (2 * (1 + ‖τ‖))^d := by
            apply mul_le_mul_of_nonneg_left _ hC.le
            apply pow_le_pow_left₀ (by positivity)
            linarith only [rowSpan_le_two_norm (N + 1) τ]
          _ = C * 2^d * (1 + ‖τ‖)^d := by rw [mul_pow, mul_assoc]
  apply baxter_weighted_domain N d y x α A hα _
    (continuous_weighted_givental N b α).aestronglyMeasurable
  exact ae_of_all _ fun τ => by
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpoly τ) (Real.exp_nonneg _)

private theorem weighted_givental_succ (N : ℕ) (x : TodaState (N + 1)) (a : TodaState N)
    (c α : ℝ) :
    Integrable (fun z => lambdaKernel N ((c : ℂ) - Complex.I * (α : ℂ)) x z *
      (Complex.exp (↑(α * trace z)) * giventalIntegral N z a)) ∧
    Complex.exp (↑(α * trace x)) * giventalIntegral (N + 1) x (Fin.snoc a c) =
      ∫ z, lambdaKernel N ((c : ℂ) - Complex.I * (α : ℂ)) x z *
        (Complex.exp (↑(α * trace z)) * giventalIntegral N z a) := by
  -- The two trace weights combine to the common shift on the upper row.
  have hshift (z : TodaState N) :
      lambdaKernel N ((c : ℂ) - Complex.I * (α : ℂ)) x z *
          (Complex.exp (↑(α * trace z)) * giventalIntegral N z a) =
        Complex.exp (↑(α * trace x)) * (lambdaKernel N c x z * giventalIntegral N z a) := by
    rw [← mul_assoc, ← mul_assoc]
    refine congrArg (· * giventalIntegral N z a) ?_
    simp only [lambdaKernel, ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_mul]
    apply congrArg Complex.exp
    linear_combination (norm := ring) -((α : ℂ) * ((trace x : ℂ) - trace z)) * Complex.I_mul_I
  simp_rw [hshift]
  obtain ⟨hi, he⟩ := givental_succ_lambda N x a c
  exact ⟨hi.const_mul _, by rw [he, integral_const_mul]⟩

private theorem norm_baxterKernel (N : ℕ) (y : ℝ) (x τ : TodaState N) :
    ‖baxterKernel N y x τ‖ = (baxterKernel N 0 x τ).re := by
  simp only [baxterKernel, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.ofReal_re, zero_sub,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem norm_lambdaKernel_shifted (N : ℕ) (c α : ℝ) (x : TodaState (N + 1))
    (z : TodaState N) :
    ‖lambdaKernel N ((c : ℂ) - Complex.I * (α : ℂ)) x z‖ =
      (lambdaKernel N (-(Complex.I * (α : ℂ))) x z).re := by
  have he : Complex.I * (-(Complex.I * (α : ℂ))) = (α : ℂ) := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  simp only [lambdaKernel, he, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.sub_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
    zero_sub, sub_zero, one_mul, neg_neg, zero_add]

private theorem baxter_lambda_norm_exchange (N : ℕ) (x : TodaState (N + 1))
    (z : TodaState N) (y c α : ℝ) (hα : 0 < α) :
    let w := (c : ℂ) - Complex.I * (α : ℂ)
    Integrable (fun τ => baxterKernel (N + 1) y x τ * lambdaKernel N w τ z) ∧
    Integrable (fun u => lambdaKernel N w x u * baxterKernel N y u z) ∧
    (∫ τ, ‖baxterKernel (N + 1) y x τ * lambdaKernel N w τ z‖) =
      Real.Gamma α * ∫ u, ‖lambdaKernel N w x u * baxterKernel N y u z‖ := by
  let w := (c : ℂ) - Complex.I * (α : ℂ)
  have hw : w.im < (y : ℂ).im := by simpa [w, Complex.mul_im] using neg_neg_of_pos hα
  obtain ⟨hleft, hright, _⟩ := baxter_lambda_exchange N x z y w hw
  refine ⟨hleft, hright, ?_⟩
  -- Absolute values remove the real phases. At zero phase both kernels are real.
  let w₀ := -(Complex.I * (α : ℂ))
  have hw₀ : w₀.im < (0 : ℂ).im := by simpa [w₀, Complex.mul_im] using neg_neg_of_pos hα
  obtain ⟨hl₀, hr₀, hex⟩ := baxter_lambda_exchange N x z 0 w₀ hw₀
  have hbim (τ : TodaState (N + 1)) : (baxterKernel (N + 1) 0 x τ).im = 0 := by
    simp only [baxterKernel, mul_zero, zero_mul, zero_sub, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  have hlim (u : TodaState N) : (baxterKernel N 0 u z).im = 0 := by
    simp only [baxterKernel, mul_zero, zero_mul, zero_sub, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  have hln (τ : TodaState (N + 1)) :
      ‖baxterKernel (N + 1) y x τ * lambdaKernel N w τ z‖ =
        (baxterKernel (N + 1) 0 x τ * lambdaKernel N w₀ τ z).re := by
    rw [norm_mul, norm_baxterKernel, norm_lambdaKernel_shifted, Complex.mul_re, hbim, zero_mul,
      sub_zero]
  have hrn (u : TodaState N) :
      ‖lambdaKernel N w x u * baxterKernel N y u z‖ =
        (lambdaKernel N w₀ x u * baxterKernel N 0 u z).re := by
    rw [norm_mul, norm_baxterKernel, norm_lambdaKernel_shifted, Complex.mul_re, hlim, mul_zero,
      sub_zero]
  have hs : Complex.I * (w₀ - 0) = (α : ℂ) := by
    simp only [w₀, sub_zero, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  change (∫ τ, ‖baxterKernel (N + 1) y x τ * lambdaKernel N w τ z‖) =
    Real.Gamma α * ∫ u, ‖lambdaKernel N w x u * baxterKernel N y u z‖
  simp_rw [hln, hrn]
  have hlre : (∫ τ, (baxterKernel (N + 1) 0 x τ * lambdaKernel N w₀ τ z).re) =
      (∫ τ, baxterKernel (N + 1) 0 x τ * lambdaKernel N w₀ τ z).re := integral_re hl₀
  have hrre : (∫ u, (lambdaKernel N w₀ x u * baxterKernel N 0 u z).re) =
      (∫ u, lambdaKernel N w₀ x u * baxterKernel N 0 u z).re := integral_re hr₀
  rw [hlre, hrre, hex, hs, Complex.Gamma_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem baxter_weighted_row_fubini (N : ℕ) (x : TodaState (N + 1)) (a : TodaState N)
    (y c α : ℝ) (hα : 0 < α) :
    let w := (c : ℂ) - Complex.I * (α : ℂ)
    let f := fun z : TodaState N => Complex.exp (↑(α * trace z)) * giventalIntegral N z a
    Integrable (fun p : TodaState (N + 1) × TodaState N =>
      (baxterKernel (N + 1) y x p.1 * lambdaKernel N w p.1 p.2) * f p.2) (volume.prod volume) ∧
    Integrable (fun p : TodaState N × TodaState N =>
      (lambdaKernel N w x p.1 * baxterKernel N y p.1 p.2) * f p.2) (volume.prod volume) := by
  let w := (c : ℂ) - Complex.I * (α : ℂ)
  let w₀ := -(Complex.I * (α : ℂ))
  let f := fun z : TodaState N => Complex.exp (↑(α * trace z)) * giventalIntegral N z a
  let f₀ := fun z : TodaState N => Complex.exp (↑(α * trace z)) * giventalIntegral N z 0
  let F := fun p : TodaState (N + 1) × TodaState N =>
    (baxterKernel (N + 1) y x p.1 * lambdaKernel N w p.1 p.2) * f p.2
  let G := fun p : TodaState N × TodaState N =>
    (lambdaKernel N w x p.1 * baxterKernel N y p.1 p.2) * f p.2
  have hf : Continuous f := continuous_weighted_givental N a α
  have hF : Continuous F := by dsimp [F]; unfold baxterKernel lambdaKernel trace; fun_prop
  have hG : Continuous G := by dsimp [G]; unfold baxterKernel lambdaKernel trace; fun_prop
  have hrow₀ (τ : TodaState (N + 1)) :
      Integrable (fun z => lambdaKernel N w₀ τ z * f₀ z) ∧
      Complex.exp (↑(α * trace τ)) * giventalIntegral (N + 1) τ 0 =
        ∫ z, lambdaKernel N w₀ τ z * f₀ z := by
    have hzero : Fin.snoc (0 : TodaState N) (0 : ℝ) = (0 : TodaState (N + 1)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simpa only [Complex.ofReal_zero, zero_sub, hzero, w₀, f₀] using
      weighted_givental_succ N τ 0 0 α
  have hf₀norm (z : TodaState N) : ‖f₀ z‖ = (f₀ z).re := by
    simp only [f₀, ← Complex.ofReal_exp, norm_mul, norm_givental_zero, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfnorm (z : TodaState N) : ‖f z‖ ≤ ‖f₀ z‖ := by
    rw [show ‖f z‖ = ‖Complex.exp (↑(α * trace z))‖ * ‖giventalIntegral N z a‖ from norm_mul _ _,
      show ‖f₀ z‖ = _ from norm_mul _ _, norm_givental_zero]
    exact mul_le_mul_of_nonneg_left ((givental_kernel_domain N).2 z a) (norm_nonneg _)
  have hlambda_im (τ : TodaState (N + 1)) (z : TodaState N) :
      (lambdaKernel N w₀ τ z).im = 0 := by
    have he : Complex.I * w₀ = (α : ℂ) := by
      simp only [w₀, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    simp only [lambdaKernel, he, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  -- Tonelli in the lower row uses the zero-spectrum Givental recursion.
  have hpoint (τ : TodaState (N + 1)) (z : TodaState N) :
      ‖F (τ, z)‖ ≤ ‖baxterKernel (N + 1) y x τ‖ * (lambdaKernel N w₀ τ z * f₀ z).re := by
    dsimp only [F]
    rw [norm_mul, norm_mul, mul_assoc, Complex.mul_re, hlambda_im, zero_mul, sub_zero,
      ← hf₀norm, ← norm_lambdaKernel_shifted N c α τ z]
    gcongr
    exact hfnorm z
  have hslice (τ : TodaState (N + 1)) :
      Integrable (fun z => F (τ, z)) := by
    have hi := ((hrow₀ τ).1.re).const_mul ‖baxterKernel (N + 1) y x τ‖
    exact hi.mono' (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ (hpoint τ))
  have hFint : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨ae_of_all _ hslice, ?_⟩
    refine (weighted_givental_domain (N + 1) x 0 y α hα).norm.mono'
      hF.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine ae_of_all _ fun τ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ z, ‖baxterKernel (N + 1) y x τ‖ * (lambdaKernel N w₀ τ z * f₀ z).re :=
        integral_mono (hslice τ).norm
          ((hrow₀ τ).1.re.const_mul _) (hpoint τ)
      _ = _ := by
        have hre : (∫ z, (lambdaKernel N w₀ τ z * f₀ z).re) =
            (∫ z, lambdaKernel N w₀ τ z * f₀ z).re := integral_re (hrow₀ τ).1
        rw [integral_const_mul, hre, ← (hrow₀ τ).2,
          norm_mul, norm_mul, norm_givental_zero]
        simp only [← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨hFint, (integrable_prod_iff' hG.aestronglyMeasurable).2 ⟨?_, ?_⟩⟩
  -- At fixed bottom row the zero-phase exchange transports the absolute marginal.
  · exact ae_of_all _ fun z =>
      (baxter_lambda_norm_exchange N x z y c α hα).2.1.mul_const (f z)
  · have hscaled : Integrable (fun z : TodaState N => (Real.Gamma α)⁻¹ * ∫ τ, ‖F (τ, z)‖) :=
      hFint.norm.integral_prod_right.const_mul (Real.Gamma α)⁻¹
    exact hscaled.congr (ae_of_all _ fun z => by
      change (Real.Gamma α)⁻¹ * (∫ τ, ‖F (τ, z)‖) = ∫ u, ‖G (u, z)‖
      have he := (baxter_lambda_norm_exchange N x z y c α hα).2.2
      have hΓ := (Real.Gamma_pos_of_pos hα).ne'
      dsimp only [F, G]
      simp_rw [norm_mul (_ * _) (f _), integral_mul_const]
      rw [he]
      field_simp
      exact mul_comm _ _)

private theorem baxter_rank_one_euler (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun t : ℝ => Complex.exp (s * (t : ℂ) - ↑(Real.exp t))) ∧
    (∫ t : ℝ, Complex.exp (s * (t : ℂ) - ↑(Real.exp t))) = Complex.Gamma s := by
  -- The endpoint substitution v = exp(t) exposes Euler's Gamma integrand.
  let g : ℝ → ℂ := fun v => (Real.exp (-v) : ℂ) * (v : ℂ) ^ (s - 1)
  have he (t : ℝ) :
      Complex.exp (s * (t : ℂ) - ↑(Real.exp t)) = Real.exp t • g (Real.exp t) := by
    rw [Complex.real_smul, Complex.ofReal_exp]
    change _ = Complex.exp (t : ℂ) * ((Real.exp (-(Real.exp t)) : ℂ) *
      (Real.exp t : ℂ) ^ (s - 1))
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_neg]
    simp only [← Complex.exp_add]
    exact congrArg Complex.exp (by rw [Complex.ofReal_exp]; ring)
  simp_rw [he]
  exact ⟨(integrable_comp_exp g).2 (Complex.GammaIntegral_convergent hs),
    (integral_comp_exp g).trans (Complex.Gamma_eq_integral hs).symm⟩

private theorem baxter_eigen_rank_one (x b : TodaState 0) (y α : ℝ) (hα : 0 < α) :
    Integrable (fun τ => baxterKernel 0 y x τ *
      (Complex.exp (↑(α * trace τ)) * giventalIntegral 0 τ b)) ∧
    (∫ τ, baxterKernel 0 y x τ *
      (Complex.exp (↑(α * trace τ)) * giventalIntegral 0 τ b)) =
    Complex.Gamma ((α : ℂ) + Complex.I * ↑(b 0 - y)) *
      (Complex.exp (↑(α * trace x)) * giventalIntegral 0 x b) := by
  refine ⟨weighted_givental_domain 0 x b y α hα, ?_⟩
  let s := (α : ℂ) + Complex.I * ↑(b 0 - y)
  let f : ℝ → ℂ := fun t => Complex.exp (s * (t : ℂ) - ↑(Real.exp t))
  let K := Complex.exp (↑(α * trace x)) * giventalIntegral 0 x b
  have hs : 0 < s.re := by simpa [s, Complex.mul_re] using hα
  -- Translate the sole coordinate by x₁ and separate the output phase.
  have he (τ : TodaState 0) : baxterKernel 0 y x τ *
      (Complex.exp (↑(α * trace τ)) * giventalIntegral 0 τ b) =
      K * (∏ i : Fin 1, f (τ i - x i)) := by
    have hsum (g : Fin (0 + 1) → ℝ) : ∑ i, g i = g 0 := Fin.sum_univ_one g
    simp only [Fin.prod_univ_one, baxterKernel, trace, hsum, Finset.sum_of_isEmpty,
      add_zero, givental_rank_one, f, K, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    exact congrArg Complex.exp (by dsimp [s]; push_cast; ring)
  simp_rw [he, integral_const_mul]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin 1) (t : ℝ) => f (t - x i)),
    Fin.prod_univ_one]
  have htranslate : (∫ t : ℝ, f (t - x 0)) = ∫ t, f t := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ)
      (-x 0)).integral_comp (MeasurableEquiv.addRight (-x 0)).measurableEmbedding f
  rw [htranslate, (baxter_rank_one_euler s hs).2, mul_comm]

/-- The Baxter eigenvalue on the common shifted spectral row, Kozlowski's
`Proposition relation de recurrence fcts vp` and Astra (12). -/
theorem baxter_eigen (N : ℕ) (x b : TodaState N) (y α : ℝ) (hα : 0 < α) :
    let f := fun τ : TodaState N => Complex.exp (↑(α * trace τ)) * giventalIntegral N τ b
    Integrable (fun τ => baxterKernel N y x τ * f τ) ∧
      (∫ τ, baxterKernel N y x τ * f τ) =
        (∏ i, Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - y))) * f x := by
  induction N with
  | zero =>
      -- The rank-one row reduces to the endpoint Euler integral.
      rw [Fin.prod_univ_one (fun i : Fin 1 => Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - y)))]
      exact baxter_eigen_rank_one x b y α hα
  | succ N ih =>
      refine ⟨weighted_givental_domain (N + 1) x b y α hα, ?_⟩
      let a : TodaState N := fun j => b j.castSucc
      let c : ℝ := b (Fin.last (N + 1))
      let w := (c : ℂ) - Complex.I * (α : ℂ)
      let f := fun z : TodaState N => Complex.exp (↑(α * trace z)) * giventalIntegral N z a
      let F := fun τ z => (baxterKernel (N + 1) y x τ * lambdaKernel N w τ z) * f z
      let G := fun u z => (lambdaKernel N w x u * baxterKernel N y u z) * f z
      let Γ := Complex.Gamma ((α : ℂ) + Complex.I * ↑(c - y))
      let P := ∏ i, Complex.Gamma ((α : ℂ) + Complex.I * ↑(a i - y))
      have hb : Fin.snoc a c = b := Fin.snoc_init_self b
      have hw : w.im < (y : ℂ).im := by simpa [w, Complex.mul_im] using neg_neg_of_pos hα
      have hΓ : Complex.Gamma (Complex.I * (w - y)) = Γ := by
        apply congrArg Complex.Gamma
        dsimp [w]
        push_cast
        linear_combination (norm := ring) -(α : ℂ) * Complex.I_mul_I
      -- Split off the lower row and justify both changes of integration order.
      obtain ⟨hF, hG⟩ := baxter_weighted_row_fubini N x a y c α hα
      have hrow (τ : TodaState (N + 1)) :
          Complex.exp (↑(α * trace τ)) * giventalIntegral (N + 1) τ b =
            ∫ z, lambdaKernel N w τ z * f z := by
        rw [← hb]
        exact (weighted_givental_succ N τ a c α).2
      have hex (z : TodaState N) : (∫ τ, F τ z) = Γ * ∫ u, G u z := by
        simp only [F, G, integral_mul_const]
        rw [(baxter_lambda_exchange N x z y w hw).2.2, hΓ, mul_assoc]
      -- Move the Baxter operator through the shifted row and apply the induction hypothesis.
      calc
        _ = ∫ τ, ∫ z, F τ z := by
          simp_rw [hrow, F, mul_assoc, integral_const_mul]
        _ = ∫ z, ∫ τ, F τ z := integral_integral_swap hF
        _ = Γ * ∫ z, ∫ u, G u z := by simp_rw [hex, integral_const_mul]
        _ = Γ * ∫ u, ∫ z, G u z := by rw [← integral_integral_swap hG]
        _ = Γ * ∫ u, lambdaKernel N w x u * (P * f u) := by
          have hinner (u : TodaState N) :
              (∫ z, baxterKernel N y u z * f z) = P * f u := (ih u a).2
          simp_rw [G, mul_assoc, integral_const_mul, hinner]
        _ = (P * Γ) * (Complex.exp (↑(α * trace x)) * giventalIntegral (N + 1) x b) := by
          simp_rw [mul_left_comm (lambdaKernel N w x _), integral_const_mul, ← hrow]
          ring
        _ = _ := by rw [Fin.prod_univ_castSucc]

end

end PathLaws.Whittaker
