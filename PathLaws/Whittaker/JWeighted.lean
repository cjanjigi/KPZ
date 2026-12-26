module

public import PathLaws.Whittaker.BarnesFirst
public import PathLaws.Whittaker.SMixedAux
public import PathLaws.Whittaker.JTest

@[expose] public section

open Complex MeasureTheory
open PathLaws.Polymer.OCY
open scoped BigOperators

namespace PathLaws.Whittaker

noncomputable section

/-- The spectral kernel in Astra (25) after expanding the weighted square, with the
test factors omitted. -/
private def jWeightedKernel (N : ℕ) (L α : ℝ) (hL : 0 < L) (b b' : TodaState N)
    (u : ℝ) (w : TodaState (N + 1)) : ℂ :=
  (jWeight N L hL w : ℂ) * (Complex.exp (I * ↑(u * trace w)) *
    (gammaProduct α w b * star (gammaProduct α w b')))

private lemma gamma_conj_affine (a x : ℝ) :
    star (Gamma ((a : ℂ) + I * ↑x)) = Gamma ((a : ℂ) - I * ↑x) := by
  rw [Complex.star_def, ← Gamma_conj]
  simp [sub_eq_add_neg]

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm, Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]

private lemma jWeightedKernel_eq (N : ℕ) (L α : ℝ) (hL : 0 < L) (b b' : TodaState N)
    (u : ℝ) (w : TodaState (N + 1)) :
    let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
    let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
    jWeightedKernel N L α hL b b' u w =
      Complex.exp (I * ↑(u * trace w)) * gustafsonNumerator A B w /
        (Gamma L ^ 2) ^ (N + 2) := by
  dsimp only
  have hΓ : Gamma (L : ℂ) * star (Gamma (L : ℂ)) = Gamma L ^ 2 := by
    rw [Complex.Gamma_ofReal]
    simp [pow_two]
  have hnorm (i : Fin (N + 2)) :
      (((‖Gamma ((L : ℂ) + I * w i)‖ / ‖Gamma (L : ℂ)‖) ^ 2 : ℝ) : ℂ) =
        (Gamma ((L : ℂ) + I * w i) * Gamma ((L : ℂ) - I * w i)) / Gamma L ^ 2 := by
    rw [div_pow, ofReal_div, ofReal_norm_sq, ofReal_norm_sq, hΓ, gamma_conj_affine]
  have hplus (x y : ℝ) : (α : ℂ) - I * y + I * x = (α : ℂ) + I * ↑(x - y) := by
    push_cast
    ring
  have hminus (x y : ℝ) : (α : ℂ) + I * y - I * x = (α : ℂ) - I * ↑(x - y) := by
    push_cast
    ring
  have hnum :
      gustafsonNumerator (Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ))
        (Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)) w =
      (∏ i, Gamma ((L : ℂ) + I * w i) * Gamma ((L : ℂ) - I * w i)) *
        (gammaProduct α w b * star (gammaProduct α w b')) := by
    unfold gammaProduct gustafsonNumerator
    simp only [star_prod, gamma_conj_affine, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hplus, hminus]
    ring
  unfold jWeightedKernel jWeight
  simp only [ofReal_prod, hnorm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hnum]
  simp only [div_eq_mul_inv]
  ring

private lemma barnes_j_phase (u d L x y : ℝ) :
    Complex.exp ((u : ℂ) * (↑(d / 2 + L) + I * ↑y)) /
        ((1 + Real.exp u : ℝ) : ℂ) ^ (↑(d + 2 * L) + I * ↑(y - x)) =
      ((2 * Real.cosh (u / 2) : ℝ) : ℂ) ^ (↑(-2 * L : ℝ) : ℂ) *
        (Complex.exp (I * ↑(u / 2 * (x + y))) *
          ((2 * Real.cosh (u / 2) : ℝ) : ℂ) ^ (-↑d - I * ↑(y - x))) := by
  let c := 2 * Real.cosh (u / 2)
  have hc : 0 < c := mul_pos two_pos (Real.cosh_pos _)
  have he : 1 + Real.exp u = Real.exp (u / 2) * c := by
    simp only [c, Real.cosh_eq]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_add,
      ← Real.exp_add, ← Real.exp_add]
    rw [add_neg_cancel, Real.exp_zero, add_halves, add_comm]
  have hb : 0 < 1 + Real.exp u := by positivity
  have hlog : Real.log (1 + Real.exp u) = u / 2 + Real.log c := by
    rw [he, Real.log_mul (Real.exp_ne_zero _) hc.ne', Real.log_exp]
  change _ = (c : ℂ) ^ _ * (Complex.exp _ * (c : ℂ) ^ _)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'), ← ofReal_log hb.le, hlog,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne'),
    ← ofReal_log hc.le, ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma barnes_j_product (N : ℕ) (L α : ℝ) (b b' : TodaState N) :
    let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
    let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
    (∏ j, ∏ k, Gamma (A j + B k)) =
      gammaProduct (2 * α) b' b *
        (∏ j, Gamma (↑(L + α) - I * b j) * Gamma (↑(L + α) + I * b' j)) *
        Gamma (2 * (L : ℂ)) := by
  let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
  let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
  change (∏ j, ∏ k, Gamma (A j + B k)) = _
  have hrow (a : ℂ) : (∏ k, Gamma (a + B k)) =
      (∏ k : Fin (N + 1), Gamma (a + B k.castSucc)) * Gamma (a + L) := by
    rw [Fin.prod_univ_castSucc]
    simp only [B, Fin.snoc_last]
  rw [Fin.prod_univ_castSucc]
  simp only [hrow, A, B, Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_mul_distrib]
  have hcross (j k : Fin (N + 1)) :
      (α : ℂ) - I * b j + (↑α + I * b' k) = ↑(2 * α) + I * ↑(b' k - b j) := by
    push_cast
    ring
  have hleft (j : Fin (N + 1)) : (α : ℂ) - I * b j + L = ↑(L + α) - I * b j := by
    push_cast
    ring
  have hright (j : Fin (N + 1)) : (L : ℂ) + (↑α + I * b' j) = ↑(L + α) + I * b' j := by
    push_cast
    ring
  simp only [hcross, hleft, hright, gammaProduct]
  rw [Finset.prod_comm (f := fun j k : Fin (N + 1) =>
    Gamma (↑(2 * α) + I * ↑(b' k - b j))), two_mul (L : ℂ)]
  ring

private lemma barnes_j_sums (N : ℕ) (L α : ℝ) (b b' : TodaState N) :
    let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
    let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
    (∑ j, B j) = ↑((N + 1 : ℝ) * α + L) + I * ↑(trace b') ∧
      (∑ j, (A j + B j)) = ↑(2 * (N + 1 : ℝ) * α + 2 * L) +
        I * ↑(trace b' - trace b) := by
  let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
  let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
  change (∑ j, B j) = _ ∧ (∑ j, (A j + B j)) = _
  have hsumB : (∑ j, B j) = ↑((N + 1 : ℝ) * α + L) + I * ↑(trace b') := by
    rw [Fin.sum_univ_castSucc]
    simp only [B, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ofReal_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, trace]
    push_cast
    ring
  have hsumAB : (∑ j, (A j + B j)) =
      ↑(2 * (N + 1 : ℝ) * α + 2 * L) + I * ↑(trace b' - trace b) := by
    rw [Finset.sum_add_distrib, hsumB, Fin.sum_univ_castSucc]
    simp only [A, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← ofReal_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, trace]
    push_cast
    ring
  exact ⟨hsumB, hsumAB⟩

/-- Astra (25) follows from the first Barnes identity at the two spectral rows extended by
the positive parameter L. The weighted kernel is absolutely integrable at each pair. -/
private theorem integral_jWeightedKernel (N : ℕ) (L α : ℝ) (hL : 0 < L) (hα : 0 < α)
    (b b' : TodaState N) (u : ℝ) :
    Integrable (jWeightedKernel N L α hL b b' u) (sklyaninMeasure (N + 1)) ∧
      (∫ w, jWeightedKernel N L α hL b b' u w ∂sklyaninMeasure (N + 1)) =
        (jBeta L hL u : ℂ) * jAmp N L α b b' u * gammaProduct (2 * α) b' b := by
  let A : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) - I * b j) (L : ℂ)
  let B : Fin (N + 2) → ℂ := Fin.snoc (fun j => (α : ℂ) + I * b' j) (L : ℂ)
  have hA : ∀ j, 0 < (A j).re := Fin.lastCases
    (by simpa only [A, Fin.snoc_last, ofReal_re] using hL)
    (fun j => by simpa [A] using hα)
  have hB : ∀ j, 0 < (B j).re := Fin.lastCases
    (by simpa only [B, Fin.snoc_last, ofReal_re] using hL)
    (fun j => by simpa [B] using hα)
  obtain ⟨hi, hI⟩ := barnes_first (N + 1) A B hA hB u
  have hkernel (w : TodaState (N + 1)) :
      jWeightedKernel N L α hL b b' u w =
        Complex.exp (I * ↑(u * trace w)) * gustafsonNumerator A B w /
          (Gamma L ^ 2) ^ (N + 2) := jWeightedKernel_eq N L α hL b b' u w
  refine ⟨(hi.div_const _).congr (ae_of_all _ fun w => (hkernel w).symm), ?_⟩
  simp_rw [hkernel]
  rw [integral_div, hI]
  -- Separate the original rectangle, the two cross products and the cutoff pair.
  have hprod := barnes_j_product N L α b b'
  obtain ⟨hsumB, hsumAB⟩ := barnes_j_sums N L α b b'
  change (∏ j, ∏ k, Gamma (A j + B k)) = _ at hprod
  change (∑ j, B j) = _ at hsumB
  change (∑ j, (A j + B j)) = _ at hsumAB
  -- The base is positive, so the complex powers use the real logarithm.
  have hphase := barnes_j_phase u (2 * (N + 1 : ℝ) * α) L (trace b) (trace b')
  rw [show 2 * (N + 1 : ℝ) * α / 2 = (N + 1 : ℝ) * α by ring] at hphase
  rw [hprod, hsumB, hsumAB, hphase]
  have hc : 0 ≤ 2 * Real.cosh (u / 2) := (mul_pos two_pos (Real.cosh_pos _)).le
  have hbeta : (↑(Complex.Gamma (2 * (L : ℂ)) / Complex.Gamma L ^ 2).re : ℂ) =
      Complex.Gamma (2 * (L : ℂ)) / Complex.Gamma L ^ 2 := by
    have hcast : 2 * (L : ℂ) = ((2 * L : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Gamma_ofReal, Gamma_ofReal, ← ofReal_pow, ← ofReal_div, ofReal_re]
  have hBeta : (jBeta L hL u : ℂ) = (Gamma (2 * (L : ℂ)) / Gamma L ^ 2) *
      ((2 * Real.cosh (u / 2) : ℝ) : ℂ) ^ (↑(-2 * L : ℝ) : ℂ) := by
    unfold jBeta
    rw [ofReal_mul, hbeta]
    exact congrArg (_ * ·) (ofReal_cpow hc (-2 * L))
  rw [hBeta]
  unfold jAmp
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ (Gamma L ^ 2) (N + 1)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


local notation:max "Input " N:arg => TodaState N × ℝ
local notation:max "Output " N:arg => TodaState (N + 1)

private lemma continuous_gamma_of_re_pos {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hp : ∀ x, 0 < (f x).re) : Continuous (fun x => Gamma (f x)) :=
  continuousOn_univ.mp (contDiffOn_gamma_positive.continuousOn.comp hf.continuousOn
    (fun x _ => hp x))

private lemma continuous_jWeight (N : ℕ) (L : ℝ) (hL : 0 < L) :
    Continuous (jWeight N L hL) := by
  unfold jWeight
  apply continuous_finsetProd _ fun i _ => ?_
  exact (((continuous_gamma_of_re_pos (f := fun w : Output N => (L : ℂ) + I * w i)
    (by fun_prop) (fun _ => by simpa using hL)).norm.div_const _).pow 2)

private lemma continuous_jAmp_diagonal (N : ℕ) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) :
    Continuous (fun b : TodaState N => jAmp N L α b b 0) := by
  unfold jAmp
  simp only [zero_div, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Real.cosh_zero, mul_one, sub_self, sub_zero]
  apply Continuous.const_mul
  apply continuous_finsetProd _ fun i _ => ?_
  refine ((continuous_gamma_of_re_pos (f := fun b : TodaState N => ↑(L + α) - I * b i)
    (by fun_prop) (fun _ => by simpa using add_pos hL hα)).mul
    (continuous_gamma_of_re_pos (f := fun b : TodaState N => ↑(L + α) + I * b i)
      (by fun_prop) (fun _ => by simpa using add_pos hL hα))).div_const _

private lemma jWeight_nonneg (N : ℕ) (L : ℝ) (hL : 0 < L) (w : Output N) :
    0 ≤ jWeight N L hL w := by
  unfold jWeight
  exact Finset.prod_nonneg fun _ _ => sq_nonneg _

private lemma continuous_jPair (N : ℕ) (R : Input N → ℂ) (hR : Continuous R)
    (L α : ℝ) (hL : 0 < L) (hα : 0 < α) :
    Continuous (fun z : Output N × (Input N × Input N) =>
      (R z.2.1 * star (R z.2.2)) *
        jWeightedKernel N L α hL z.2.1.1 z.2.2.1 (z.2.1.2 - z.2.2.2) z.1) := by
  have hγ := continuous_gammaProduct (n := N + 2) (m := N + 1) hα
  have hγ₁ := hγ.comp (show Continuous (fun z : Output N × (Input N × Input N) =>
      (z.1, z.2.1.1)) by fun_prop)
  have hγ₂ := hγ.comp (show Continuous (fun z : Output N × (Input N × Input N) =>
      (z.1, z.2.2.1)) by fun_prop)
  have hW := (continuous_jWeight N L hL).comp
    (continuous_fst (Y := Input N × Input N))
  unfold jWeightedKernel trace
  fun_prop

private lemma integrable_jPair (N : ℕ) (R : Input N → ℂ) (hR : productTest N R)
    (L α : ℝ) (hL : 0 < L) (hα : 0 < α)
    [IsLocallyFiniteMeasure (spectralProduct N)] [SFinite (sklyaninMeasure (N + 1))]
    [SFinite (spectralProduct N)] :
    Integrable (fun z : Output N × (Input N × Input N) =>
      (R z.2.1 * star (R z.2.2)) *
        jWeightedKernel N L α hL z.2.1.1 z.2.2.1 (z.2.1.2 - z.2.2.2) z.1)
      ((sklyaninMeasure (N + 1)).prod ((spectralProduct N).prod (spectralProduct N))) := by
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let F (w : Output N) (p : Input N × Input N) := (R p.1 * star (R p.2)) *
    jWeightedKernel N L α hL p.1.1 p.2.1 (p.1.2 - p.2.2) w
  let D (p : Input N) (w : Output N) := jWeight N L hL w * ‖gammaProduct α w p.1‖ ^ 2
  let E (p : Input N) : ℝ :=
    ((jBeta L hL 0 : ℂ) * jAmp N L α p.1 p.1 0 * gammaProduct (2 * α) p.1 p.1).re
  change Integrable (fun z => F z.1 z.2) (μ.prod (ν.prod ν))
  have hc := continuous_jPair N R hR.2.1.continuous L α hL hα
  change Continuous (fun z : Output N × (Input N × Input N) => F z.1 z.2) at hc
  have hslice (p : Input N × Input N) : Integrable (fun w => F w p) μ :=
    ((integral_jWeightedKernel N L α hL hα p.1.1 p.2.1 _).1.const_mul _)
  -- Barnes on the diagonal gives the absolute mass of each squared kernel.
  have hD (p : Input N) :
      Integrable (D p) μ ∧ (∫ w, D p w ∂μ) = E p := by
    have he (w : Output N) : jWeightedKernel N L α hL p.1 p.1 0 w = (D p w : ℂ) := by
      simp only [jWeightedKernel, D, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul, ofReal_mul, ofReal_norm_sq]
    obtain ⟨hi, hI⟩ := integral_jWeightedKernel N L α hL hα p.1 p.1 0
    have hi' : Integrable (fun w => (D p w : ℂ)) μ := hi.congr (ae_of_all _ he)
    simp_rw [he] at hI
    rw [integral_complex_ofReal] at hI
    exact ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using hi'.re,
      by simpa only [ofReal_re] using congrArg Complex.re hI⟩
  have hEc : Continuous E := by
    have ha := (continuous_jAmp_diagonal N L α hL hα).comp
      (continuous_fst (Y := ℝ))
    have hg := (continuous_gammaProduct (n := N + 1) (m := N + 1)
      (show 0 < 2 * α by positivity)).comp
      (show Continuous (fun p : Input N => (p.1, p.1)) by fun_prop)
    unfold E
    fun_prop
  have hRnorm : Integrable (fun p => ‖R p‖) ν :=
    (hR.2.1.continuous.integrable_of_hasCompactSupport hR.1).norm
  have hRE : Integrable (fun p => ‖R p‖ * E p) ν :=
    (hR.2.1.continuous.norm.mul hEc).integrable_of_hasCompactSupport hR.1.norm.mul_right
  have hmajor : Integrable (fun p : Input N × Input N =>
      (‖R p.1‖ * E p.1 * ‖R p.2‖ + ‖R p.1‖ * (‖R p.2‖ * E p.2)) / 2)
      (ν.prod ν) :=
    ((hRE.mul_prod hRnorm).add (hRnorm.mul_prod hRE)).div_const _
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨ae_of_all _ hslice, hmajor.mono' hc.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  let M (w : Output N) := (‖R p.1‖ * ‖R p.2‖) * ((D p.1 w + D p.2 w) / 2)
  have hM : Integrable M μ := (((hD p.1).1.add (hD p.2).1).div_const _).const_mul _
  -- Bound the mixed product by the arithmetic mean of the two diagonal squares.
  calc
    (∫ w, ‖F w p‖ ∂μ) ≤ ∫ w, M w ∂μ := by
      apply integral_mono (hslice p).norm hM
      intro w
      have hw := jWeight_nonneg N L hL w
      have hphase : ‖Complex.exp (I * ↑((p.1.2 - p.2.2) * trace w))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      simp only [F, jWeightedKernel, norm_mul, norm_star, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw, hphase, one_mul, M, D]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_add, mul_div_assoc]
      have hsq := sq_nonneg (‖gammaProduct α w p.1.1‖ - ‖gammaProduct α w p.2.1‖)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) hw
    _ = _ := by
      simp only [M, integral_const_mul, integral_div, integral_add (hD p.1).1 (hD p.2).1,
        (hD p.1).2, (hD p.2).2]
      ring

private lemma spectralProduct_locallyFinite_j (N : ℕ) :
    IsLocallyFiniteMeasure (spectralProduct N) := by
  have : IsLocallyFiniteMeasure (sklyaninMeasure N) :=
    ⟨fun a => ⟨Metric.closedBall a 1, Metric.closedBall_mem_nhds a zero_lt_one,
      (sklyanin_measure_properties N).2.1 _ (isCompact_closedBall a 1)⟩⟩
  unfold spectralProduct
  infer_instance

/-- Absolute regularized weighted norm formula, Astra (25), replacing the moving-pole step
in Kozlowski's `Prop charactere isometrique J`. -/
theorem j_weighted_norm (N : ℕ) (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (L α : ℝ) (hL : 0 < L) (hα : 0 < α) :
    ∃ hi : ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N),
    let W := fun w => jWeight N L hL w * ‖jTransform N R α hi w‖^2
    let Q := fun p : (TodaState N × ℝ) × (TodaState N × ℝ) =>
      R p.1 * star (R p.2) * ↑(jBeta L hL (p.1.2 - p.2.2)) *
        jAmp N L α p.1.1 p.2.1 (p.1.2 - p.2.2) * gammaProduct (2 * α) p.2.1 p.1.1
    Integrable W (sklyaninMeasure (N + 1)) ∧
    Integrable Q ((spectralProduct N).prod (spectralProduct N)) ∧
      ((∫ w, W w ∂sklyaninMeasure (N + 1)) : ℂ) =
        ∫ p, Q p ∂(spectralProduct N).prod (spectralProduct N) := by
  let hi := integrable_jIntegrand N R hR α hα
  refine ⟨hi, ?_⟩
  dsimp only
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let W (w : Output N) := jWeight N L hL w * ‖jTransform N R α hi w‖ ^ 2
  let Q (p : Input N × Input N) :=
    R p.1 * star (R p.2) * ↑(jBeta L hL (p.1.2 - p.2.2)) *
      jAmp N L α p.1.1 p.2.1 (p.1.2 - p.2.2) * gammaProduct (2 * α) p.2.1 p.1.1
  let F (z : Output N × (Input N × Input N)) := (R z.2.1 * star (R z.2.2)) *
    jWeightedKernel N L α hL z.2.1.1 z.2.2.1 (z.2.1.2 - z.2.2.2) z.1
  change Integrable W μ ∧ Integrable Q (ν.prod ν) ∧
    ((∫ w, W w ∂μ) : ℂ) = ∫ p, Q p ∂ν.prod ν
  let : SigmaFinite μ := (sklyanin_measure_properties (N + 1)).1
  let : IsLocallyFiniteMeasure ν := spectralProduct_locallyFinite_j N
  have hF : Integrable F (μ.prod (ν.prod ν)) := integrable_jPair N R hR L α hL hα
  -- Expand the weighted square as the product of the transform and its conjugate.
  have hleft (w : Output N) : (∫ p, F (w, p) ∂ν.prod ν) = (W w : ℂ) := by
    have hf (p : Input N × Input N) : F (w, p) = (jWeight N L hL w : ℂ) *
        (jIntegrand N R α w p.1 * star (jIntegrand N R α w p.2)) := by
      unfold F jWeightedKernel jIntegrand
      have hconj : star (Complex.exp (I * ↑(p.2.2 * trace w))) =
          (Complex.exp (I * ↑(p.2.2 * trace w)))⁻¹ := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
        simp [neg_mul]
      simp only [star_mul, hconj, ofReal_sub, sub_mul, mul_sub, Complex.exp_sub, div_eq_mul_inv]
      ring
    simp_rw [hf]
    rw [integral_const_mul, integral_prod_mul (μ := ν) (ν := ν) (jIntegrand N R α w)
      (fun p => star (jIntegrand N R α w p))]
    simp only [W, jTransform, ofReal_mul, ofReal_norm_sq, Complex.star_def, integral_conj, ν]
  -- Evaluate the inner spectral integral with the cutoff in the last parameter.
  have hright (p : Input N × Input N) : (∫ w, F (w, p) ∂μ) = Q p := by
    simp only [F, integral_const_mul, Q]
    have hb := (integral_jWeightedKernel N L α hL hα p.1.1 p.2.1 (p.1.2 - p.2.2)).2
    change (∫ w, jWeightedKernel N L α hL p.1.1 p.2.1 (p.1.2 - p.2.2) w ∂μ) = _ at hb
    rw [hb]
    ring
  have hW := hF.integral_prod_left
  simp_rw [hleft] at hW
  have hQ := hF.integral_prod_right
  simp_rw [hright] at hQ
  refine ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using hW.re, hQ, ?_⟩
  -- Fubini applies in both directions by absolute integrability of the joint pairing.
  calc
    _ = ∫ w, ∫ p, F (w, p) ∂ν.prod ν ∂μ := by simp_rw [hleft]
    _ = ∫ p, ∫ w, F (w, p) ∂μ ∂ν.prod ν :=
      (integral_prod F hF).symm.trans (integral_prod_symm F hF)
    _ = _ := by simp_rw [hright]

end

end PathLaws.Whittaker
