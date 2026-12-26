module

public import PathLaws.Whittaker.GustafsonPeriodicAux
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

open Complex Filter MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped BigOperators Interval Topology

namespace PathLaws.Whittaker

noncomputable section

open GustafsonPeriodicAux

private lemma horizontal_continuousOn (f : ℂ → ℂ)
    (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z) (y : ℝ) :
    ContinuousOn (fun x : ℝ => f (x + (y : ℂ) * I)) (Icc 1 2) := by
  intro x hx
  have hz : 0 < (x + (y : ℂ) * I).re := by simpa [mul_re] using zero_lt_one.trans_le hx.1
  have hc : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
    Complex.continuous_ofReal.add continuous_const
  exact (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (y : ℂ) * I)
    (hf _ hz).continuousAt hc.continuousAt).continuousWithinAt

private lemma periodic_segment (f : ℂ → ℂ)
    (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z)
    (hp : ∀ z, 0 < z.re → f (z + 1) = f z) (y : ℝ) :
    IntervalIntegrable (fun x : ℝ => f (x + (y : ℂ) * I)) volume 1 2 ∧
    IntervalIntegrable (fun x : ℝ => f x) volume 1 2 ∧
    (∫ x : ℝ in 1..2, f (x + (y : ℂ) * I)) = ∫ x : ℝ in 1..2, f x := by
  have hi (v : ℝ) : IntervalIntegrable (fun x : ℝ => f (x + (v : ℂ) * I)) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact horizontal_continuousOn f hf v
  refine ⟨hi y, by simpa using hi 0, ?_⟩
  have hd : DifferentiableOn ℂ f
      ([[((1 : ℂ)).re, (2 + (y : ℂ) * I).re]] ×ℂ
        [[((1 : ℂ)).im, (2 + (y : ℂ) * I).im]]) := by
    intro z hz
    have h : z.re ∈ Icc (1 : ℝ) 2 := by
      simpa [uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num), add_re, mul_re] using hz.1
    exact (hf z (by linarith only [h.1])).differentiableWithinAt
  have he := integral_boundary_rect_eq_zero_of_differentiableOn f 1 (2 + (y : ℂ) * I) hd
  simp only [one_re, one_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_im, I_re,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, ofReal_zero] at he
  norm_num at he
  have hp' (t : ℝ) : f (2 + (t : ℂ) * I) = f (1 + (t : ℂ) * I) := by
    rw [show (2 : ℂ) + (t : ℂ) * I = (1 + (t : ℂ) * I) + 1 by ring]
    exact hp _ (by simp [mul_re])
  simp_rw [hp'] at he
  exact (sub_eq_zero.mp (by linear_combination he)).symm

private def frequency (n : ℤ) : ℂ := -2 * Real.pi * I * n

private lemma exponential_periodic (n : ℤ) (z : ℂ) :
    exp (frequency n * (z + 1)) = exp (frequency n * z) := by
  rw [mul_add, mul_one, exp_add, show frequency n = ↑(-n) * (2 * Real.pi * I) by
    simp only [frequency, Int.cast_neg]; ring, exp_int_mul_two_pi_mul_I, mul_one]

private lemma fourier_segment (f : ℂ → ℂ) (y : ℝ)
    (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z)
    (hp : ∀ z, 0 < z.re → f (z + 1) = f z) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => exp (frequency n * x) * f (x + (y : ℂ) * I)) volume 1 2 ∧
    IntervalIntegrable (fun x : ℝ => exp (frequency n * x) * f x) volume 1 2 ∧
    (∫ x : ℝ in 1..2, exp (frequency n * x) * f (x + (y : ℂ) * I)) =
      exp (-(frequency n * ((y : ℂ) * I))) *
        ∫ x : ℝ in 1..2, exp (frequency n * x) * f x := by
  let g := fun z => exp (frequency n * z) * f z
  have hd (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ g z :=
    (show DifferentiableAt ℂ (fun z => exp (frequency n * z)) z by fun_prop).mul (hf z hz)
  have hgp (z : ℂ) (hz : 0 < z.re) : g (z + 1) = g z := by
    simp only [g, exponential_periodic, hp z hz]
  obtain ⟨hi, hi0, h⟩ := periodic_segment g hd hgp y
  have he (x : ℝ) : exp (frequency n * (((x : ℂ) + (y : ℂ) * I))) =
      exp (frequency n * ((y : ℂ) * I)) * exp (frequency n * x) := by
    rw [mul_add, exp_add, mul_comm]
  refine ⟨?_, hi0, ?_⟩
  · have hfun (x : ℝ) : (exp (frequency n * ((y : ℂ) * I)))⁻¹ * g (x + (y : ℂ) * I) =
        exp (frequency n * x) * f (x + (y : ℂ) * I) := by
      dsimp only [g]
      rw [he, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
    simpa only [hfun] using hi.const_mul (exp (frequency n * ((y : ℂ) * I)))⁻¹
  simp only [g, he, mul_assoc, intervalIntegral.integral_const_mul] at h
  rw [← h, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

private lemma weighted_segment_independent (f : ℂ → ℂ)
    (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z)
    (hp : ∀ z, 0 < z.re → f (z + 1) = f z)
    {D : ℝ} (hD : 0 < D) (M : ℕ)
    (hb : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → ‖f z‖ ≤ D * (1 + |z.im|)^M) :
    ∀ n : ℤ, n ≠ 0 →
      IntervalIntegrable (fun x : ℝ => exp (frequency n * x) * f x) volume 1 2 ∧
      (∫ x : ℝ in 1..2, exp (frequency n * x) * f x) = 0 := by
  intro n hn
  refine ⟨(fourier_segment f 0 hf hp n).2.1, ?_⟩
  let a := ∫ x : ℝ in 1..2, exp (frequency n * x) * f x
  have hbound (y : ℝ) : ‖a‖ ≤ D * (1 + |y|)^M * Real.exp (2 * Real.pi * n * y) := by
    have he (x : ℝ) : ‖exp (frequency n * x)‖ = 1 := by
      simp [Complex.norm_exp, frequency, mul_re, mul_im]
    have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 1) (b := 2) (f := fun x : ℝ => exp (frequency n * x) * f (x + (y : ℂ) * I))
      (C := D * (1 + |y|)^M) (by
        intro x hx
        have hx' : x ∈ Ioc (1 : ℝ) 2 := uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ hx
        rw [norm_mul, he, one_mul]
        simpa [mul_re, mul_im] using hb (x + (y : ℂ) * I) (by simpa [mul_re] using hx'.1.le)
          (by simpa [mul_re] using hx'.2))
    rw [(fourier_segment f y hf hp n).2.2, norm_mul, Complex.norm_exp] at hb'
    have he' : (-(frequency n * ((y : ℂ) * I))).re = -(2 * Real.pi * n * y) := by
      simp [frequency, mul_re, mul_im]
    rw [he'] at hb'
    have hb'' : Real.exp (-(2 * Real.pi * n * y)) * ‖a‖ ≤ D * (1 + |y|)^M := by
      convert hb' using 1; norm_num
    rw [mul_comm (Real.exp _) ‖a‖, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_neg] at hb''
    exact hb''
  -- Choose the direction in which this Fourier mode decays.
  let s : ℝ := if 0 < n then -1 else 1
  have hs : |s| = 1 := by by_cases h : 0 < n <;> simp [s, h]
  have hns : (n : ℝ) * s ≤ -1 := by
    dsimp [s]
    split_ifs with hp
    · have h : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      linarith
    · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ (-1 : ℤ) by omega)
      linarith
  have hrate : 2 * Real.pi * (n : ℝ) * s ≤ -1 := by
    have h := mul_le_mul_of_nonneg_left hns (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h, Real.pi_gt_three]
  have htail : ∀ᶠ t : ℝ in atTop, ‖a‖ ≤ D * (1 + t)^M * Real.exp (-t) :=
    (eventually_ge_atTop 0).mono fun t ht => by
      have h := hbound (s * t)
      rw [abs_mul, hs, one_mul, abs_of_nonneg ht] at h
      apply h.trans
      gcongr
      calc
        _ = (2 * Real.pi * (n : ℝ) * s) * t := by ring
        _ ≤ -1 * t := mul_le_mul_of_nonneg_right hrate ht
        _ = -t := by ring
  have htend : Tendsto (fun t : ℝ => D * (1 + t)^M * Real.exp (-t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h' := h.const_mul (D * Real.exp 1)
    rw [mul_zero] at h'
    apply h'.congr
    intro t
    change D * Real.exp 1 * ((1 + t)^M * Real.exp (-(1 + t))) = _
    rw [show -(1 + t) = -1 + -t by ring, Real.exp_add, Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos 1)]
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend htail)

private lemma periodic_constant (f : ℂ → ℂ)
    (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z)
    (hp : ∀ z, 0 < z.re → f (z + 1) = f z)
    {D : ℝ} (hD : 0 < D) (M : ℕ)
    (hb : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → ‖f z‖ ≤ D * (1 + |z.im|)^M) :
    ∃ C : ℂ, ∀ z, 0 < z.re → f z = C := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let C := ∫ x : ℝ in 1..2, f x
  have hline (y : ℝ) (x : ℝ) (hx : x ∈ Ioc (1 : ℝ) 2) :
      f (x + (y : ℂ) * I) = C := by
    let g := fun x : ℝ => f (x + (y : ℂ) * I)
    have he : g 1 = g (1 + 1) := by
      change f (1 + (y : ℂ) * I) = f (((1 + 1 : ℝ) : ℂ) + (y : ℂ) * I)
      rw [show (((1 + 1 : ℝ) : ℂ) + (y : ℂ) * I) = (1 + (y : ℂ) * I) + 1 by push_cast; ring]
      exact (hp _ (by simp [mul_re])).symm
    have hc : ContinuousOn g (Icc 1 (1 + 1)) := by
      convert horizontal_continuousOn f hf y using 1; norm_num
    let G : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨AddCircle.liftIoc 1 1 g, AddCircle.liftIoc_continuous he hc⟩
    have hcoeff (n : ℤ) : fourierCoeff G n =
        ∫ t : ℝ in 1..2, exp (frequency n * t) * g t := by
      have hlt : (1 : ℝ) < 1 + 1 := by norm_num
      rw [show (G : AddCircle (1 : ℝ) → ℂ) = AddCircle.liftIoc 1 1 g by rfl,
        fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
      simp only [show (1 : ℝ) + 1 - 1 = 1 by ring, one_smul,
        fourier_coe_apply, smul_eq_mul, Int.cast_neg, div_one]
      norm_num
      congr 1
      funext t
      congr 2
      dsimp [frequency]
      ring
    have hcoeff0 : fourierCoeff G 0 = C := by
      simpa [hcoeff, frequency, g, C] using (periodic_segment f hf hp y).2.2
    have hcoeffnz (n : ℤ) (hn : n ≠ 0) : fourierCoeff G n = 0 := by
      rw [hcoeff, show (∫ t : ℝ in 1..2, exp (frequency n * t) * g t) =
        exp (-(frequency n * ((y : ℂ) * I))) *
          ∫ t : ℝ in 1..2, exp (frequency n * t) * f t from (fourier_segment f y hf hp n).2.2,
        (weighted_segment_independent f hf hp hD M hb n hn).2, mul_zero]
    have hsum : Summable (fourierCoeff G) := summable_of_ne_finset_zero
      (s := {0}) fun n hn => hcoeffnz n (by simpa using hn)
    have hseries := (has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (1 : ℝ))).tsum_eq
    rw [tsum_eq_single 0 (fun n hn => by rw [hcoeffnz n hn, zero_smul]),
      hcoeff0, fourier_zero, smul_eq_mul, mul_one] at hseries
    simpa only [G, ContinuousMap.coe_mk, AddCircle.liftIoc_coe_apply
      (by convert hx using 1; norm_num : x ∈ Ioc (1 : ℝ) (1 + 1)), g] using hseries.symm
  -- Constancy on an open strip extends to the connected positive half-plane.
  let H := {z : ℂ | 0 < z.re}
  have ho : IsOpen H := isOpen_lt continuous_const continuous_re
  have han : AnalyticOnNhd ℂ f H :=
    (show DifferentiableOn ℂ f H from fun z hz => (hf z hz).differentiableWithinAt).analyticOnNhd ho
  have hstrip : IsOpen {z : ℂ | 1 < z.re ∧ z.re < 2} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hm : ∀ᶠ z : ℂ in 𝓝 (3 / 2 : ℂ), z ∈ {z : ℂ | 1 < z.re ∧ z.re < 2} :=
    hstrip.mem_nhds (by norm_num [div_re])
  have hnear : f =ᶠ[𝓝 (3 / 2 : ℂ)] fun _ => C :=
    hm.mono
      fun z hz => by
        rw [← re_add_im z]
        exact hline z.im z.re ⟨hz.1, hz.2.le⟩
  exact ⟨C, han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num [H, div_re]) hnear⟩

private lemma update_positive {r : ℕ} {A : Fin r → ℂ} (hA : ∀ j, 0 < (A j).re)
    (i : Fin r) {z : ℂ} (hz : 0 < z.re) :
    ∀ j, 0 < (Function.update A i z j).re := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hz
  · simpa only [Function.update_of_ne hj] using hA j

private lemma sum_positive {r : ℕ} [Nonempty (Fin r)] (A B : Fin r → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    0 < (∑ j, (A j + B j)).re := by
  rw [Complex.re_sum]
  exact Finset.sum_pos (fun j _ => add_pos (hA j) (hB j)) Finset.univ_nonempty

private lemma value_nonzero {r : ℕ} [Nonempty (Fin r)] (A B : Fin r → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    gustafsonValue A B ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun k _ =>
    Gamma_ne_zero_of_re_pos (add_pos (hA j) (hB k)))
    (Gamma_ne_zero_of_re_pos (sum_positive A B hA hB))

private def remainingSum {N : ℕ} (A B : Fin (N + 2) → ℂ) : ℂ :=
  B 0 + ∑ j : Fin (N + 1), (A j.succ + B j.succ)

private def remainingProduct {N : ℕ} (A B : Fin (N + 2) → ℂ) : ℂ :=
  ∏ j : Fin (N + 1), ∏ k, Gamma (A j.succ + B k)

private lemma remainingSum_pos {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    0 < (remainingSum A B).re := by
  simp only [remainingSum, add_re, re_sum]
  exact add_pos_of_pos_of_nonneg (hB 0) (Finset.sum_nonneg fun i _ => (add_pos (hA i.succ) (hB i.succ)).le)

private lemma sum_update {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ) :
    (∑ j, (Function.update A 0 z j + B j)) = z + remainingSum A B := by
  rw [Fin.sum_univ_succ]
  simp only [remainingSum, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), add_assoc]

private lemma value_update {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ) :
    gustafsonValue (Function.update A 0 z) B =
      ((∏ k, Gamma (z + B k)) * remainingProduct A B) / Gamma (z + remainingSum A B) := by
  rw [gustafsonValue, sum_update, Fin.prod_univ_succ]
  simp only [remainingProduct, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]

private lemma gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z fun m he => by
    have h := congrArg Complex.re he
    simp only [neg_re, natCast_re] at h
    linarith only [h, hz, Nat.cast_nonneg (α := ℝ) m]

private lemma value_differentiableAt {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re)
    (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun z => gustafsonValue (Function.update A 0 z) B) z := by
  simp_rw [value_update]
  have hd (b : ℂ) (hb : 0 < b.re) : DifferentiableAt ℂ (fun u => Gamma (u + b)) z := by
    simpa only [Function.comp_def, id_eq] using
      (gamma_diff (show 0 < (z + b).re from add_pos hz hb)).comp z
        (differentiableAt_id.add_const b)
  exact ((DifferentiableAt.fun_finsetProd fun k _ => hd _ (hB k)).mul_const _).div
    (hd _ (remainingSum_pos A B hA hB)) (Gamma_ne_zero_of_re_pos (add_pos hz (remainingSum_pos A B hA hB)))

private lemma value_shift {N : ℕ} (A B : Fin (N + 2) → ℂ) (hA : ∀ j, 0 < (A j).re)
    (hB : ∀ j, 0 < (B j).re) (z : ℂ) (hz : 0 < z.re) :
    gustafsonValue (Function.update A 0 (z + 1)) B =
      ((∏ k, (z + B k)) / (z + remainingSum A B)) * gustafsonValue (Function.update A 0 z) B := by
  have hΓ (b : ℂ) (hb : 0 < b.re) : Gamma (z + 1 + b) = (z + b) * Gamma (z + b) := by
    rw [show z + 1 + b = (z + b) + 1 by ring, Gamma_add_one (z + b) (ne_zero_of_re_pos (show 0 < (z + b).re from add_pos hz hb))]
  rw [value_update, value_update, hΓ _ (remainingSum_pos A B hA hB)]
  simp_rw [hΓ _ (hB _), Finset.prod_mul_distrib, div_eq_mul_inv, mul_inv]
  ring

private lemma inverted_value_bound {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    ∃ D > 0, ∃ M : ℕ, ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖(gustafsonValue (Function.update A 0 z) B)⁻¹‖ ≤
        D * (1 + |z.im|)^M * Real.exp (Real.pi / 2 * (N + 1 : ℕ) * |z.im|) := by
  let a := remainingSum A B
  obtain ⟨C, k, hC, hΓ⟩ := gamma_strip (1 + a.re) (2 + a.re)
    (by dsimp [a]; linarith only [remainingSum_pos A B hA hB]) 0
  obtain ⟨L, hL, hΓ'⟩ := translated_bound Gamma a 1 2 (-Real.pi / 2) C k hC.le
    (by simpa [iteratedDeriv_zero, div_mul_eq_mul_div] using hΓ)
  have hrecip (i : Fin (N + 2)) :
      ∃ D > 0, ∃ M : ℕ, ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
        ‖(Gamma (z + B i))⁻¹‖ ≤ D * (1 + |z.im|)^M * Real.exp (Real.pi / 2 * |z.im|) := by
    obtain ⟨E, m, hE, h⟩ := reciprocal_gamma_strip (1 + (B i).re) (2 + (B i).re)
    obtain ⟨D, hD, h'⟩ := translated_bound (fun u => (Gamma u)⁻¹) (B i) 1 2 (Real.pi / 2)
      E m hE.le (by simpa [div_mul_eq_mul_div] using h)
    exact ⟨D, hD, m, h'⟩
  choose D hD m hm using hrecip
  let P := ‖(remainingProduct A B)⁻¹‖ + 1
  refine ⟨L * (∏ i, D i) * P, by
    exact mul_pos (mul_pos hL (Finset.prod_pos fun i _ => hD i))
      (by dsimp [P]; positivity), k + ∑ i, m i, fun z hz hZ => ?_⟩
  have hp : (∏ i, ‖(Gamma (z + B i))⁻¹‖) ≤
      (∏ i, D i) * (1 + |z.im|)^(∑ i, m i) * Real.exp (Real.pi / 2 * (N + 2 : ℕ) * |z.im|) := by
    calc
      _ ≤ ∏ i, D i * (1 + |z.im|)^(m i) * Real.exp (Real.pi / 2 * |z.im|) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hm i z hz hZ)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
        congr 1
        congr 1
        ring
  rw [value_update, inv_div, div_eq_mul_inv, mul_inv, norm_mul, norm_mul,
    ← Finset.prod_inv_distrib, norm_prod]
  calc
    _ ≤ (L * (1 + |z.im|)^k * Real.exp (-Real.pi / 2 * |z.im|)) *
        (((∏ i, D i) * (1 + |z.im|)^(∑ i, m i) *
          Real.exp (Real.pi / 2 * (N + 2 : ℕ) * |z.im|)) * P) := by
      apply mul_le_mul (hΓ' z hz hZ) _ (by positivity) (by positivity)
      exact mul_le_mul hp (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (hD i).le) (by positivity))
          (Real.exp_nonneg _))
    _ = _ := by
      rw [pow_add, show Real.pi / 2 * (N + 1 : ℕ) * |z.im| =
        -Real.pi / 2 * |z.im| + Real.pi / 2 * (N + 2 : ℕ) * |z.im| by push_cast; ring,
        Real.exp_add]
      ring

local notation "Q[" N ";" A ", " B "]" =>
  ((∫ w, gustafsonNumerator A B w ∂sklyaninMeasure N) / gustafsonValue A B)

private lemma first_coordinate {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) (z : ℂ) (hz : 0 < z.re) :
    Integrable (gustafsonNumerator (Function.update A 0 z) B) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Q[N; Function.update A 0 z, B] = Q[N; A, B] := by
  refine ⟨(gustafson_shift N _ B (update_positive hA 0 hz) hB).1,
    (gustafson_shift N A B hA hB).1, ?_⟩
  let f := fun z : ℂ => Q[N; Function.update A 0 z, B]
  -- Holomorphy follows by dividing the differentiated integral by its nonzero Gamma value.
  have hd (u : ℂ) (hu : 0 < u.re) : DifferentiableAt ℂ f u :=
    (integral_differentiableAt A B hA hB u hu).2.div (value_differentiableAt A B hA hB u hu)
      (value_nonzero _ _ (update_positive hA 0 hu) hB)
  -- Both sides of the proposed identity obey the same unit-shift recurrence.
  have hp (u : ℂ) (hu : 0 < u.re) : f (u + 1) = f u := by
    have h := (gustafson_shift N (Function.update A 0 u) B (update_positive hA 0 hu) hB).2.2
    simp only [Function.update_self, Function.update_idem, sum_update] at h
    change Q[N; Function.update A 0 (u + 1), B] = Q[N; Function.update A 0 u, B]
    rw [h, value_shift A B hA hB u hu, mul_div_mul_left]
    exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
      ne_zero_of_re_pos (add_pos hu (hB j))) (ne_zero_of_re_pos (add_pos hu (remainingSum_pos A B hA hB)))
  -- The two exponential rates cancel, leaving the polynomial bound on the quotient.
  obtain ⟨D, hD, m, hb⟩ := integral_strip_bound A B hA hB 1 2 zero_lt_one
  obtain ⟨E, hE, n, he⟩ := inverted_value_bound A B hA hB
  have hg (u : ℂ) (hu : 1 ≤ u.re) (hU : u.re ≤ 2) : ‖f u‖ ≤ (D * E) * (1 + |u.im|)^(m + n) := by
    simp only [f, div_eq_mul_inv, norm_mul]
    refine (mul_le_mul (hb u hu hU).2 (he u hu hU) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add, show -Real.pi / 2 * (N + 1 : ℕ) * |u.im| =
      -(Real.pi / 2 * (N + 1 : ℕ) * |u.im|) by ring, Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos _)]
  obtain ⟨C, hC⟩ := periodic_constant f hd hp (mul_pos hD hE) (m + n) hg
  have hself : Function.update A 0 (A 0) = A := Function.update_eq_self _ _
  simpa only [f, hself] using (hC z hz).trans ((hC (A 0) (hA 0)).symm)

private lemma quotient_perm_A {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (σ : Equiv.Perm (Fin (N + 2))) (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Integrable (gustafsonNumerator (A ∘ σ) B) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Q[N; A ∘ σ, B] = Q[N; A, B] := by
  refine ⟨(gustafson_shift N _ B (fun j => hA (σ j)) hB).1,
    (gustafson_shift N A B hA hB).1, ?_⟩
  have hn (w : TodaState N) : gustafsonNumerator (A ∘ σ) B w = gustafsonNumerator A B w := by
    simp only [gustafsonNumerator, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro j _
    rw [Equiv.prod_comp σ (fun i => Gamma (A i + I * w j))]
  have hv : gustafsonValue (A ∘ σ) B = gustafsonValue A B := by
    simp only [gustafsonValue, Function.comp_apply, Finset.sum_add_distrib]
    rw [Equiv.prod_comp σ (fun i => ∏ k, Gamma (A i + B k)), Equiv.sum_comp σ A]
  simp_rw [hn, hv]

private lemma quotient_swap {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Integrable (gustafsonNumerator B A) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Q[N; B, A] = Q[N; A, B] := by
  refine ⟨(gustafson_shift N B A hB hA).1, (gustafson_shift N A B hA hB).1, ?_⟩
  have h := (sklyanin_measure_properties N).2.2.1
  have he : MeasurableEmbedding (fun w : TodaState N => -w) :=
    (Homeomorph.neg (TodaState N)).measurableEmbedding
  have hi := h.integral_comp he (gustafsonNumerator A B)
  have hn (w : TodaState N) : gustafsonNumerator A B (-w) = gustafsonNumerator B A w := by
    simp only [gustafsonNumerator, Pi.neg_apply, ofReal_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    apply Finset.prod_congr rfl
    intro j _
    exact mul_comm _ _
  simp_rw [hn] at hi
  have hv : gustafsonValue B A = gustafsonValue A B := by
    simp only [gustafsonValue]
    rw [show (∏ j, ∏ k, Gamma (B j + A k)) = ∏ j, ∏ k, Gamma (A j + B k) by
      rw [Finset.prod_comm]; simp only [add_comm],
      show (∑ j, (B j + A j)) = ∑ j, (A j + B j) by simp only [add_comm] ]
  rw [hi, hv]

private lemma coordinate_A {N : ℕ} (A B : Fin (N + 2) → ℂ) (hA : ∀ j, 0 < (A j).re)
    (hB : ∀ j, 0 < (B j).re) (i : Fin (N + 2)) (z : ℂ) (hz : 0 < z.re) :
    Integrable (gustafsonNumerator (Function.update A i z) B) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Q[N; Function.update A i z, B] = Q[N; A, B] := by
  have hupdated := update_positive hA i hz
  refine ⟨(gustafson_shift N _ B hupdated hB).1, (gustafson_shift N A B hA hB).1, ?_⟩
  let σ := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have he : Function.update (A ∘ σ) 0 z = Function.update A i z ∘ σ := by
    rw [← hσ, Function.update_comp_eq_of_injective A σ.injective]
  have h := (first_coordinate (A ∘ σ) B (fun j => hA (σ j)) hB z hz).2.2
  rwa [he, (quotient_perm_A _ B σ hupdated hB).2.2, (quotient_perm_A A B σ hA hB).2.2] at h

private lemma replace_A {N : ℕ} (A A' B : Fin (N + 2) → ℂ) (hA : ∀ j, 0 < (A j).re)
    (hA' : ∀ j, 0 < (A' j).re) (hB : ∀ j, 0 < (B j).re) :
    Integrable (gustafsonNumerator A' B) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Q[N; A', B] = Q[N; A, B] := by
  classical
  refine ⟨(gustafson_shift N A' B hA' hB).1, (gustafson_shift N A B hA hB).1, ?_⟩
  let R := fun (s : Finset (Fin (N + 2))) j => if j ∈ s then A' j else A j
  have hp (s) (j) : 0 < (R s j).re := by dsimp [R]; split_ifs; exacts [hA' j, hA j]
  have h (s) : Q[N; R s, B] = Q[N; A, B] := by
    induction s using Finset.induction_on with
    | empty => simp [R]
    | @insert i s hi ih =>
      have he : R (insert i s) = Function.update (R s) i (A' i) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [R]
        · simp [R, hj]
      rw [he, (coordinate_A _ _ (hp s) hB i (A' i) (hA' i)).2.2, ih]
  simpa [R] using h Finset.univ

/-- The integral is a constant times the proposed value, by Astra's periodic quotient argument
for `ecriture integrale Gustafsen`. -/
theorem gustafson_proportional (N : ℕ) :
    ∃ C : ℂ, ∀ (A B : Fin (N + 2) → ℂ),
      (∀ r, 0 < (A r).re) → (∀ r, 0 < (B r).re) →
      Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
      (∫ w, gustafsonNumerator A B w ∂sklyaninMeasure N) = C * gustafsonValue A B := by
  let U : Fin (N + 2) → ℂ := fun _ => 1
  have hU (j) : 0 < (U j).re := by simp [U]
  refine ⟨Q[N; U, U], fun A B hA hB => ⟨(gustafson_shift N A B hA hB).1, ?_⟩⟩
  -- Replace the two parameter lists one coordinate at a time, using spectral reflection for B.
  have he : Q[N; A, B] = Q[N; U, U] := calc
    _ = Q[N; U, B] := (replace_A U A B hU hA hB).2.2
    _ = Q[N; B, U] := (quotient_swap B U hB hU).2.2
    _ = _ := (replace_A U B U hU hB hU).2.2
  exact (div_eq_iff (value_nonzero A B hA hB)).mp he

end

end PathLaws.Whittaker
