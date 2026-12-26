module

public import PathLaws.Whittaker.GammaStrip
public import PathLaws.Whittaker.Kernel
public import PathLaws.Whittaker.Measure
public import PathLaws.Whittaker.SpectralDistance
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal

namespace PathLaws.Whittaker

noncomputable section

private abbrev crossDistance {N : ℕ} (b : TodaState N) (a : TodaState (N + 1)) : ℝ :=
  ∑ i, ∑ j, |b i - a j|

private abbrev excess {N : ℕ} (b : TodaState N) (a : TodaState (N + 1)) : ℝ :=
  max 0 (‖b‖ - ‖a‖)

private lemma abs_coordinate_le {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : |a i| ≤ ‖a‖ :=
  norm_le_pi_norm a i

-- Astra (5) bounds the excess of the largest lower coordinate beyond the upper norm.
private lemma excess_le_defect {N : ℕ} (b : TodaState N) (a : TodaState (N + 1)) :
    2 * excess b a ≤ crossDistance b a - spectralDistance b - spectralDistance a := by
  obtain ⟨hq, hcut⟩ := spectral_distance_cut N b a
  let q := crossDistance b a - spectralDistance b - spectralDistance a
  change 0 ≤ q at hq
  change 2 * max 0 (‖b‖ - ‖a‖) ≤ q
  have hsup : Finset.univ.sup' Finset.univ_nonempty a ≤ ‖a‖ :=
    Finset.sup'_le _ _ fun j _ => (le_abs_self _).trans (abs_coordinate_le a j)
  have hinf : -‖a‖ ≤ Finset.univ.inf' Finset.univ_nonempty a :=
    Finset.le_inf' _ _ fun j _ => (neg_le_neg (abs_coordinate_le a j)).trans (neg_abs_le _)
  have hnorm : ‖b‖ ≤ ‖a‖ + q / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hi := hcut i
    change 2 * max 0 (max (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i)) ≤ q at hi
    have hu := (le_max_left (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i)).trans (le_max_right 0 _)
    have hl := (le_max_right (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i)).trans (le_max_right 0 _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hi, hu, hl, hsup, hinf]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  exact max_le hq (by linarith only [hnorm])

private lemma gamma_product_bound (N : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ B : ℝ, ∃ L : ℕ, 0 < B ∧ ∀ b a,
      ‖gammaProduct α b a‖ ≤ B * (1 + ‖a‖ + ‖b‖)^L *
        Real.exp (-Real.pi / 2 * crossDistance (N := N) b a) := by
  obtain ⟨A, M, hA, hΓ⟩ := gamma_strip α α hα 0
  let n := (N + 1) * (N + 2)
  refine ⟨A^n, n * M, pow_pos hA _, ?_⟩
  intro b a
  have hfactor (i : Fin (N + 1)) (j : Fin (N + 2)) :
      ‖Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - a j))‖ ≤
        (A * (1 + ‖a‖ + ‖b‖)^M) * Real.exp (-Real.pi / 2 * |b i - a j|) := by
    have hd : |b i - a j| ≤ ‖a‖ + ‖b‖ := by
      rw [add_comm ‖a‖]
      exact (abs_sub _ _).trans (add_le_add (abs_coordinate_le b i) (abs_coordinate_le a j))
    have h := hΓ ((α : ℂ) + Complex.I * ↑(b i - a j)) (by simp) (by simp)
    simp only [iteratedDeriv_zero, Complex.add_im, Complex.ofReal_im,
      Complex.I_mul_im, Complex.ofReal_re, zero_add] at h
    rw [show -Real.pi * |b i - a j| / 2 = -Real.pi / 2 * |b i - a j| by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hd]) _) hA.le)
      (Real.exp_nonneg _))
  simp only [gammaProduct, norm_prod]
  calc
    _ ≤ ∏ i : Fin (N + 1), ∏ j : Fin (N + 2),
      (A * (1 + ‖a‖ + ‖b‖)^M) * Real.exp (-Real.pi / 2 * |b i - a j|) := by
        gcongr with i _ j _
        exact hfactor i j
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum, n, ← pow_mul]
      rw [Nat.mul_comm (N + 2) (N + 1), Nat.mul_comm ((N + 1) * (N + 2)) M,
        Nat.mul_assoc, Nat.mul_comm (N + 2) (N + 1)]

private lemma sinh_abs_le_exp (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  rw [Real.sinh_eq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hp := Real.exp_le_exp.mpr (le_abs_self u)
  have hn := Real.exp_le_exp.mpr (neg_le_abs u)
  have ht := abs_sub (Real.exp u) (Real.exp (-u))
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at ht
  linarith only [hp, hn, ht]

private lemma pair_nonneg (u : ℝ) : 0 ≤ u * Real.sinh (Real.pi * u) / Real.pi := by
  refine div_nonneg ?_ Real.pi_pos.le
  rcases le_total 0 u with hu | hu
  · exact mul_nonneg hu (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hu))
  · exact mul_nonneg_of_nonpos_of_nonpos hu
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hu))

-- The Gamma reflection formula pairs the density factors including on the walls.
private lemma density_bound (N : ℕ) :
    ∃ B : ℝ, ∃ L : ℕ, 0 < B ∧
      (∀ b : TodaState N, 0 ≤ (sklyaninDensity N b).re) ∧
      Continuous (fun b : TodaState N => (sklyaninDensity N b).re) ∧
      ∀ b : TodaState N, (sklyaninDensity N b).re ≤
        B * (1 + ‖b‖)^L * Real.exp (Real.pi * spectralDistance b) := by
  let s (j : Fin (N + 1)) := Finset.univ.filter (j < ·)
  let L := ∑ j, (s j).card
  let Z : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hd (b : TodaState N) : (sklyaninDensity N b).re = rho b / Z := by
    rw [sklyanin_density_pair, Complex.ofReal_re]
  refine ⟨(2 / Real.pi)^L / Z, L, by positivity, ?_, ?_, ?_⟩
  · intro b
    rw [hd, rho]
    exact div_nonneg (Finset.prod_nonneg fun j _ =>
      Finset.prod_nonneg fun k _ => pair_nonneg (b k - b j)) hZ.le
  · simp only [hd, rho]
    fun_prop
  · intro b
    rw [hd]
    have hfactor (j k : Fin (N + 1)) :
        (b k - b j) * Real.sinh (Real.pi * (b k - b j)) / Real.pi ≤
          (2 / Real.pi * (1 + ‖b‖)) * Real.exp (Real.pi * |b j - b k|) := by
      let u := b k - b j
      have hu : |u| ≤ 2 * (1 + ‖b‖) := by
        have h := (abs_sub (b k) (b j)).trans
          (add_le_add (abs_coordinate_le b k) (abs_coordinate_le b j))
        dsimp [u]
        linarith only [h]
      have hsin := sinh_abs_le_exp (Real.pi * u)
      rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
      rw [abs_sub_comm (b j) (b k)]
      change u * Real.sinh (Real.pi * u) / Real.pi ≤ _
      calc
        _ ≤ (|u| * |Real.sinh (Real.pi * u)|) / Real.pi := by
          apply div_le_div_of_nonneg_right _ Real.pi_pos.le
          rw [← abs_mul]
          exact le_abs_self _
        _ ≤ _ := by
          have h := mul_le_mul hu hsin (abs_nonneg _) (by positivity)
          convert (div_le_div_of_nonneg_right h Real.pi_pos.le) using 1
          ring
    have hprod : rho b ≤
        ∏ j, ∏ k ∈ s j, (2 / Real.pi * (1 + ‖b‖)) * Real.exp (Real.pi * |b j - b k|) := by
      unfold rho
      apply Finset.prod_le_prod₀
      · intro j _
        exact Finset.prod_nonneg fun k _ => pair_nonneg (b k - b j)
      · intro j _
        exact Finset.prod_le_prod₀ (fun k _ => pair_nonneg (b k - b j)) (fun k _ => hfactor j k)
    apply (div_le_div_of_nonneg_right hprod hZ.le).trans
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
      ← Real.exp_sum, ← Finset.mul_sum, spectralDistance, L, s]
    exact le_of_eq (by ring)

private lemma integrable_radial_exp (N : ℕ) :
    Integrable (fun b : TodaState N => Real.exp (-(1 / 2 : ℝ) * ‖b‖)) := by
  -- Bound the radial profile by a product of integrable scalar exponentials.
  let c : ℝ := 1 / (2 * (N + 1 : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hprod : Integrable (fun b : TodaState N => ∏ i, Real.exp (-c * |b i|)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_abs c hc)
  apply hprod.mono' (by fun_prop)
  refine Filter.Eventually.of_forall fun b => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ i : Fin (N + 1), |b i|) ≤ (N + 1 : ℝ) * ‖b‖ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => abs_coordinate_le b i)
  have h := mul_le_mul_of_nonneg_left hsum hc.le
  have hcn : c * (N + 1 : ℝ) = 1 / 2 := by
    dsimp [c]
    field_simp
  rw [← mul_assoc, hcn] at h
  linarith only [h]

-- Absorb the polynomial in half the excess tail, and dilate the remaining profile.
private lemma excess_integral_bound (N M : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ a : TodaState (N + 1),
      Integrable (fun b : TodaState N =>
        (1 + ‖a‖ + ‖b‖)^M * Real.exp (-excess b a)) ∧
      (∫ b : TodaState N, (1 + ‖a‖ + ‖b‖)^M * Real.exp (-excess b a)) ≤
        H * (1 + ‖a‖)^(M + (N + 1)) := by
  let f := fun b : TodaState N => Real.exp (-(1 / 2 : ℝ) * ‖b‖)
  have hf : Integrable f := integrable_radial_exp N
  let B : ℝ := 2^M * (2^M * (M.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp (1 / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  let J : ℝ := ∫ b, f b
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.exp_nonneg _
  refine ⟨B * (1 + J), by positivity, ?_⟩
  intro a
  let R := 1 + ‖a‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hg : Integrable (fun b => (B * R^M) * f (R⁻¹ • b)) :=
    (hf.comp_smul (inv_ne_zero hR.ne')).const_mul _
  have hpoint (b : TodaState N) :
      (1 + ‖a‖ + ‖b‖)^M * Real.exp (-excess b a) ≤ (B * R^M) * f (R⁻¹ • b) := by
    let d := excess b a
    have hd : 0 ≤ d := le_max_left _ _
    have hb : ‖b‖ ≤ ‖a‖ + d := by
      have := le_max_right 0 (‖b‖ - ‖a‖)
      change ‖b‖ - ‖a‖ ≤ d at this
      linarith only [this]
    have hp : 1 + ‖a‖ + ‖b‖ ≤ 2 * R * (1 + d) := by
      dsimp [R]
      nlinarith only [hb, hd, mul_nonneg (norm_nonneg a) hd]
    have hscale : ‖R⁻¹ • b‖ ≤ 1 + d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
      apply (div_le_iff₀ hR).mpr
      dsimp [R]
      nlinarith only [hb, mul_nonneg (norm_nonneg a) hd]
    have he : Real.exp (-(1 / 2 : ℝ) * d) ≤ Real.exp (1 / 2) * f (R⁻¹ • b) := by
      dsimp [f]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hscale]
    calc
      _ ≤ ((2 * R) * (1 + d))^M * Real.exp (-d) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (Real.exp_nonneg _)
      _ = (2 * R)^M * ((1 + d)^M * Real.exp (-d)) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 * R)^M * ((2^M * (M.factorial : ℝ) * Real.exp (1 / 2)) *
          (Real.exp (1 / 2) * f (R⁻¹ • b))) := by
        exact mul_le_mul_of_nonneg_left
          ((PathLaws.pow_add_one_mul_exp_neg_le d hd M).trans
            (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity)
      _ = _ := by dsimp [B]; rw [mul_pow]; ring
  have hpint : Integrable (fun b : TodaState N =>
      (1 + ‖a‖ + ‖b‖)^M * Real.exp (-excess b a)) := by
    apply hg.mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoint b
  -- Dilation contributes one factor of `R` per lower-row coordinate.
  refine ⟨hpint, (integral_mono hpint hg hpoint).trans ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le]
  change (B * R^M) * (R^(Module.finrank ℝ (Fin (N + 1) → ℝ)) * J) ≤ _
  rw [Module.finrank_pi, Fintype.card_fin, pow_add R M (N + 1)]
  change (B * R^M) * (R^(N + 1) * J) ≤ B * (1 + J) * (R^M * R^(N + 1))
  calc
    _ = B * J * (R^M * R^(N + 1)) := by ring
    _ ≤ _ := by gcongr; linarith only [show (0 : ℝ) ≤ 1 by norm_num]

private lemma continuous_mb (N : ℕ) (x : TodaState N) (t : ℝ)
    (a : TodaState (N + 1)) (α : ℝ) (hα : 0 < α) :
    Continuous (mellinBarnesIntegrand N x t a α) := by
  have hg : Continuous (fun b : TodaState N => giventalIntegral N x b) :=
    (givental_kernel_domain N).1.comp
      (continuous_const.prodMk (continuous_id : Continuous (fun b : TodaState N => b)))
  -- The fixed positive real part keeps every Gamma argument away from its poles.
  have hΓ (i : Fin (N + 1)) (j : Fin (N + 2)) :
      Continuous (fun b : TodaState N => Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - a j))) := by
    have hz : Continuous (fun b : TodaState N => (α : ℂ) + Complex.I * ↑(b i - a j)) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).sub continuous_const)))
    rw [continuous_iff_continuousAt]
    intro b
    refine (Complex.continuousAt_Gamma _ (fun m hm => ?_)).comp hz.continuousAt
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith only [hre, hα, Nat.cast_nonneg (α := ℝ) m]
  unfold mellinBarnesIntegrand gammaProduct
  have hp : Continuous (fun b : TodaState N =>
      Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)) +
        Complex.I * ↑(t * (trace a - trace b)))) := by
    unfold trace
    fun_prop
  exact (hp.mul hg).mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ => hΓ i j)

-- Combine the strip, density and lower-rank bounds before integrating (Astra (11)).
private lemma mb_estimate (N : ℕ) (α : ℝ) (hα : 0 < α)
    (C : ℝ) (M : ℕ) (hC : 0 < C) :
    ∃ A : ℝ, ∃ L : ℕ, 0 < A ∧ ∀ (x : TodaState N) (t : ℝ) (a : TodaState (N + 1)),
      (∀ b, ‖giventalIntegral N x b‖ ≤ C * (1 + ‖b‖)^M *
        Real.exp (-Real.pi * spectralDistance b / 2)) →
      Integrable (mellinBarnesIntegrand N x t a α) (sklyaninMeasure N) ∧
      ‖∫ b, mellinBarnesIntegrand N x t a α b ∂sklyaninMeasure N‖ ≤
        A * Real.exp (α * (trace x - (N + 1 : ℝ) * t)) *
          (1 + ‖a‖)^L * Real.exp (-Real.pi * spectralDistance a / 2) := by
  obtain ⟨G, U, hG, hg⟩ := gamma_product_bound N α hα
  obtain ⟨D, V, hD, hd0, hdc, hd⟩ := density_bound N
  let k := V + M + U
  obtain ⟨H, hH, htail⟩ := excess_integral_bound N k
  refine ⟨D * C * G * H, k + (N + 1), by positivity, ?_⟩
  intro x t a hlower
  let P := Real.exp (α * (trace x - (N + 1 : ℝ) * t))
  let E := Real.exp (-Real.pi * spectralDistance a / 2)
  let F := mellinBarnesIntegrand N x t a α
  let d (b : TodaState N) := (sklyaninDensity N b).re
  let W (b : TodaState N) := d b • F b
  have hP : 0 < P := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  have hphase (b : TodaState N) :
      ‖Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)) +
        Complex.I * ↑(t * (trace a - trace b)))‖ = P := by
    simp [P, Complex.norm_exp]
  have hpoint (b : TodaState N) : ‖W b‖ ≤ (D * C * G * P * E) *
      ((1 + ‖a‖ + ‖b‖)^k * Real.exp (-excess b a)) := by
    let S := 1 + ‖a‖ + ‖b‖
    have hS : 1 + ‖b‖ ≤ S := by dsimp [S]; linarith only [norm_nonneg a]
    have hpow (l : ℕ) : (1 + ‖b‖)^l ≤ S^l := pow_le_pow_left₀ (by positivity) hS l
    have hd' : d b ≤ D * S^V * Real.exp (Real.pi * spectralDistance b) :=
      (hd b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow V) hD.le) (Real.exp_nonneg _))
    have hl' := (hlower b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow M) hC.le) (Real.exp_nonneg _))
    -- The within-row exponentials leave the adjacent-row defect and upper-row decay.
    have hdec : Real.exp (Real.pi * spectralDistance b) *
          Real.exp (-Real.pi * spectralDistance b / 2) *
          Real.exp (-Real.pi / 2 * crossDistance b a) ≤
        E * Real.exp (-excess b a) := by
      dsimp [E]
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (excess_le_defect b a) (show 0 ≤ Real.pi / 2 by positivity)
      have hπ := mul_le_mul_of_nonneg_right (one_le_two.trans Real.two_le_pi)
        (show 0 ≤ excess b a from le_max_left _ _)
      linarith only [h, hπ]
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d b from hd0 b), F,
      mellinBarnesIntegrand, norm_mul, hphase]
    calc
      _ ≤ (D * S^V * Real.exp (Real.pi * spectralDistance b)) *
          (P * (C * S^M * Real.exp (-Real.pi * spectralDistance b / 2)) *
            (G * S^U * Real.exp (-Real.pi / 2 * crossDistance b a))) := by
        have hg' := hg b a
        gcongr
      _ = (D * C * G * P * S^k) *
          (Real.exp (Real.pi * spectralDistance b) *
            Real.exp (-Real.pi * spectralDistance b / 2) *
              Real.exp (-Real.pi / 2 * crossDistance b a)) := by
        dsimp [k]; rw [pow_add, pow_add]; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hdec
          (show 0 ≤ D * C * G * P * S^k by positivity) using 1
        ring
  have hw : Integrable W := by
    apply ((htail a).1.const_mul (D * C * G * P * E)).mono'
      ((hdc.smul (continuous_mb N x t a α hα)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall hpoint
  -- Move the density between product volume and Sklyanin measure.
  have hdm := hdc.measurable.ennreal_ofReal
  have htop (b : TodaState N) : ENNReal.ofReal (d b) < ∞ := ENNReal.ofReal_lt_top
  have hreal (b : TodaState N) : (ENNReal.ofReal (sklyaninDensity N b).re).toReal =
      (sklyaninDensity N b).re :=
    ENNReal.toReal_ofReal (hd0 b)
  have hweighted : Integrable F (sklyaninMeasure N) := by
    change Integrable F (volume.withDensity fun b => ENNReal.ofReal (d b))
    apply (integrable_withDensity_iff_integrable_smul' hdm
      (Filter.Eventually.of_forall htop)).mpr
    simpa only [hreal] using hw
  refine ⟨hweighted, ?_⟩
  change ‖∫ b, F b ∂(volume.withDensity fun b => ENNReal.ofReal (d b))‖ ≤ _
  rw [integral_withDensity_eq_integral_toReal_smul hdm (Filter.Eventually.of_forall htop)]
  simp only [hreal]
  change ‖∫ b, W b‖ ≤ _
  calc
    _ ≤ ∫ b, ‖W b‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b : TodaState N, (D * C * G * P * E) *
        ((1 + ‖a‖ + ‖b‖)^k * Real.exp (-excess b a)) :=
      integral_mono hw.norm ((htail a).1.const_mul _) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      convert mul_le_mul_of_nonneg_left (htail a).2
        (show 0 ≤ D * C * G * P * E by positivity) using 1
      ring

/-- Integrable descent of the local spectral decay estimate in Astra (11), using the
adjacent-row defect (5). The lower-rank bound is the induction input. -/
theorem mellin_barnes_decay_step (N : ℕ) (α : ℝ) (hα : 0 < α)
    (hlower : ∀ K : Set (TodaState N), IsCompact K →
      ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ b : TodaState N,
        ‖giventalIntegral N x b‖ ≤ C * (1 + ‖b‖)^M *
          Real.exp (-Real.pi * spectralDistance b / 2)) :
    (∀ (x : TodaState N) (t : ℝ) (a : TodaState (N + 1)),
      Integrable (mellinBarnesIntegrand N x t a α) (sklyaninMeasure N)) ∧
    ∀ K : Set (TodaState (N + 1)), IsCompact K →
      ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ a : TodaState (N + 1),
        ‖∫ b, mellinBarnesIntegrand N (Fin.init x) (x (Fin.last (N + 1))) a α b
          ∂sklyaninMeasure N‖ ≤
          C * (1 + ‖a‖)^M * Real.exp (-Real.pi * spectralDistance a / 2) := by
  constructor
  · -- A singleton spatial set supplies the lower-rank bound for absolute convergence.
    intro x t a
    obtain ⟨C, M, hC, hbound⟩ := hlower {x} isCompact_singleton
    obtain ⟨A, L, _, h⟩ := mb_estimate N α hα C M hC
    exact (h x t a (hbound x (Set.mem_singleton x))).1
  · -- The projected spatial row is compact and the contour-height factor is bounded.
    intro K hK
    have hinit : Continuous (Fin.init : TodaState (N + 1) → TodaState N) := by
      exact continuous_pi fun i => continuous_apply i.castSucc
    obtain ⟨C, M, hC, hbound⟩ := hlower (Fin.init '' K) (hK.image hinit)
    obtain ⟨A, L, hA, h⟩ := mb_estimate N α hα C M hC
    let p (x : TodaState (N + 1)) :=
      Real.exp (α * (trace (Fin.init x) - (N + 1 : ℝ) * x (Fin.last (N + 1))))
    have hp : Continuous p := by
      dsimp only [p, trace]
      fun_prop
    obtain ⟨B, hB⟩ := (hK.image hp).bddAbove
    refine ⟨A * max 1 B, L, mul_pos hA (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
    intro x hx a
    have hpB : p x ≤ max 1 B := (hB (Set.mem_image_of_mem p hx)).trans (le_max_right _ _)
    refine (h (Fin.init x) (x (Fin.last (N + 1))) a
      (hbound _ (Set.mem_image_of_mem Fin.init hx))).2.trans ?_
    change A * p x * (1 + ‖a‖)^L * Real.exp (-Real.pi * spectralDistance a / 2) ≤ _
    gcongr

end
end PathLaws.Whittaker
