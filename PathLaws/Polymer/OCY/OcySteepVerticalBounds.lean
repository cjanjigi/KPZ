module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! # Vertical Gaussian bound for the centered O'Connell–Yor weight -/

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology Interval

noncomputable section

private theorem vertical_re (r y : ℝ) :
    ((r : ℂ) + (y : ℂ) * Complex.I).re = r := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private theorem log_norm_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {y : ℝ}
    (hg : HasDerivAt g g' y) (hne : g y ≠ 0) :
    HasDerivAt (fun t => Real.log ‖g t‖) (g' / g y).re y := by
  -- Differentiate half the log of the squared norm in real coordinates.
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hg
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hg
  have hsq := (hre.mul hre).add (him.mul him)
  have hpos : 0 < (g y).re * (g y).re + (g y).im * (g y).im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_pos (norm_pos_iff.mpr hne) _
  have hd := (hsq.log hpos.ne').div_const (2 : ℝ)
  convert hd using 1
  · funext t
    change Real.log ‖g t‖ = Real.log ((g t).re * (g t).re + (g t).im * (g t).im) / 2
    rw [← Complex.normSq_apply, ← Complex.sq_norm, Real.log_pow]
    ring
  · simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    field_simp
    ring

private theorem log_norm_gamma_vertical_hasDerivAt (r y : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => Real.log ‖Complex.Gamma ((r : ℂ) + (t : ℂ) * Complex.I)‖)
      (-(Complex.digamma ((r : ℂ) + (y : ℂ) * Complex.I)).im) y := by
  let z : ℂ := (r : ℂ) + (y : ℂ) * Complex.I
  have hz : 0 < z.re := by simpa only [z, vertical_re] using hr
  have hne := Complex.Gamma_ne_zero_of_re_pos hz
  have hGamma := (Complex.differentiableAt_Gamma z (fun n he => by
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hz)).hasDerivAt
  have hline := ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (r : ℂ)
  have hpath : HasDerivAt (fun t : ℝ => Complex.Gamma ((r : ℂ) + (t : ℂ) * Complex.I))
      (deriv Complex.Gamma z * Complex.I) y := by
    simpa only [id_eq, one_mul, Function.comp_apply] using
      (hGamma.comp (y : ℂ) hline).comp_ofReal
  have hlog := log_norm_hasDerivAt hpath hne
  have hd : (deriv Complex.Gamma z * Complex.I / Complex.Gamma z).re =
      -(Complex.digamma z).im := by
    rw [Complex.digamma_def, logDeriv_apply, ← Complex.mul_I_re]
    congr 1
    ring
  exact hd ▸ hlog

private theorem steep_weight_ne_zero (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    {z : ℂ} (hz : 0 < z.re) : bcfSteepWeight N τ u θ z ≠ 0 := by
  have hx : 0 < ((θ.1 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact zero_lt_one.trans_le θ.2
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (Complex.Gamma_ne_zero_of_re_pos hz)
    (Complex.Gamma_ne_zero_of_re_pos hx))) (Complex.exp_ne_zero _)

private theorem steep_vertical_log_hasDerivAt (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (δ y : ℝ) (hr : 0 < θ.1 + δ) :
    HasDerivAt
      (fun t : ℝ => Real.log ‖bcfSteepWeight N τ u θ ((θ.1 + δ : ℝ) + (t : ℂ) * Complex.I)‖)
      (τ.1 * y - ((N : ℝ) + 1) *
        (Complex.digamma ((θ.1 + δ : ℝ) + (y : ℂ) * Complex.I)).im) y := by
  let r := θ.1 + δ
  let c := -(τ.1) * (r ^ 2 - θ.1 ^ 2) / 2 - Real.log u.1 * (r - θ.1)
  have hx := Complex.Gamma_ne_zero_of_re_pos (s := θ.1) (by
    rw [Complex.ofReal_re]
    exact zero_lt_one.trans_le θ.2)
  -- Only the Gamma factor and the quadratic time term vary in real part.
  have hpoly : HasDerivAt (fun t : ℝ => τ.1 / 2 * t ^ 2 + c) (τ.1 * y) y := by
    convert (((hasDerivAt_pow 2 y).const_mul (τ.1 / 2)).add_const c) using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hd := (((log_norm_gamma_vertical_hasDerivAt r y hr).sub_const
    (Real.log ‖Complex.Gamma θ.1‖)).const_mul ((N : ℝ) + 1)).add hpoly
  convert hd using 1
  · funext t
    let z : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
    have hz := Complex.Gamma_ne_zero_of_re_pos (s := z) (by simpa only [z, vertical_re] using hr)
    change Real.log ‖bcfSteepWeight N τ u θ z‖ = _
    rw [bcfSteepWeight, norm_mul, norm_pow, Complex.norm_exp,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (div_ne_zero hz hx)))
        (Real.exp_pos _).ne', Real.log_pow, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hx), Real.log_exp]
    simp only [z, c, Nat.cast_add, Nat.cast_one, Complex.sub_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.I_re, Complex.mul_I_im, Pi.add_apply, pow_two]
    ring
  · ring

private theorem vertical_digamma_im (r y : ℝ) (hr : 0 < r) :
    Summable (fun n : ℕ => y / ((r + n) ^ 2 + y ^ 2)) ∧
    (Complex.digamma ((r : ℂ) + (y : ℂ) * Complex.I)).im =
      ∑' n : ℕ, y / ((r + n) ^ 2 + y ^ 2) := by
  let z : ℂ := (r : ℂ) + (y : ℂ) * Complex.I
  have hz : 0 < z.re := by simpa only [z, vertical_re] using hr
  obtain ⟨hs, he⟩ := bcf_digamma_series hz
  -- Take imaginary parts term by term through the continuous linear projection.
  have hterm (n : ℕ) :
      ((((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) : ℂ).im = y / ((r + n) ^ 2 + y ^ 2) := by
    have hre : (z + n).re = r + n := by rw [Complex.add_re, Complex.natCast_re, vertical_re]
    have him : (z + n).im = y := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        Complex.natCast_im, zero_add, add_zero]
    rw [Complex.sub_im, Complex.inv_im, Complex.inv_im, Complex.normSq_apply (z + n), hre, him]
    simp only [Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, neg_zero,
      zero_div, zero_sub, neg_div, neg_neg, pow_two]
  refine ⟨(Complex.imCLM.summable hs).congr hterm, ?_⟩
  change (Complex.digamma z).im = _
  rw [he, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add, Complex.im_tsum hs]
  exact tsum_congr hterm

private theorem vertical_trigamma_series (x : ℝ) (hx : 0 < x) :
    Summable (fun n : ℕ => ((x + n) ^ 2)⁻¹) ∧
    (deriv Complex.digamma x).re = ∑' n : ℕ, ((x + n) ^ 2)⁻¹ := by
  have hs := (bcf_phase_inverse_power_sum_bounds x 2 hx (by norm_num)).1
  constructor
  · refine hs.congr fun n => ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  · rw [(bcf_digamma_derivatives (z := x) (by simpa only [Complex.ofReal_re])).1.deriv]
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, ← Complex.ofReal_tsum, Complex.ofReal_re]

private theorem vertical_slope_series (x δ y : ℝ) (hx : 0 < x) (hδ : 0 ≤ δ) :
    let q := fun n : ℕ =>
      (2 * (x + n) * δ + δ ^ 2 + y ^ 2) /
        ((x + n) ^ 2 * ((x + n + δ) ^ 2 + y ^ 2))
    Summable q ∧
    (deriv Complex.digamma x).re * y -
      (Complex.digamma ((x + δ : ℝ) + (y : ℂ) * Complex.I)).im =
      y * ∑' n, q n := by
  intro q
  obtain ⟨hs, hk⟩ := vertical_trigamma_series x hx
  obtain ⟨ht, hψ⟩ := vertical_digamma_im (x + δ) y (add_pos_of_pos_of_nonneg hx hδ)
  -- The rational summands are nonnegative and dominated by the inverse-square series.
  have hq₀ (n : ℕ) : 0 ≤ q n := by dsimp only [q]; positivity
  have hq_le (n : ℕ) : q n ≤ ((x + n) ^ 2)⁻¹ := by
    let a := x + (n : ℝ)
    let D := (a + δ) ^ 2 + y ^ 2
    have ha : 0 < a := by dsimp only [a]; positivity
    have hD : 0 < D := by dsimp only [D]; positivity
    change (2 * a * δ + δ ^ 2 + y ^ 2) / (a ^ 2 * D) ≤ (a ^ 2)⁻¹
    rw [div_le_iff₀ (mul_pos (pow_pos ha _) hD), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    dsimp only [D]
    nlinarith only [sq_nonneg a]
  have he (n : ℕ) :
      y * ((x + n) ^ 2)⁻¹ - y / ((x + δ + n) ^ 2 + y ^ 2) =
      y * q n := by
    dsimp only [q]
    have ha : 0 < x + (n : ℝ) := by positivity
    have hb : 0 < x + (n : ℝ) + δ := add_pos_of_pos_of_nonneg ha hδ
    rw [add_right_comm x δ (n : ℝ)]
    have hD : (x + (n : ℝ) + δ) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hD]
    ring
  refine ⟨Summable.of_nonneg_of_le hq₀ hq_le hs, ?_⟩
  rw [hk, hψ, mul_comm _ y, ← tsum_mul_left, ← (hs.mul_left y).tsum_sub ht, ← tsum_mul_left]
  exact tsum_congr he

-- BCF line 1940 gives the derivative series. The positive-offset comparison
-- below supplies a uniform quadratic gain, with the height-zero normalization
-- handled separately by the local saddle remainder.
private theorem vertical_series_lower_bound (x δ y : ℝ) (hx : 1 ≤ x)
    (hδ : 1 / 4 ≤ δ) (hδ' : δ ≤ 1 / 2) (hy : 0 ≤ y) :
    δ / (36 * x ^ 2) * y ≤
      (deriv Complex.digamma x).re * y -
        (Complex.digamma ((x + δ : ℝ) + (y : ℂ) * Complex.I)).im := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hδ₀ : 0 ≤ δ := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hδ
  obtain ⟨hs, he⟩ := vertical_slope_series x δ y hx₀ hδ₀
  let q (n : ℕ) := y * ((2 * (x + n) * δ + δ ^ 2 + y ^ 2) /
    ((x + n) ^ 2 * ((x + n + δ) ^ 2 + y ^ 2)))
  have hq (n : ℕ) : 0 ≤ q n := by
    dsimp only [q]
    positivity
  let k := ⌊x⌋₊ + 1
  let b := y * ((2 * x * δ + y ^ 2) / ((2 * x) ^ 2 * ((3 * x) ^ 2 + y ^ 2)))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hcount : x ≤ (k : ℝ) := le_of_lt (by
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x)
  -- Retain the first floor(x) + 1 nonnegative terms.
  have hterm (n : ℕ) (hn : n ∈ Finset.range k) : b ≤ q n := by
    have hn' : n ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnx := (Nat.cast_le (α := ℝ).mpr hn').trans (Nat.floor_le hx₀.le)
    have h₂ : x + (n : ℝ) ≤ 2 * x := by linarith only [hnx]
    have h₃ : x + (n : ℝ) + δ ≤ 3 * x := by linarith only [h₂, hx, hδ']
    dsimp only [b, q]
    gcongr
    · have h := Nat.cast_nonneg (α := ℝ) n
      nlinarith only [mul_nonneg h hδ₀, sq_nonneg δ]
  have hsum : x * b ≤ ∑' n, q n := calc
    x * b ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_right hcount hb
    _ = ∑ _ ∈ Finset.range k, b := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range k, q n := Finset.sum_le_sum hterm
    _ ≤ ∑' n, q n := (hs.mul_left y).sum_le_tsum _ (fun n _ => hq n)
  rw [he, ← tsum_mul_left]
  apply le_trans _ hsum
  have hcoef : δ / (36 * x ^ 2) ≤ (2 * x * δ + y ^ 2) / (4 * x * (9 * x ^ 2 + y ^ 2)) := by
    have hpos : 0 < 4 * x * (9 * x ^ 2 + y ^ 2) := by positivity
    have hpos' : 0 < 36 * x ^ 2 := by positivity
    apply (div_le_div_iff₀ hpos' hpos).2
    have h₁ : 0 ≤ x ^ 3 * δ := by positivity
    have h₂ : 0 ≤ x * (9 * x - δ) * y ^ 2 :=
      mul_nonneg (mul_nonneg hx₀.le (by linarith only [hx, hδ'])) (sq_nonneg y)
    nlinarith only [h₁, h₂]
  calc
    _ ≤ (2 * x * δ + y ^ 2) / (4 * x * (9 * x ^ 2 + y ^ 2)) * y :=
      mul_le_mul_of_nonneg_right hcoef hy
    _ = x * b := by
      dsimp only [b]
      have hD : 9 * x ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hD' : (3 * x) ^ 2 + y ^ 2 = 9 * x ^ 2 + y ^ 2 := by ring
      rw [hD']
      field_simp [hx₀.ne', hD]
      ring

private theorem steep_vertical_norm_neg (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (r y : ℝ) :
    ‖bcfSteepWeight N τ u θ ((r : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ =
      ‖bcfSteepWeight N τ u θ ((r : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let z : ℂ := (r : ℂ) + (y : ℂ) * Complex.I
  have hz : (starRingEnd ℂ) z = (r : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
    simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      mul_neg, neg_mul]
  rw [← hz, ← Complex.norm_conj (bcfSteepWeight N τ u θ z)]
  have hΓ : (starRingEnd ℂ) (Complex.Gamma θ.1) = Complex.Gamma θ.1 := by
    rw [← Complex.Gamma_conj, Complex.conj_ofReal]
  simp only [bcfSteepWeight, hΓ, Complex.Gamma_conj, ← Complex.exp_conj, map_mul, map_div₀,
    map_pow, map_sub, map_neg, Complex.conj_ofReal, map_ofNat]

private theorem steep_vertical_log_gain (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (d : PositiveTime) (δ : ℝ) (hδ : 1 / 4 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hcritical : τ.1 = ((N : ℝ) + 1) * (deriv Complex.digamma θ.1).re)
    (hscale : d.1 / 2 ≤ ((N : ℝ) + 1) / θ.1 ^ 2) (y : ℝ) :
    Real.log ‖bcfSteepWeight N τ u θ ((θ.1 + δ : ℝ) + 0 * Complex.I)‖ +
        d.1 / 576 * y ^ 2 ≤
      Real.log ‖bcfSteepWeight N τ u θ ((θ.1 + δ : ℝ) + (y : ℂ) * Complex.I)‖ := by
  let r := θ.1 + δ
  have hr : 0 < r :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le θ.2) ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hδ)
  let F (t : ℝ) := Real.log ‖bcfSteepWeight N τ u θ ((r : ℂ) + (t : ℂ) * Complex.I)‖
  let D (t : ℝ) := τ.1 * t - ((N : ℝ) + 1) *
    (Complex.digamma ((r : ℂ) + (t : ℂ) * Complex.I)).im
  have hD (t : ℝ) : HasDerivAt F (D t) t := steep_vertical_log_hasDerivAt N τ u θ δ t hr
  have hlower (t : ℝ) (ht : 0 ≤ t) : d.1 / 288 * t ≤ D t := by
    have hm : 0 ≤ (N : ℝ) + 1 := by positivity
    have hcoef : d.1 / 288 ≤ ((N : ℝ) + 1) * (δ / (36 * θ.1 ^ 2)) := calc
      _ = (d.1 / 2) * (1 / 4) / 36 := by ring
      _ ≤ (((N : ℝ) + 1) / θ.1 ^ 2) * δ / 36 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hscale hδ (by norm_num) ((half_pos d.2).le.trans hscale)) (by norm_num)
      _ = _ := by ring
    have hsum := mul_le_mul_of_nonneg_left (vertical_series_lower_bound θ.1 δ t θ.2 hδ hδ' ht) hm
    calc
      _ ≤ (((N : ℝ) + 1) * (δ / (36 * θ.1 ^ 2))) * t := mul_le_mul_of_nonneg_right hcoef ht
      _ ≤ D t := by
        dsimp only [D, r]
        rw [hcritical]
        linear_combination hsum
  -- Continuity of digamma on the right line gives interval integrability for FTC.
  have hψ : Continuous (fun t : ℝ => Complex.digamma ((r : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : 0 < ((r : ℂ) + (t : ℂ) * Complex.I).re := by rwa [vertical_re]
    have hline : Continuous (fun v : ℝ => (r : ℂ) + (v : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (bcf_digamma_derivatives hz).1.continuousAt.comp (f := fun v : ℝ =>
      (r : ℂ) + (v : ℂ) * Complex.I) hline.continuousAt
  have hDc : Continuous D :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul (Complex.continuous_im.comp hψ))
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : F 0 + d.1 / 576 * t ^ 2 ≤ F t := by
    have hint := hDc.intervalIntegrable (μ := volume) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) hint
    have hlin (s : ℝ) : HasDerivAt (fun v : ℝ => d.1 / 576 * v ^ 2) (d.1 / 288 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (d.1 / 576) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hintLin : IntervalIntegrable (fun s : ℝ => d.1 / 288 * s) volume 0 t := (continuous_const.mul continuous_id :
      Continuous (fun s : ℝ => d.1 / 288 * s)).intervalIntegrable (μ := volume) 0 t
    have hftcLin := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hlin s) hintLin
    have hmono := intervalIntegral.integral_mono_on ht hintLin hint (fun s hs => hlower s hs.1)
    rw [hftc, hftcLin, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hmono
    linarith only [hmono]
  have habs := hnonneg |y| (abs_nonneg y)
  rw [sq_abs] at habs
  have hsym : F |y| = F y := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy]
      exact congrArg Real.log (steep_vertical_norm_neg N τ u θ r y)
  rw [hsym] at habs
  simpa only [F, r, Complex.ofReal_zero] using habs

private theorem steep_vertical_zero_bound (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (d S : PositiveTime) (C : ℝ) (hC : 0 ≤ C)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hx : 1 ≤ θ.1)
    (hcritical : τ.1 = ((N : ℝ) + 1) * (deriv Complex.digamma θ.1).re)
    (hscale : ((N : ℝ) + 1) / θ.1 ^ 2 ≤ 2 * d.1)
    (harg : |Real.log u.1 + ((N : ℝ) + 1) *
      (θ.1 * (deriv Complex.digamma θ.1).re - (Complex.digamma θ.1).re) -
      Real.log S.1| ≤ C / θ.1 ^ 2) :
    |Real.log ‖bcfSteepWeight N τ u θ ((θ.1 + δ : ℝ) : ℂ)‖| ≤
      6 * d.1 + |Real.log S.1| + C := by
  let x := θ.1
  let m : ℝ := (N : ℝ) + 1
  let ε := Real.log u.1 + m * (x * (deriv Complex.digamma x).re - (Complex.digamma x).re) -
    Real.log S.1
  let A := ∑' n : ℕ, ((x + n) ^ 3)⁻¹
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hRdom : ‖(δ : ℂ)‖ ≤ x / 2 := by
    rw [Complex.norm_of_nonneg hδ]
    linarith only [hx, hδ']
  obtain ⟨R, hR, hE⟩ := bcf_gamma_saddle_remainder x hx (δ : ℂ) hRdom
  have hAcast : (∑' n : ℕ, (((x : ℂ) + n) ^ 3)⁻¹) = (A : ℂ) := by
    simp only [A, Complex.ofReal_tsum, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast]
  have hxγ : Complex.Gamma x ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.ofReal_re] using hx₀)
  have hzγ : Complex.Gamma ((x : ℂ) + δ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simpa only [Complex.add_re, Complex.ofReal_re] using add_pos_of_pos_of_nonneg hx₀ hδ)
  -- The local Gamma remainder leaves the cubic, the error, and the linear normalization.
  have hG := congrArg (fun w : ℂ => Real.log ‖w‖) hE
  rw [hAcast, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero hzγ hxγ)) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at hG
  have hphase : Real.log ‖bcfSteepWeight N τ u θ ((x + δ : ℝ) : ℂ)‖ =
      -(m * (A * (δ ^ 3 / 3))) + m * R.re - (Real.log S.1 + ε) * δ := by
    have hnorm := norm_ne_zero_iff.mpr (div_ne_zero hzγ hxγ)
    rw [Complex.ofReal_add, bcfSteepWeight, norm_mul, norm_pow, Complex.norm_exp,
      Real.log_mul (pow_ne_zero _ hnorm) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    change ((N + 1 : ℕ) : ℝ) * Real.log ‖Complex.Gamma ((x : ℂ) + δ) / Complex.Gamma x‖ +
      _ = _
    simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_im, add_zero, sub_zero,
      neg_zero, mul_zero, zero_mul, pow_two] at hG ⊢
    simp only [← Complex.ofReal_pow, Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, zero_div, sub_zero] at hG
    rw [hcritical]
    change m * Real.log ‖Complex.Gamma ((x : ℂ) + δ) / Complex.Gamma x‖ + _ = _
    dsimp only [ε]
    linear_combination m * hG
  -- The inverse-cube comparison and fourth-order remainder are uniform on the two lines.
  have hA₀ : 0 ≤ A := tsum_nonneg fun n => by positivity
  have hA : A ≤ 2 / x ^ 2 := by
    have hu := (bcf_phase_inverse_power_sum_bounds x 3 hx₀ (by norm_num)).2.2
    norm_num at hu
    have hcube : (x ^ 3)⁻¹ ≤ (x ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have h := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      nlinarith only [h]
    calc
      A ≤ (x ^ 2)⁻¹ / 2 + (x ^ 3)⁻¹ := hu
      _ ≤ 2 / x ^ 2 := by rw [div_eq_mul_inv 2]; linarith only [hcube, inv_nonneg.mpr (sq_nonneg x)]
  have hδ₁ : δ ≤ 1 := by linarith only [hδ']
  have hδpow (p : ℕ) : δ ^ p ≤ 1 := pow_le_one₀ hδ hδ₁
  have hR' : |R.re| ≤ 1 / x ^ 2 := calc
    _ ≤ ‖R‖ := Complex.abs_re_le_norm R
    _ ≤ (2 / 3) * δ ^ 4 / x ^ 3 := by rwa [Complex.norm_of_nonneg hδ] at hR
    _ ≤ 1 / x ^ 2 := by
      apply (div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hx₀ _)).2
      have h := mul_le_mul_of_nonneg_right (hδpow 4) (sq_nonneg x)
      have hx' := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      nlinarith only [h, hx', sq_nonneg x]
  have hC' : |ε| ≤ C := by
    refine harg.trans ((div_le_iff₀ (sq_pos_of_pos hx₀)).2 ?_)
    exact le_mul_of_one_le_right hC (one_le_pow₀ hx)
  have hA' : A * (δ ^ 3 / 3) ≤ 2 / x ^ 2 :=
    (mul_le_mul_of_nonneg_left (show δ ^ 3 / 3 ≤ 1 by linarith only [hδpow 3]) hA₀).trans
      (by simpa only [mul_one] using hA)
  have hnorm : |(Real.log S.1 + ε) * δ| ≤ |Real.log S.1| + C := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact (mul_le_of_le_one_right (abs_nonneg _) hδ₁).trans
      ((abs_add_le _ _).trans (add_le_add_right hC' _))
  rw [hphase, sub_eq_add_neg]
  calc
    _ ≤ |-(m * (A * (δ ^ 3 / 3)))| + |m * R.re| + |(Real.log S.1 + ε) * δ| :=
      (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_left (abs_add_le _ _) _)
    _ ≤ m * (2 / x ^ 2) + m * (1 / x ^ 2) + (|Real.log S.1| + C) := by
      rw [abs_neg, abs_of_nonneg (show 0 ≤ m * (A * (δ ^ 3 / 3)) by positivity),
        abs_mul, abs_of_nonneg hm]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA' hm)
        (mul_le_mul_of_nonneg_left hR' hm)) hnorm
    _ = 3 * (m / x ^ 2) + (|Real.log S.1| + C) := by ring
    _ ≤ _ := by linarith only [show m / x ^ 2 ≤ 2 * d.1 from hscale]

section

/-- The approved positive-offset adaptation of BCF `PFlemLargeThetaZ`.
Using its derivative series from line 1940, a finite-sum comparison for positive
offset and a separate height-zero normalization yield a common Gaussian bound
on either right line. -/
theorem bcf_steep_vertical_weight_bound (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop)
    (hscale : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1))
    (hcritical : ∀ᶠ N : ℕ in atTop,
      (bcfTime d N).1 = ((N : ℝ) + 1) * (deriv Complex.digamma (θ N).1).re)
    (harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ p ∈ ({1, 2} : Set ℕ),
      ∀ y : ℝ, ‖(bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N)
          (((θ N).1 + (p : ℝ) / 4 : ℝ) + (y : ℂ) * Complex.I))⁻¹‖ ≤
        C * Real.exp (-a * y ^ 2) := by
  obtain ⟨C, hC, harg⟩ := harg
  let B := 6 * d.1 + |Real.log S.1| + C
  refine ⟨Real.exp B, Real.exp_pos _, d.1 / 576, div_pos d.2 (by norm_num), ?_⟩
  have hlo := (tendsto_order.1 hscale).1 (d.1 / 2) (by linarith only [show 0 < d.1 from d.2])
  have hhi := (tendsto_order.1 hscale).2 (2 * d.1) (by linarith only [show 0 < d.1 from d.2])
  have hx := (tendsto_atTop.1 hθ) 1
  filter_upwards [hcritical, harg, hlo, hhi, hx] with N hcrit hnorm hlow hupp hx
  intro p hp y
  let δ : ℝ := (p : ℝ) / 4
  have hδ : 1 / 4 ≤ δ ∧ δ ≤ 1 / 2 := by
    rcases hp with rfl | hp
    · norm_num [δ]
    · have he : p = 2 := hp
      subst p
      norm_num [δ]
  have hδ₀ := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hδ.1
  have hzero := steep_vertical_zero_bound N (bcfTime d N) (bcfArgument d S N) (θ N)
    d S C hC.le δ hδ₀ hδ.2 hx hcrit hupp.le hnorm
  have hgain := steep_vertical_log_gain N (bcfTime d N) (bcfArgument d S N)
    (θ N) d δ hδ.1 hδ.2 hcrit hlow.le y
  simp only [zero_mul, add_zero] at hgain
  let z : ℂ := ((θ N).1 + δ : ℝ) + (y : ℂ) * Complex.I
  have hz : 0 < z.re := by
    simp only [z, vertical_re]
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (θ N).2) hδ₀
  have hw := steep_weight_ne_zero N (bcfTime d N) (bcfArgument d S N) (θ N) hz
  -- Exponentiate the lower phase bound and take the reciprocal.
  change ‖(bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N) z)⁻¹‖ ≤ _
  rw [norm_inv, ← Real.exp_add,
    ← Real.exp_log (norm_pos_iff.mpr hw), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hzero' := (neg_le_of_abs_le hzero)
  change _ ≤ B + -(d.1 / 576) * y ^ 2
  linarith only [hzero', hgain]

end

end
end KPZErgodicity.GridTail
