module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceAux
public import PathLaws.Measure.ComplexFredholmSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PathLaws.Polymer.OCY.QWhittakerPlancherelProbability
import PathLaws.Macdonald.Givental

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
noncomputable section

private theorem tan_pi_div_eight_pos : 0 < Real.tan (Real.pi / 8) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])

private theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem qLaplaceContour_position (a r : ℝ) :
    let w := (qLaplaceContour a r).1
    a ≤ w.re ∧ |w.im| = (w.re - a) * Real.tan (Real.pi / 8) := by
  have hcos := cos_pi_div_eight_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 8 by positivity) (by linarith [Real.pi_pos])
  simp only [qLaplaceContour, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero, Complex.sub_im, Complex.mul_I_im, zero_sub]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hcos.le (abs_nonneg _))
  · rw [abs_neg, abs_mul, abs_of_pos hsin, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    ring

private theorem qLaplaceContour_one_gap (a : Ioo (0 : ℝ) 1) (r ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let T := Real.tan (Real.pi / 8)
    (1 - a.1) * T / (1 + T) ≤ ‖1 - (qLaplaceContour a.1 r).1 * (ρ : ℂ)‖ := by
  let T := Real.tan (Real.pi / 8)
  let w := (qLaplaceContour a.1 r).1
  let z := w * (ρ : ℂ)
  have hT : 0 < T := tan_pi_div_eight_pos
  have him : |z.im| = (z.re - a.1 * ρ) * T := by
    have hwim : |w.im| = (w.re - a.1) * T := (qLaplaceContour_position a.1 r).2
    simp only [z, mul_comm w, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      abs_mul, abs_of_nonneg hρ₀, hwim]
    ring
  have hx : 1 - z.re ≤ ‖1 - z‖ := by simpa using Complex.re_le_norm (1 - z)
  have hy : |z.im| ≤ ‖1 - z‖ := by simpa using Complex.abs_im_le_norm (1 - z)
  have hρa := mul_le_of_le_one_right a.2.1.le hρ₁
  change (1 - a.1) * T / (1 + T) ≤ ‖1 - z‖
  apply (div_le_iff₀ (by positivity : 0 < 1 + T)).mpr
  rw [him] at hy
  have hxt := mul_le_mul_of_nonneg_right hx hT.le
  have hat := mul_le_mul_of_nonneg_right hρa hT.le
  linarith only [hy, hxt, hat]

/-- BCF `pochbound` on the V contour. The q-Pochhammer ratio at a
contracted argument grows at most polynomially times an exponential
with any prescribed positive rate. -/
theorem qLaplaceContour_qPochhammerInf_div_le (q : QParameter) (a : Ioo (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (B : ℝ) (n : ℕ), 0 < B ∧ ∀ (r : ℝ) (z : ℂ),
      let w := (qLaplaceContour a.1 r).1
      ‖z‖ ≤ ‖w‖ → ‖qPochhammerInf q z / qPochhammerInf q w‖ ≤
        (1 + B * ‖w‖) ^ n * Real.exp (ε * ‖w‖) := by
  let T := Real.tan (Real.pi / 8)
  let d := (1 - a.1) * T / (1 + T)
  have hT : 0 < T := tan_pi_div_eight_pos
  have hd : 0 < d := by dsimp only [d]; exact div_pos (mul_pos (sub_pos.mpr a.2.2) hT) (by positivity)
  let B := 2 / d
  -- Choose one prefix length for the whole contour by summing the geometric tail.
  have ht : Filter.Tendsto (fun n : ℕ => B * q.1 ^ n / (1 - q.1)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one q.2.1.le q.2.2).const_mul B).div_const (1 - q.1)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨B, n, by positivity, fun r z => ?_⟩
  intro w hz
  have hgap (k : ℕ) : d ≤ ‖1 - w * (q.1 : ℂ) ^ k‖ := by
    simpa only [Complex.ofReal_pow] using
      qLaplaceContour_one_gap a r (q.1 ^ k) (pow_nonneg q.2.1.le _) (pow_le_one₀ q.2.1.le q.2.2.le)
  have hzw : ‖z - w‖ / d ≤ B * ‖w‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith only [hz])) hd.le
  refine (norm_qPochhammerInf_div_le q z w d hd hgap n).trans ?_
  have hq' := sub_pos.mpr q.2.2
  have hq := pow_nonneg q.2.1.le n
  gcongr
  calc
    _ ≤ B * ‖w‖ * q.1 ^ n / (1 - q.1) := by gcongr
    _ = (B * q.1 ^ n / (1 - q.1)) * ‖w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

private theorem mellinBarnes_exp_error (l : ℝ) (s w : ℂ) :
    ‖Complex.exp ((l : ℂ) * s) * w - (Real.exp (l * s.re) : ℂ) * w‖ ≤
      Real.exp (l * s.re) * min 2 |l * s.im| * ‖w‖ := by
  -- Separate the radial contraction from the rotation about zero.
  have hsplit : (l : ℂ) * s = ((l * s.re : ℝ) : ℂ) +
      Complex.I * ((l * s.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hrot : ‖Complex.exp (Complex.I * ((l * s.im : ℝ) : ℂ)) - 1‖ ≤
      min 2 |l * s.im| := by
    refine le_min ?_ ?_
    · exact (norm_sub_le _ _).trans_eq (by simp [Complex.norm_exp, Complex.mul_re, one_add_one_eq_two])
    · simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := l * s.im)
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  rw [show (Real.exp (l * s.re) : ℂ) * Complex.exp (Complex.I * ((l * s.im : ℝ) : ℂ)) * w -
      (Real.exp (l * s.re) : ℂ) * w =
      (Real.exp (l * s.re) : ℂ) * (Complex.exp (Complex.I * ((l * s.im : ℝ) : ℂ)) - 1) * w
    by ring, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

private theorem mellinBarnes_sector_and_gap (a T B u ε ρ : ℝ) (w z : ℂ)
    (ha : 0 < a) (hT : 0 < T) (hTB : T < B) (hu : 0 < u)
    (hεT : 2 * (1 + T) * ε ≤ u * a * T) (hεB : 2 * (1 + B) * ε ≤ u * a * (B - T))
    (hw : a ≤ w.re) (hwim : |w.im| = (w.re - a) * T)
    (hρ : 0 ≤ ρ) (huρ : u ≤ 1 - ρ) (he : ‖z - (ρ : ℂ) * w‖ ≤ ε) :
    (z.re - a) * T + u * a * T / 2 ≤ |z.im| ∧
      |(z - w).im| < -(z - w).re * B ∧
      (z - w).re ≤ -u * w.re / 2 := by
  have hB : 0 < B := hT.trans hTB
  have hx : z.re ≤ ρ * w.re + ε := by
    have h := (Complex.abs_re_le_norm (z - (ρ : ℂ) * w)).trans he
    simp only [Complex.sub_re, Complex.re_ofReal_mul] at h
    linarith only [(abs_le.mp h).2]
  have hy : |z.im - ρ * w.im| ≤ ε := by
    simpa only [Complex.sub_im, Complex.im_ofReal_mul] using
      (Complex.abs_im_le_norm (z - (ρ : ℂ) * w)).trans he
  have hya : ρ * |w.im| ≤ |z.im| + ε := by
    rw [← abs_of_nonneg hρ, ← abs_mul]
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub (ρ * w.im) z.im).trans
      (by simpa only [abs_sub_comm (ρ * w.im) z.im] using hy))
  have hyb : |(z - w).im| ≤ ε + (1 - ρ) * |w.im| := by
    rw [Complex.sub_im, show z.im - w.im = (z.im - ρ * w.im) + (-(1 - ρ) * w.im) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (hu.le.trans huρ)]
    exact add_le_add_left hy _
  have hua : u * a ≤ (1 - ρ) * a := mul_le_mul_of_nonneg_right huρ ha.le
  have huw : u * a ≤ (1 - ρ) * w.re :=
    hua.trans (mul_le_mul_of_nonneg_left hw (hu.le.trans huρ))
  have htw : (w.re - a) * T ≤ w.re * T :=
    mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) hT.le
  refine ⟨?_, ?_, ?_⟩
  · -- The distance to the V is controlled by the loss in the vertex coordinate.
    rw [hwim] at hya
    linarith only [mul_le_mul_of_nonneg_right hx hT.le, hya,
      mul_le_mul_of_nonneg_right hua hT.le, hεT]
  · -- The sector has the angular slack between the two tangents.
    rw [hwim] at hyb
    have hxB := mul_le_mul_of_nonneg_right hx hB.le
    have hgap := mul_le_mul_of_nonneg_right huw (sub_nonneg.mpr hTB.le)
    have htw' := mul_le_mul_of_nonneg_left htw (hu.le.trans huρ)
    have hpos : 0 < u * a * (B - T) := by positivity
    rw [Complex.sub_re]
    linarith only [hyb, hxB, hgap, htw', hpos, hεB]
  · -- The real-axis decay uses the same loss in radius.
    rw [Complex.sub_re]
    have huw' := mul_le_mul_of_nonneg_right huρ (ha.le.trans hw)
    have hε := (mul_le_mul_iff_of_pos_right hT).mp
      (show 2 * ε * T ≤ (u * a) * T by nlinarith only [hεT, (norm_nonneg _).trans he])
    have hwa := mul_le_mul_of_nonneg_left hw hu.le
    linarith only [hx, huw', hε, hwa]

private theorem qLaplaceContour_dist_lower (a d r' : ℝ) (z : ℂ)
    (hgap : (z.re - a) * Real.tan (Real.pi / 8) + d ≤ |z.im|) :
    d / (1 + Real.tan (Real.pi / 8)) ≤ ‖z - (qLaplaceContour a r').1‖ := by
  let T := Real.tan (Real.pi / 8)
  let w' := (qLaplaceContour a r').1
  have hT : 0 < T := tan_pi_div_eight_pos
  have hw' : |w'.im| = (w'.re - a) * T := (qLaplaceContour_position a r').2
  have him : |z.im| ≤ ‖z - w'‖ + |w'.im| := by
    rw [← sub_le_iff_le_add]
    exact (abs_sub_abs_le_abs_sub z.im w'.im).trans (by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - w'))
  have hre := mul_le_mul_of_nonneg_right (Complex.re_le_norm (w' - z)) hT.le
  rw [Complex.sub_re, norm_sub_rev] at hre
  rw [hw'] at him
  apply (div_le_iff₀ (by positivity : 0 < 1 + T)).mpr
  change (z.re - a) * T + d ≤ |z.im| at hgap
  linarith only [hgap, him, hre]

/-- BCF `contoursrem` at angle `π/8`. Continuous Mellin–Barnes contour
parameters keep the image of the contour and its right-hand region a uniform
positive distance to the left of the V. The sector and real-part bounds are
those used in `detbound` and `expbound`. -/
theorem exists_qLaplaceContour_parameters (q : Ioo (0 : ℝ) 1) (a : Ioo (0 : ℝ) 1) :
    ∃ (c d ε : ℝ) (R δ : ℝ → ℝ), 0 < c ∧ 0 < d ∧ 0 < ε ∧ Continuous R ∧ Continuous δ ∧
      (∀ r, let x := ‖(qLaplaceContour a.1 r).1‖
        R r = 1 + Real.log (1 + 2 * x / ε) / (-Real.log q.1) ∧
        δ r = ε / ((1 - Real.log q.1) * (1 + x))) ∧
      ∀ r : ℝ, 1 / 2 < R r ∧ 0 < δ r ∧ ∀ s : ℂ,
        1 / 2 ≤ s.re → (R r ≤ s.re ∨ |s.im| ≤ δ r) →
        let w := (qLaplaceContour a.1 r).1
        let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
        (z.re - a.1) * Real.tan (Real.pi / 8) + d ≤ |z.im| ∧
        |(z - w).im| < -(z - w).re * Real.tan (Real.pi / 4 - Real.pi / 16) ∧
        (z - w).re ≤ -c * w.re ∧
        ∀ r', d / (1 + Real.tan (Real.pi / 8)) ≤ ‖z - (qLaplaceContour a.1 r').1‖ := by
  let l := Real.log q.1
  let u := 1 - Real.exp (l * (1 / 2))
  let T := Real.tan (Real.pi / 8)
  let B := Real.tan (Real.pi / 4 - Real.pi / 16)
  have hl : l < 0 := Real.log_neg q.2.1 q.2.2
  have hden : 0 < 1 - l := sub_pos.mpr (hl.trans zero_lt_one)
  have hu : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hT : 0 < T := tan_pi_div_eight_pos
  have hTB : T < B := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hB := hT.trans hTB
  have ha : 0 < a.1 := a.2.1
  -- Choose a uniform perturbation size inside both strict geometric margins.
  let ε := min (u * a.1 * T / (2 * (1 + T))) (u * a.1 * (B - T) / (2 * (1 + B)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεT : 2 * (1 + T) * ε ≤ u * a.1 * T :=
    (le_div_iff₀' (by positivity : 0 < 2 * (1 + T))).mp (min_le_left _ _)
  have hεB : 2 * (1 + B) * ε ≤ u * a.1 * (B - T) :=
    (le_div_iff₀' (by positivity : 0 < 2 * (1 + B))).mp (min_le_right _ _)
  let W := fun r : ℝ => (qLaplaceContour a.1 r).1
  have hW : Continuous W := by simp only [W, qLaplaceContour]; fun_prop
  -- Large real part on the tails, small imaginary part on the connecting segments.
  let R := fun r : ℝ => 1 + Real.log (1 + 2 * ‖W r‖ / ε) / (-l)
  let δ := fun r : ℝ => ε / ((1 - l) * (1 + ‖W r‖))
  have hRarg (r : ℝ) : 1 ≤ 1 + 2 * ‖W r‖ / ε := le_add_of_nonneg_right (by positivity)
  have hR : Continuous R := continuous_const.add
    (((continuous_const.add ((hW.norm.const_mul 2).div_const ε)).log
      (fun r => (zero_lt_one.trans_le (hRarg r)).ne')).div_const (-l))
  have hδ : Continuous δ := continuous_const.div
    ((continuous_const.add hW.norm).const_mul (1 - l)) (fun r => (mul_pos hden (by positivity : 0 < 1 + ‖W r‖)).ne')
  refine ⟨u / 2, u * a.1 * T / 2, ε, R, δ, by positivity, by positivity, hε, hR, hδ,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro r
  have hRr : 1 / 2 < R r := lt_of_lt_of_le (by norm_num)
    (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (hRarg r)) (neg_nonneg.mpr hl.le)))
  refine ⟨hRr, div_pos hε (mul_pos hden (by positivity)), fun s hs hregion => ?_⟩
  let ρ := Real.exp (l * s.re)
  let z := Complex.exp ((l : ℂ) * s) * W r
  have hρ : ρ ≤ Real.exp (l * (1 / 2)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs hl.le)
  have hρ1 : ρ ≤ 1 := hρ.trans (by linarith)
  have herror : ‖z - (ρ : ℂ) * W r‖ ≤ ε := by
    apply (mellinBarnes_exp_error l s (W r)).trans
    rcases hregion with htail | hjoin
    · -- On the tails, all rotations have small absolute error.
      have harg := zero_lt_one.trans_le (hRarg r)
      have heq : l * R r = l - Real.log (1 + 2 * ‖W r‖ / ε) := by
        dsimp only [R]
        rw [div_neg, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hl.ne, sub_eq_add_neg]
      have htail' : Real.exp (l * R r) * 2 * ‖W r‖ ≤ ε := by
        rw [heq, Real.exp_sub, Real.exp_log harg, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_iff₀ harg, mul_add, mul_one, mul_comm ε (2 * ‖W r‖ / ε), div_mul_cancel₀ _ hε.ne']
        have h := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hl.le)
          (show 0 ≤ 2 * ‖W r‖ by positivity)
        linarith only [h, hε]
      have hradial : ρ ≤ Real.exp (l * R r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htail hl.le)
      refine le_trans ?_ htail'
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hradial (min_le_left _ _) (by positivity) (Real.exp_pos _).le)
        (norm_nonneg _)
    · -- On the connecting segments, bound the rotation by its angle.
      have hsmall : |l * s.im| ≤ |l| * δ r := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hjoin (abs_nonneg _)
      have hbound : |l| * δ r * ‖W r‖ ≤ ε := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hden (by positivity)), abs_of_neg hl]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hε.le hl.le, mul_nonneg hε.le (norm_nonneg (W r)), hε]
      calc
        ρ * min 2 |l * s.im| * ‖W r‖ ≤ 1 * (|l| * δ r) * ‖W r‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hρ1 ((min_le_right _ _).trans hsmall) (by positivity) zero_le_one)
            (norm_nonneg _)
        _ ≤ ε := by simpa only [one_mul] using hbound
  obtain ⟨hw, hwim⟩ := qLaplaceContour_position a.1 r
  have hunder : u ≤ 1 - ρ := sub_le_sub_left hρ _
  obtain ⟨hgap, hsector, hdecay⟩ :=
    mellinBarnes_sector_and_gap a.1 T B u ε ρ (W r) z ha hT hTB hu hεT hεB
      hw hwim (Real.exp_pos _).le hunder herror
  refine ⟨hgap, hsector, ?_, fun r' => qLaplaceContour_dist_lower a.1 _ r' z hgap⟩
  exact hdecay.trans_eq (by change -u * (W r).re / 2 = -(u / 2) * (W r).re; ring)

private theorem qLaplaceContour_tangent_bound (a r : ℝ) : ‖(qLaplaceContour a r).2‖ ≤ 2 := by
  unfold qLaplaceContour
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  split <;> simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  all_goals linarith only [Real.abs_cos_le_one (Real.pi / 8), Real.abs_sin_le_one (Real.pi / 8)]

/-- BCF `contoursrem`, `gammabound` and `almostthere`. The same contours work for all negative
parameters. The Cauchy gap holds throughout the closing region of `gammasumlemma`,
and the integrable row bound also controls the integrand before the inner integration. -/
theorem exists_qLaplaceContour_family (q : QParameter) (a : Ioo (0 : ℝ) 1) :
    ∃ R δ : ℝ → ℝ, qLaplaceContourAdmissible q a.1 R δ ∧ Continuous R ∧ Continuous δ ∧
      (∃ L : ℝ, ∀ r, δ r ≤ L) ∧
      (∃ D > 0, ∀ r r' : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → (R r ≤ s.re ∨ |s.im| ≤ δ r) →
        D ≤ ‖Complex.exp ((Real.log q.1 : ℂ) * s) * (qLaplaceContour a.1 r).1 -
          (qLaplaceContour a.1 r').1‖) ∧
      ∀ (N : ℕ) (γ : PositiveTime) (ζ : Iio (0 : ℝ)),
      ∃ h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r'),
        Measurable (fun p : ℝ × ℝ => qFredholmKernel N q γ ζ a.1 R δ h p.1 p.2) ∧
        FredholmSeries volume (qFredholmKernel N q γ ζ a.1 R δ h) ∧
        ∃ g : ℝ → ℝ, Integrable g ∧ ∀ r r' t : ℝ,
          ‖qFredholmIntegrand N q γ ζ a.1 R δ r r' t‖ * (2 / Real.pi) ≤ g r * Real.exp (-Real.pi * |t|) := by
  obtain ⟨c, d, ε, R, δ, hc, hd, hε, hR, hδ, hsize, hregion⟩ := exists_qLaplaceContour_parameters q a
  let T := Real.tan (Real.pi / 8)
  have hT : 0 < T := tan_pi_div_eight_pos
  have hposition (r t : ℝ) := mellinBarnesLine_position (hregion r).1 (hregion r).2.1 t
  have hgeometry (r t : ℝ) :=
    (hregion r).2.2 _ (hposition r t).1 ((hposition r t).2.imp (fun he => he.ge) id)
  have hadmissible : qLaplaceContourAdmissible q a.1 R δ := by
    intro r
    refine ⟨(hregion r).1, (hregion r).2.1, fun t => ?_⟩
    obtain ⟨hgap, hsector, _, _⟩ := hgeometry r t
    exact ⟨sub_lt_iff_lt_add'.mp ((lt_div_iff₀ hT).mpr (by linarith only [hgap, hd])), hsector⟩
  refine ⟨R, δ, hadmissible, hR, hδ, ⟨ε, fun r => ?_⟩, ⟨d / (1 + T), by positivity,
    fun r r' s hs ht => ((hregion r).2.2 s hs ht).2.2.2 r'⟩, fun N γ ζ => ?_⟩
  · rw [(hsize r).2]
    exact div_le_self hε.le (one_le_mul_of_one_le_of_one_le
      ((le_sub_self_iff _).mpr (Real.log_nonpos q.2.1.le q.2.2.le)) (le_add_of_nonneg_right (norm_nonneg _)))
  -- Spend half of the exponential decay on the ratio and the Gamma integral.
  let b := γ.1 * c / (1 + T) / 4
  have hb : 0 < b := div_pos (div_pos (mul_pos γ.2 hc) (by positivity)) (by norm_num)
  let e := b / (N + 1)
  have he : 0 < e := by positivity
  let W := fun r => (qLaplaceContour a.1 r).1
  let x := fun r : ℝ => ‖W r‖
  let D := d / (1 + T)
  have hW (r : ℝ) : x r ≤ (1 + T) * (W r).re := by
    obtain ⟨hre, him⟩ := qLaplaceContour_position a.1 r
    change |(W r).im| = ((W r).re - a.1) * T at him
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (a.2.1.le.trans hre), him]
    nlinarith only [mul_nonneg a.2.1.le hT.le]
  obtain ⟨B, n, hB, hpoch⟩ := qLaplaceContour_qPochhammerInf_div_le q a e he
  let A := fun r => (1 + B * x r) ^ n * Real.exp (e * x r)
  obtain ⟨M, hM, hgrowth⟩ := mellinBarnes_row_growth (-Real.log q.1) ε B
    |Real.log (-ζ.1)| b (neg_pos.mpr (Real.log_neg q.2.1 q.2.2)) hε hB.le hb
    (n * (N + 1))
  have hinner (r r' : ℝ) := qFredholmIntegrand_bound N q γ ζ a.1 R δ r r' (hregion r).1
    (hregion r).2.1 (A r) D (by dsimp only [A]; positivity) (by positivity) (c * (W r).re) (by
      intro t
      obtain ⟨_, _, hdecay, hsep⟩ := hgeometry r t
      refine ⟨by simpa only [neg_mul] using hdecay, hsep r', hpoch r _ ?_⟩
      rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
      have hs := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hposition r t).1
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (Real.log_neg q.2.1 q.2.2).le hs)))
  let h := fun r r' => (hinner r r').1
  let C := (Real.exp (Real.pi * 3) / (D * (2 * Real.pi) ^ 2)) * (2 / Real.pi)
  let g := fun r : ℝ => (M * 2 * C) * Real.exp (-(2 * b * Real.cos (Real.pi / 8)) * |r|)
  have hg : Integrable g := (integrable_exp_neg_mul_abs _ (mul_pos (by positivity) cos_pi_div_eight_pos)).const_mul _
  have hK := measurable_qFredholmKernel N q γ ζ a.1 R δ hR.measurable hδ.measurable h
  -- Use the same scalar estimate before and after integrating in t.
  refine ⟨h, hK, ?_⟩
  suffices hbound : ∀ r r', ‖qFredholmKernel N q γ ζ a.1 R δ h r r'‖ ≤ g r ∧
      ∀ t, ‖qFredholmIntegrand N q γ ζ a.1 R δ r r' t‖ * (2 / Real.pi) ≤ g r * Real.exp (-Real.pi * |t|) from
    ⟨fredholm_series_of_row_bound _ _ hK g hg (fun r r' => (hbound r r').1),
      g, hg, fun r r' => (hbound r r').2⟩
  intro r r'
  obtain ⟨hi, ht⟩ := (hinner r r').2
  generalize hcoef : _ * (2 / Real.pi) = P at hi
  suffices hp : P ≤ g r by
    refine ⟨hi.trans hp, fun t => ?_⟩
    apply (mul_le_mul_of_nonneg_right (ht t) (by positivity : 0 ≤ 2 / Real.pi)).trans
    rw [mul_right_comm, hcoef]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  rw [← hcoef]
  have hsize' := hgrowth (x r) (norm_nonneg _)
  rw [← (hsize r).1, show 1 + -Real.log q.1 = 1 - Real.log q.1 by ring, ← (hsize r).2] at hsize'
  let L := (2 * Real.pi + (δ r)⁻¹) * Real.exp (|Real.log (-ζ.1)| * R r) *
    (1 + B * x r) ^ (n * (N + 1)) * (R r + 2 * δ r + 1)
  have hpow : A r ^ (N + 1) = (1 + B * x r) ^ (n * (N + 1)) * Real.exp (b * x r) := by
    dsimp only [A]
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← mul_assoc,
      show (↑(N + 1) : ℝ) * e = b by dsimp only [e]; push_cast; field_simp]
  have hx : Real.cos (Real.pi / 8) * |r| ≤ x r := by
    refine le_trans ?_ (Complex.re_le_norm (W r))
    simpa [W, qLaplaceContour] using le_add_of_nonneg_left (a := Real.cos (Real.pi / 8) * |r|) a.2.1.le
  have hdecay : 4 * b * x r ≤ γ.1 * (c * (W r).re) := by
    rw [show 4 * b * x r = (γ.1 * c) * (x r / (1 + T)) by dsimp only [b]; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm] using hW r)) (mul_pos γ.2 hc).le
  calc
    _ ≤ L * Real.exp (b * x r - γ.1 * (c * (W r).re)) *
        ‖(qLaplaceContour a.1 r).2‖ * C := by
      apply le_of_eq
      rw [hpow, Real.exp_sub, neg_mul, Real.exp_neg]
      dsimp only [L, C]
      ring
    _ ≤ M * Real.exp (b * x r) * Real.exp (b * x r - γ.1 * (c * (W r).re)) * 2 * C := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hsize' (Real.exp_pos _).le) (qLaplaceContour_tangent_bound a.1 r)
        (norm_nonneg _) (by positivity)) (by dsimp only [C]; positivity)
    _ ≤ g r := by
      rw [mul_assoc M, ← Real.exp_add]
      change _ ≤ (M * 2 * C) * Real.exp _
      rw [show ∀ z : ℝ, M * z * 2 * C = (M * 2 * C) * z by intro z; ring]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have hbx := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hb.le)
      linarith only [hdecay, hbx]

/-- BCF `PlancherelfredThm` has an admissible contour with an absolutely convergent series. -/
theorem exists_qLaplaceContour_fredholmSeries (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (a : Ioo (0 : ℝ) 1) :
    ∃ R δ : ℝ → ℝ, qLaplaceContourAdmissible q a.1 R δ ∧
      ∃ h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r'),
        Measurable (fun p : ℝ × ℝ => qFredholmKernel N q γ ζ a.1 R δ h p.1 p.2) ∧
          FredholmSeries volume (qFredholmKernel N q γ ζ a.1 R δ h) := by
  obtain ⟨R, δ, ha, _, _, _, _, H⟩ := exists_qLaplaceContour_family q a
  obtain ⟨h, hm, hF, _⟩ := H N γ ζ
  exact ⟨R, δ, ha, h, hm, hF⟩

open PathLaws.Macdonald in
/-- The last-part moment in BCF `mukdef` is the degree-by-degree sum
of the weighted Plancherel masses in Borodin–Corwin `tag8`. -/
theorem qWhittaker_last_moment_hasSum_degree (N : ℕ) (q : QParameter) (γ : PositiveTime) (k : ℕ) :
    let f := fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))
    Integrable f (qWhittakerLaw N q γ) ∧
      HasSum (fun d => ∑ lam ∈ partitionsOfSize N d, qWhittakerMass N q γ lam * f lam)
        (∫ lam, f lam ∂(qWhittakerLaw N q γ)) := by
  classical
  intro f
  let μ := qWhittakerLaw N q γ
  let hprob := q_whittaker_plancherel_probability N q γ
  let _ := hprob.2
  have hf : Integrable f μ := Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (.of_forall fun lam => by
      rw [Real.norm_of_nonneg (pow_nonneg q.2.1.le _)]
      exact pow_le_one₀ q.2.1.le q.2.2.le)
  -- The counting-density formula identifies each Dirac coefficient with its Plancherel mass.
  have hmass (lam : QPartition N) : (μ {lam}).toReal = qWhittakerMass N q γ lam := by
    rw [show μ = qWhittakerLaw N q γ from rfl, qWhittakerLaw, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (hprob.1 lam)]
  -- Sum the Dirac contributions, then group them by the degree of the partition.
  refine ⟨hf, ?_⟩
  rw [← Measure.sum_smul_dirac μ] at hf
  have hsum := hasSum_integral_measure hf
  simp only [Measure.sum_smul_dirac, integral_smul_measure, integral_dirac, hmass, smul_eq_mul] at hsum
  refine (hsum.tsum_fiberwise partitionSize).congr_fun fun d => ?_
  rw [show partitionSize ⁻¹' {d} = (partitionsOfSize N d : Set (QPartition N)) from
    Set.ext fun _ => mem_partitionsOfSize.symm]
  exact (Finset.tsum_subtype (partitionsOfSize N d) (fun lam => qWhittakerMass N q γ lam * f lam)).symm

/-- The moment generating series in BCF `abgCorproof` equals the
q-Laplace expectation from `deteqn` for negative parameter of modulus below one. -/
theorem qLaplace_moment_series
    (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ)) (hζ : |ζ.1| < 1) :
    (∀ k : ℕ, Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N)))
      (qWhittakerLaw N q γ)) ∧
    Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) ∧
    HasSum (fun k : ℕ => (((ζ.1 : ℂ) ^ k) / qPochhammer q q.1 k).re *
      (∫ lam, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ)))
      (∫ lam, qLaplaceTest N q ζ lam ∂(qWhittakerLaw N q γ)) := by
  let μ := qWhittakerLaw N q γ
  let := (q_whittaker_plancherel_probability N q γ).2
  let x := fun lam : QPartition N => (ζ.1 : ℂ) * (q.1 : ℂ) ^ lam.1 (Fin.last N)
  let f := fun (k : ℕ) lam => ((x lam ^ k) / qPochhammer q q.1 k).re
  let b := fun k : ℕ => |ζ.1| ^ k / ‖qPochhammerInf q q.1‖
  have hx (lam : QPartition N) : ‖x lam‖ ≤ |ζ.1| := by
    simp only [x, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ q.2.1.le q.2.2.le)
  have hbound (k : ℕ) (lam : QPartition N) : ‖f k lam‖ ≤ b k := by
    refine (Complex.abs_re_le_norm _).trans
      (((qLaplace_qBinomial q _ ((hx lam).trans_lt hζ)).2 k).trans ?_)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx lam) k) (norm_nonneg _)
  have hint (k : ℕ) : Integrable (f k) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _ (.of_forall (hbound k))
  -- The geometric majorant is independent of the partition and has finite expectation.
  have hsum : Summable fun k => ∫ lam, ‖f k lam‖ ∂μ := by
    have hb : Summable b := (summable_geometric_of_lt_one (abs_nonneg ζ.1) hζ).div_const _
    refine hb.of_norm_bounded fun k => ?_
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun lam => ‖f k lam‖)
        (.of_forall fun lam => by simpa using hbound k lam))
  -- Take real parts of the pointwise q-binomial identity and interchange sum and integral.
  have htest (lam : QPartition N) : ∑' k, f k lam = qLaplaceTest N q ζ lam :=
    (Complex.hasSum_re (qLaplace_qBinomial q _ ((hx lam).trans_lt hζ)).1).tsum_eq
  refine ⟨fun k => (qWhittaker_last_moment_hasSum_degree N q γ k).1,
    integrable_qLaplaceTest N q γ ζ, ?_⟩
  have hseries := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [htest] at hseries
  have hfactor (k : ℕ) (lam : QPartition N) :
      f k lam = (((ζ.1 : ℂ) ^ k) / qPochhammer q q.1 k).re *
        q.1 ^ (k * lam.1 (Fin.last N)) := by
    simp only [f, x, mul_pow, ← pow_mul, Nat.mul_comm (lam.1 (Fin.last N)) k,
      ← Complex.ofReal_pow, mul_div_right_comm, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simpa only [hfactor, integral_const_mul] using hseries

end
end KPZErgodicity.GridTail
