module

public import PathLaws.Polymer.OCY.OcyQScaledGeometry
public import PathLaws.Polymer.OCY.OcyQRadialLogBound
public import PathLaws.Polymer.OCY.OcyQPhaseAbsorption
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

open PathLaws.Polymer.OCY Set

namespace KPZErgodicity.GridTail

noncomputable section

local notation "φ" => (Real.pi / 8)

private theorem detour_cos_pos : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩

private theorem detour_angular_coefficient :
    Real.sin φ * (Real.tan φ / 4) ≤ Real.cos φ / 4 := by
  have hφ : 0 < φ := by linarith only [Real.pi_pos]
  have hb : 0 ≤ Real.sin φ :=
    (Real.sin_pos_of_pos_of_lt_pi hφ (by linarith only [Real.pi_pos])).le
  have htan : Real.tan φ ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hφ.le
      (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])).le
  have hbc : Real.sin φ ≤ Real.cos φ := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ detour_cos_pos, one_mul] at htan
    exact htan
  calc
    Real.sin φ * (Real.tan φ / 4) ≤ Real.sin φ * (1 / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htan (by norm_num)) hb
    _ ≤ Real.cos φ / 4 := by linarith only [hbc]

private theorem detour_ray_coordinates (a t : ℝ) :
    (qLaplaceContour a t).1.re = a + Real.cos φ * |t| ∧
      |(qLaplaceContour a t).1.im| = Real.sin φ * |t| := by
  have hb : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos])
  simp only [qLaplaceContour, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hb, and_self]

private theorem detour_real_part_le (ε : PositiveTime) (r : ℝ) (s : ℂ)
    (hx : 0 ≤ s.re) (hy : |s.im| ≤ bcfQScaledHeight ε r)
    (hd : bcfQScaledHeight ε r ≤ Real.tan φ / 4) :
    let w := (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1
    (w * Complex.exp (-(ε.1 : ℂ) * s)).re ≤
      w.re * Real.exp (-(ε.1 * s.re)) + Real.cos φ * (ε.1 * |r|) * ε.1 / 4 := by
  dsimp only
  let w := (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1
  let h := ε.1 * |r|
  have hh : 0 ≤ h := mul_nonneg ε.2.le (abs_nonneg r)
  obtain ⟨hre, him⟩ := detour_ray_coordinates (qWhittakerQ ε).1 (ε.1 * r)
  rw [abs_mul, abs_of_pos ε.2] at hre him
  change w.re = (qWhittakerQ ε).1 + Real.cos φ * h at hre
  change |w.im| = Real.sin φ * h at him
  have hwre : 0 ≤ w.re := by
    rw [hre]
    exact add_nonneg (qWhittakerQ ε).2.1.le (mul_nonneg detour_cos_pos.le hh)
  -- Expand the rotation and bound the sine by the absolute imaginary coordinate.
  have hexpand :
      (w * Complex.exp (-(ε.1 : ℂ) * s)).re =
        Real.exp (-(ε.1 * s.re)) *
          (w.re * Real.cos (ε.1 * s.im) + w.im * Real.sin (ε.1 * s.im)) := by
    simp only [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, neg_mul, Real.cos_neg, Real.sin_neg]
    ring
  have hsin : |Real.sin (ε.1 * s.im)| ≤ ε.1 * (Real.tan φ / 4) := calc
    _ ≤ |ε.1 * s.im| := Real.abs_sin_le_abs
    _ = ε.1 * |s.im| := by rw [abs_mul, abs_of_pos ε.2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hy.trans hd) ε.2.le
  have himag : w.im * Real.sin (ε.1 * s.im) ≤ Real.cos φ * h * ε.1 / 4 := calc
    _ ≤ |w.im * Real.sin (ε.1 * s.im)| := le_abs_self _
    _ ≤ |w.im| * (ε.1 * (Real.tan φ / 4)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
    _ = (Real.sin φ * (Real.tan φ / 4)) * (h * ε.1) := by rw [him]; ring
    _ ≤ (Real.cos φ / 4) * (h * ε.1) :=
      mul_le_mul_of_nonneg_right detour_angular_coefficient (mul_nonneg hh ε.2.le)
    _ = _ := by ring
  have hcos := mul_le_of_le_one_right hwre (Real.cos_le_one (ε.1 * s.im))
  have hexp : Real.exp (-(ε.1 * s.re)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ε.2.le hx))
  change (w * Complex.exp (-(ε.1 : ℂ) * s)).re ≤ _
  rw [hexpand]
  calc
    _ ≤ Real.exp (-(ε.1 * s.re)) * (w.re + Real.cos φ * h * ε.1 / 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hcos himag) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_add, mul_comm (Real.exp _) w.re]
      exact add_le_add_right
        (mul_le_of_le_one_left
          (div_nonneg (mul_nonneg (mul_nonneg detour_cos_pos.le hh) ε.2.le)
            (by norm_num : (0 : ℝ) ≤ 4)) hexp) _

private theorem detour_exp_gap {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  have hcontract : Real.exp (-t) * (1 + t) ≤ 1 := calc
    _ ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp t)
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hupper : 1 - Real.exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
  have hmul := mul_le_mul_of_nonneg_left hupper ht
  exact ⟨by nlinarith only [hcontract, hmul], hupper⟩

private theorem detour_left_edge (e h q c : ℝ)
    (he : 0 < e) (he' : e ≤ 1 / 2) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hq : q = Real.exp (-e)) :
    e / 2 + (q + c * h) * Real.exp (-(e / 2)) - (q + c * h) + c * h * e / 4 ≤
      e ^ 2 - c * h * e / 8 := by
  -- The vertex contributes a quadratic remainder. The radial contribution
  -- from the real part dominates the error from the detour height.
  obtain ⟨hlower, hupper⟩ := detour_exp_gap (show 0 ≤ e / 2 by positivity)
  have hgap : 1 - q ≤ e := by rw [hq]; exact (detour_exp_gap he.le).2
  have hvertex : (1 - q) * (1 - Real.exp (-(e / 2))) ≤ e * (e / 2) :=
    mul_le_mul hgap hupper (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith only [he]))) he.le
  have hlinear : 3 * e / 8 ≤ 1 - Real.exp (-(e / 2)) := by
    have hsquare := mul_nonneg he.le (sub_nonneg.mpr he')
    nlinarith only [hlower, hsquare]
  have hradial := mul_le_mul_of_nonneg_left hlinear (mul_nonneg hc hh)
  nlinarith only [hlower, hvertex, hradial, sq_nonneg e]

private theorem detour_offset_mul (ε : PositiveTime) (r : ℝ) :
    ε.1 * bcfQScaledOffset ε r =
      2 * ε.1 + Real.log ‖(qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1‖ := by
  have hlog : Real.log (qWhittakerQ ε).1 = -ε.1 := Real.log_exp _
  rw [bcfQScaledOffset, bcfQLogPoint, Complex.div_ofReal_re, Complex.log_re, hlog]
  field_simp [ε.2.ne']
  ring

private theorem detour_convex (T A D G : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ConvexOn ℝ univ (fun z => T * (z + A * Real.exp (-z) - A + D) + G * z) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- The exponential is convex after the change of sign. All other terms are affine.
  have hexp := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hexp ⊢
  rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
  calc
    _ ≤ T * (a * x + b * y + A * (a * Real.exp (-x) + b * Real.exp (-y)) - A + D) +
          G * (a * x + b * y) := by
      gcongr
    _ = _ := by linear_combination T * (A - D) * hab

/-- BCF `pwlimits4` and Astra §2C. Convexity between the left and right
edges of the detour bounds the centered phase after real-offset growth. -/
theorem bcf_q_scaled_detour_phase (τ : PositiveTime) (B : ℝ) :
    ∃ C : ℝ, ∃ a > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < ε₀ → ∀ (r : ℝ) (s : ℂ),
        s.re ∈ Icc (1 / 2) (bcfQScaledOffset ε r) → |s.im| ≤ bcfQScaledHeight ε r →
        bcfQCenteredRealPhase τ ε r s + B * s.re ≤ C - a * |r| := by
  obtain ⟨k, hk, hradial⟩ := bcf_q_radial_log_bound
  obtain ⟨_, _, CGeom, _, εGeom, hεGeom, hgeom⟩ := bcf_q_scaled_geometry
  obtain ⟨CRight, aRight, haRight, εAbs, hεAbs, habsorb⟩ :=
    bcf_q_phase_absorption (3 * τ.1 + |B| * CGeom) (τ.1 * k) (mul_pos τ.2 hk)
  let aLeft := τ.1 * Real.cos φ / 8
  let ε₀ := min (1 / 2) (min (Real.log 2) (min εGeom εAbs))
  have hε₀ : 0 < ε₀ :=
    lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num)) (lt_min hεGeom hεAbs))
  refine ⟨max (τ.1 + B / 2) (CRight + 2 * τ.1 + |B| * CGeom),
    min aLeft aRight, lt_min (div_pos (mul_pos τ.2 detour_cos_pos) (by norm_num)) haRight,
    ε₀, hε₀, ?_⟩
  intro ε hε r s hx hy
  obtain ⟨hehalf, hε⟩ := lt_min_iff.mp hε
  obtain ⟨helog, hε⟩ := lt_min_iff.mp hε
  obtain ⟨hegeom, heabs⟩ := lt_min_iff.mp hε
  obtain ⟨hR, _, hd, hRupper, _⟩ := hgeom ε hegeom r r
  let q := (qWhittakerQ ε).1
  let w := (qLaplaceContour q (ε.1 * r)).1
  let h := ε.1 * |r|
  let c := Real.cos φ
  let A := w.re
  let R := bcfQScaledOffset ε r
  let L := ε.1 * R
  let F := fun z : ℝ =>
    (τ.1 / ε.1 ^ 2) * (z + A * Real.exp (-z) - A + c * h * ε.1 / 4) + (B / ε.1) * z
  have hq : 0 < q := (qWhittakerQ ε).2.1
  have hτscale : 0 ≤ τ.1 / ε.1 ^ 2 := div_nonneg τ.2.le (sq_nonneg _)
  have hh : 0 ≤ h := mul_nonneg ε.2.le (abs_nonneg r)
  have hc : 0 < c := detour_cos_pos
  have hA : A = q + c * h := by
    simpa only [A, w, h, c, abs_mul, abs_of_pos ε.2] using
      (detour_ray_coordinates q (ε.1 * r)).1
  have hApos : 0 < A := by
    rw [hA]
    exact add_pos_of_pos_of_nonneg hq (mul_nonneg hc.le hh)
  -- Use the angular bound to dominate the phase by the convex real function.
  have hmain : bcfQCenteredRealPhase τ ε r s + B * s.re ≤ F (ε.1 * s.re) := by
    have hx₀ : 0 ≤ s.re := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1
    have hreal := detour_real_part_le ε r s hx₀ hy hd
    change (w * Complex.exp (-(ε.1 : ℂ) * s)).re ≤
      A * Real.exp (-(ε.1 * s.re)) + c * h * ε.1 / 4 at hreal
    have hscale : B / ε.1 * (ε.1 * s.re) = B * s.re := by
      rw [← mul_assoc, div_mul_cancel₀ _ ε.2.ne']
    change τ.1 / ε.1 ^ 2 * (ε.1 * s.re + (w * Complex.exp (-(ε.1 : ℂ) * s)).re - A) +
      B * s.re ≤ _
    dsimp only [F]
    rw [hscale]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hτscale
    linarith only [hreal]
  -- At the left endpoint the residual radial term is linear in the row.
  have hleft : F (ε.1 / 2) ≤ τ.1 + B / 2 - aLeft * |r| := by
    have hleft₀ := detour_left_edge ε.1 h q c ε.2 hehalf.le hh hc.le rfl
    rw [← hA] at hleft₀
    calc
      _ ≤ (τ.1 / ε.1 ^ 2) * (ε.1 ^ 2 - c * h * ε.1 / 8) + (B / ε.1) * (ε.1 / 2) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hleft₀ hτscale) _
      _ = _ := by
        dsimp only [aLeft, h, c]
        field_simp [ε.2.ne']
        ring
  -- At the right endpoint the offset contracts the row radius to q².
  have hL : L = 2 * ε.1 + Real.log ‖w‖ := detour_offset_mul ε r
  have hM : 0 < ‖w‖ := hApos.trans_le (Complex.re_le_norm w)
  have hradcontract : ‖w‖ * Real.exp (-L) = q ^ 2 := by
    have hqexp : q = Real.exp (-ε.1) := rfl
    rw [hL, show -(2 * ε.1 + Real.log ‖w‖) = (-ε.1 + -ε.1) - Real.log ‖w‖ by ring,
      Real.exp_sub, Real.exp_log hM, mul_comm ‖w‖, div_mul_cancel₀ _ hM.ne',
      Real.exp_add, hqexp, pow_two]
  have hAcontract : A * Real.exp (-L) ≤ q ^ 2 :=
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm w) (Real.exp_pos _).le).trans hradcontract.le
  -- The radial logarithm contributes the same loss as on the vertical rays.
  have hLrad : L ≤ ε.1 + c * h / q - k * h ^ 2 / (1 + h) := by
    have hlog := hradial ε helog.le r
    change Real.log ‖w‖ ≤ -ε.1 + c * h / q - k * h ^ 2 / (1 + h) at hlog
    linarith only [hL, hlog]
  have hqhalf : 1 / 2 ≤ q := by
    change 1 / 2 ≤ Real.exp (-ε.1)
    linarith only [hehalf, Real.add_one_le_exp (-ε.1)]
  obtain ⟨hgapLower, hgapUpper⟩ := detour_exp_gap ε.2.le
  change ε.1 - ε.1 ^ 2 ≤ 1 - q at hgapLower
  change 1 - q ≤ ε.1 at hgapUpper
  have hgap : 0 ≤ 1 - q := sub_nonneg.mpr (qWhittakerQ ε).2.2.le
  have hcenter : ε.1 + q ^ 2 - q ≤ 2 * ε.1 ^ 2 := by
    have hsquare := mul_le_mul hgapUpper hgapUpper hgap ε.2.le
    nlinarith only [hgapLower, hsquare]
  have hch : c * h ≤ h := mul_le_of_le_one_left hh (Real.cos_le_one φ)
  have hquot : c * h / q ≤ 2 * h := by
    apply (div_le_iff₀ hq).2
    have hmul := mul_le_mul_of_nonneg_right hqhalf hh
    linarith only [hch, hmul]
  have hcross : c * h / q - c * h ≤ 2 * ε.1 * h := calc
    _ = (c * h / q) * (1 - q) := by field_simp [hq.ne']
    _ ≤ (2 * h) * ε.1 := mul_le_mul hquot hgapUpper hgap (by positivity)
    _ = _ := by ring
  have hang : c * h * ε.1 / 4 ≤ ε.1 * h := by
    have hmul := mul_le_mul_of_nonneg_right hch ε.2.le
    nlinarith only [hmul, mul_nonneg hh ε.2.le]
  have hrightRad :
      L + A * Real.exp (-L) - A + c * h * ε.1 / 4 ≤
        2 * ε.1 ^ 2 + 3 * ε.1 * h - k * h ^ 2 / (1 + h) := by
    linarith only [hAcontract, hLrad, hA, hcenter, hcross, hang]
  -- Absorb the real-offset growth and the linear errors into the radial loss.
  have hBR : (B / ε.1) * L ≤ |B| * CGeom * (1 + |r|) := calc
    _ = B * R := by dsimp only [L]; rw [← mul_assoc, div_mul_cancel₀ _ ε.2.ne']
    _ ≤ |B| * R := mul_le_mul_of_nonneg_right (le_abs_self B) (zero_le_one.trans hR)
    _ ≤ |B| * (CGeom * (1 + |r|)) := mul_le_mul_of_nonneg_left hRupper (abs_nonneg B)
    _ = _ := by ring
  have hscaled :
      (τ.1 / ε.1 ^ 2) * (2 * ε.1 ^ 2 + 3 * ε.1 * h - k * h ^ 2 / (1 + h)) =
        2 * τ.1 + 3 * τ.1 * |r| - (τ.1 * k) * |r| ^ 2 / (1 + ε.1 * |r|) := by
    dsimp only [h]
    field_simp [ε.2.ne', (show 0 < 1 + ε.1 * |r| by positivity).ne']
  have hright : F L ≤ CRight + 2 * τ.1 + |B| * CGeom - aRight * |r| := by
    have hrow := habsorb ε.1 ⟨ε.2, heabs⟩ r
    calc
      _ ≤ (τ.1 / ε.1 ^ 2) * (2 * ε.1 ^ 2 + 3 * ε.1 * h - k * h ^ 2 / (1 + h)) +
          |B| * CGeom * (1 + |r|) :=
        add_le_add (mul_le_mul_of_nonneg_left hrightRad hτscale) hBR
      _ ≤ _ := by rw [hscaled]; linarith only [hrow]
  -- Interpolate across the entire detour, including the short central segment.
  have hmem : ε.1 * s.re ∈ Icc (ε.1 / 2) L := by
    constructor
    · simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hx.1 ε.2.le
    · exact mul_le_mul_of_nonneg_left hx.2 ε.2.le
  have hconv : ConvexOn ℝ univ F :=
    detour_convex _ _ _ _ hτscale hApos.le
  refine hmain.trans ((hconv.le_max_of_mem_Icc (mem_univ _) (mem_univ _) hmem).trans
    (max_le ?_ ?_))
  · exact hleft.trans (sub_le_sub (le_max_left ..)
      (mul_le_mul_of_nonneg_right (min_le_left ..) (abs_nonneg r)))
  · exact hright.trans (sub_le_sub (le_max_right ..)
      (mul_le_mul_of_nonneg_right (min_le_right ..) (abs_nonneg r)))

end

end KPZErgodicity.GridTail
