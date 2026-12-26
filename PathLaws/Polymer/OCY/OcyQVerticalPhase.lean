module

public import PathLaws.Polymer.OCY.OcyQScaledGeometry
public import PathLaws.Polymer.OCY.OcyQRadialLogBound
public import PathLaws.Polymer.OCY.OcyQPhaseAbsorption

@[expose] public section

open PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

private lemma scaled_ray_re (ε : PositiveTime) (r : ℝ) :
    (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1.re =
      (qWhittakerQ ε).1 + Real.cos (Real.pi / 8) * (ε.1 * |r|) := by
  simp only [qLaplaceContour, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, abs_mul, abs_of_pos ε.2]

private lemma scaled_offset_mul (ε : PositiveTime) (r : ℝ) :
    ε.1 * bcfQScaledOffset ε r =
      2 * ε.1 + Real.log ‖(qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1‖ := by
  have hlog : Real.log (qWhittakerQ ε).1 = -ε.1 := Real.log_exp _
  rw [bcfQScaledOffset, bcfQLogPoint, Complex.div_ofReal_re, Complex.log_re, hlog]
  field_simp [ε.2.ne']
  ring

private lemma scaled_vertical_phase_eq (τ ε : PositiveTime) (r y Y : ℝ)
    (hperiod : Complex.exp (-(ε.1 * Y : ℝ) * Complex.I) =
      Complex.exp (-(ε.1 * ((bcfQLogPoint ε r).im + y) : ℝ) * Complex.I)) :
    let R := bcfQScaledOffset ε r
    let q := qWhittakerQ ε
    bcfQCenteredRealPhase τ ε r ((R : ℂ) + (y : ℂ) * Complex.I) =
      τ.1 / ε.1 ^ 2 * (ε.1 * R + q.1 ^ 2 -
        (qLaplaceContour q.1 (ε.1 * r)).1.re -
        q.1 ^ 2 * (1 - Real.cos (ε.1 * Y))) := by
  let R := bcfQScaledOffset ε r
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  let v := bcfQLogPoint ε r
  let s : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
  change bcfQCenteredRealPhase τ ε r s = _
  -- Exponentiating the logarithmic point recovers the original ray.
  have hcos : 0 ≤ Real.cos (Real.pi / 8) :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩).le
  have hwre : 0 < w.re := by
    change 0 < (qLaplaceContour q.1 (ε.1 * r)).1.re
    rw [scaled_ray_re]
    exact add_pos_of_pos_of_nonneg q.2.1
      (mul_nonneg hcos (mul_nonneg ε.2.le (abs_nonneg r)))
  have hw : w ≠ 0 := by
    intro hw
    rw [hw, Complex.zero_re] at hwre
    exact (lt_irrefl 0) hwre
  have hlog : Real.log q.1 = -ε.1 := Real.log_exp _
  have hεc : (ε.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ε.2.ne'
  have hv : Complex.exp (-(ε.1 : ℂ) * v) = w := by
    change Complex.exp (-(ε.1 : ℂ) * (Complex.log w / (Real.log q.1 : ℂ))) = w
    rw [hlog, Complex.ofReal_neg, mul_div_cancel₀ _ (neg_ne_zero.mpr hεc),
      Complex.exp_log hw]
  -- The real coordinate of v+s gives q², and the angular coordinate can be
  -- replaced by the selected representative through the equality of exponentials.
  have hsre : s.re = R := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hvsre : (v + s).re = 2 := by
    rw [Complex.add_re, hsre]
    change v.re + (2 - v.re) = 2
    ring
  have hvsim : (v + s).im = v.im + y := by rw [Complex.add_im, hsim]
  have hcos_period : Real.cos (ε.1 * Y) = Real.cos (ε.1 * (v.im + y)) := by
    simpa only [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg] using
      congrArg Complex.re hperiod
  have hreal : (w * Complex.exp (-(ε.1 : ℂ) * s)).re = q.1 ^ 2 * Real.cos (ε.1 * Y) := by
    rw [← hv, ← Complex.exp_add, ← mul_add, Complex.exp_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero, neg_mul, Real.cos_neg,
      hvsre, hvsim, ← hcos_period]
    have hq : Real.exp (-(ε.1 * 2)) = q.1 ^ 2 := by
      change Real.exp (-(ε.1 * 2)) = Real.exp (-ε.1) ^ 2
      rw [show -(ε.1 * 2) = -ε.1 + -ε.1 by ring, Real.exp_add, pow_two]
    rw [hq]
  change τ.1 / ε.1 ^ 2 * (ε.1 * s.re +
    (w * Complex.exp (-(ε.1 : ℂ) * s)).re - w.re) = _
  rw [hsre, hreal]
  change τ.1 / ε.1 ^ 2 * (ε.1 * R + q.1 ^ 2 * Real.cos (ε.1 * Y) - w.re) =
    τ.1 / ε.1 ^ 2 * (ε.1 * R + q.1 ^ 2 - w.re - q.1 ^ 2 * (1 - Real.cos (ε.1 * Y)))
  ring

private lemma one_sub_qWhittakerQ_le (ε : PositiveTime) :
    1 - (qWhittakerQ ε).1 ≤ ε.1 := by
  have h := Real.add_one_le_exp (-ε.1)
  change -ε.1 + 1 ≤ (qWhittakerQ ε).1 at h
  linarith only [h]

private lemma q_radial_centering (ε : PositiveTime) :
    ε.1 + (qWhittakerQ ε).1 ^ 2 - (qWhittakerQ ε).1 ≤ 2 * ε.1 ^ 2 := by
  let q := (qWhittakerQ ε).1
  have hgap : 1 - q ≤ ε.1 := one_sub_qWhittakerQ_le ε
  -- Use (1+ε)q ≤ 1 to control the error in the linear approximation to q.
  have hcontract : q * (1 + ε.1) ≤ 1 := calc
    q * (1 + ε.1) ≤ q * Real.exp ε.1 :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp ε.1)
        (qWhittakerQ ε).2.1.le
    _ = 1 := by
      change Real.exp (-ε.1) * Real.exp ε.1 = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hgapnn : 0 ≤ 1 - q := sub_nonneg.mpr (qWhittakerQ ε).2.2.le
  change ε.1 + q ^ 2 - q ≤ 2 * ε.1 ^ 2
  nlinarith only [hcontract, mul_le_mul_of_nonneg_left hgap ε.2.le,
    mul_le_mul hgap hgap hgapnn ε.2.le]

private lemma vertical_angular_loss (τ ε : PositiveTime) (q Y : ℝ) (hq : 1 / 2 ≤ q)
    (hY : |ε.1 * Y| ≤ Real.pi) :
    (τ.1 / (2 * Real.pi ^ 2)) * Y ^ 2 ≤
      (τ.1 / ε.1 ^ 2) * (q ^ 2 * (1 - Real.cos (ε.1 * Y))) := by
  -- The principal-period cosine bound gives a uniform Gaussian coefficient.
  have hcos := Real.cos_le_one_sub_mul_cos_sq hY
  have hcos' : 2 / Real.pi ^ 2 * (ε.1 * Y) ^ 2 ≤ 1 - Real.cos (ε.1 * Y) := by
    linarith only [hcos]
  have hq2 : (1 / 4 : ℝ) ≤ q ^ 2 := by
    nlinarith only [hq, sq_nonneg (q - 1 / 2)]
  calc
    (τ.1 / (2 * Real.pi ^ 2)) * Y ^ 2 =
        (τ.1 / ε.1 ^ 2) * (1 / 4 * (2 / Real.pi ^ 2 * (ε.1 * Y) ^ 2)) := by
      field_simp [ε.2.ne', Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hq2 hcos' (by positivity) (sq_nonneg q))
      (div_nonneg τ.2.le (sq_nonneg _))

private lemma vertical_angular_absorption (L k Y : ℝ) (hk : 0 < k) :
    L * |Y| - k * Y ^ 2 ≤ L ^ 2 / (4 * k) := by
  -- Complete the square in the absolute value of the principal angle.
  apply (le_div_iff₀ (show 0 < 4 * k by positivity)).2
  have hsq : 0 ≤ (2 * k * |Y| - L) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, sq_abs] at hsq
  nlinarith only [hsq]

section

/-- BCF `pwlimits4` and Astra §2C. The centered vertical phase absorbs both
the real-offset growth and linear growth in a principal angular period. -/
theorem bcf_q_scaled_vertical_phase (τ : PositiveTime) (B L : ℝ) :
    ∃ C : ℝ, ∃ a > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < ε₀ → ∀ r y Y : ℝ,
        let R := bcfQScaledOffset ε r
        let v := bcfQLogPoint ε r
        |ε.1 * Y| ≤ Real.pi →
        Complex.exp (-(ε.1 * Y : ℝ) * Complex.I) =
          Complex.exp (-(ε.1 * (v.im + y) : ℝ) * Complex.I) →
        bcfQCenteredRealPhase τ ε r ((R : ℂ) + (y : ℂ) * Complex.I) + B * R + L * |Y| ≤
          C - a * |r| := by
  obtain ⟨k, hk, hradial⟩ := bcf_q_radial_log_bound
  obtain ⟨_, _, _, _, εGeom, hεGeom, hgeom⟩ := bcf_q_scaled_geometry
  let kY := τ.1 / (2 * Real.pi ^ 2)
  have hkY : 0 < kY := div_pos τ.2 (by positivity)
  obtain ⟨C, a, ha, εAbs, hεAbs, habsorb⟩ :=
    bcf_q_phase_absorption (2 * τ.1 + 2 * |B|) (τ.1 * k) (mul_pos τ.2 hk)
  refine ⟨C + 2 * τ.1 + |B| + L ^ 2 / (4 * kY), a, ha,
    min (Real.log 2) (min εGeom εAbs), lt_min (Real.log_pos (by norm_num)) (lt_min hεGeom hεAbs),
    ?_⟩
  intro ε hε r y Y R v hY hperiod
  let q := (qWhittakerQ ε).1
  let h := ε.1 * |r|
  let c := Real.cos (Real.pi / 8)
  let A := (qLaplaceContour q (ε.1 * r)).1.re
  have hεlog := (lt_min_iff.mp hε).1
  obtain ⟨hεgeom, hεabs⟩ := lt_min_iff.mp (lt_min_iff.mp hε).2
  have hq : 1 / 2 ≤ q := by
    change 1 / 2 ≤ Real.exp (-ε.1)
    calc
      (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      _ ≤ Real.exp (-ε.1) := Real.exp_le_exp.mpr (neg_le_neg hεlog.le)
  have hqpos : 0 < q := (qWhittakerQ ε).2.1
  have hh : 0 ≤ h := mul_nonneg ε.2.le (abs_nonneg r)
  have hch : c * h ≤ h := mul_le_of_le_one_left hh (Real.cos_le_one _)
  have hgap : 0 ≤ 1 - q := sub_nonneg.mpr (qWhittakerQ ε).2.2.le
  have hgap' : 1 - q ≤ ε.1 := one_sub_qWhittakerQ_le ε
  have hA : A = q + c * h := scaled_ray_re ε r
  -- Apply (7) to εR = 2ε + log |w|, keeping the radial loss.
  have hRrad : ε.1 * R ≤ ε.1 + c * h / q - k * h ^ 2 / (1 + h) := by
    have hlog := hradial ε hεlog.le r
    change Real.log ‖(qLaplaceContour q (ε.1 * r)).1‖ ≤
      -ε.1 + c * h / q - k * h ^ 2 / (1 + h) at hlog
    rw [scaled_offset_mul]
    linarith only [hlog]
  have hqinv : q⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hqpos]
    linarith only [hq]
  have hchq : c * h / q ≤ 2 * h := by
    rw [div_eq_mul_inv]
    calc
      c * h * q⁻¹ ≤ h * q⁻¹ := mul_le_mul_of_nonneg_right hch (inv_nonneg.mpr hqpos.le)
      _ ≤ h * 2 := mul_le_mul_of_nonneg_left hqinv hh
      _ = 2 * h := mul_comm _ _
  have hRupper : R ≤ 1 + 2 * |r| := by
    apply (mul_le_mul_iff_right₀ ε.2).mp
    have hloss : 0 ≤ k * h ^ 2 / (1 + h) := by positivity
    change ε.1 * R ≤ ε.1 * (1 + 2 * |r|)
    have hscale : ε.1 * (1 + 2 * |r|) = ε.1 + 2 * h := by dsimp [h]; ring
    linarith only [hRrad, hchq, hloss, hscale]
  have hRlow : 1 ≤ R := (hgeom ε hεgeom r r).1
  have hBR : B * R ≤ |B| + 2 * |B| * |r| := calc
    B * R ≤ |B| * R := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith only [hRlow])
    _ ≤ |B| * (1 + 2 * |r|) := mul_le_mul_of_nonneg_left hRupper (abs_nonneg B)
    _ = _ := by ring
  -- Centering at the vertex leaves O(ε²), and 1/q − 1 contributes O(ε h).
  have hcross : c * h / q - c * h ≤ 2 * ε.1 * h := calc
    c * h / q - c * h = (c * h / q) * (1 - q) := by field_simp [hqpos.ne']
    _ ≤ (2 * h) * ε.1 := mul_le_mul hchq hgap' hgap (by positivity)
    _ = _ := by ring
  have hcenter : ε.1 * R + q ^ 2 - A ≤
      2 * ε.1 ^ 2 + 2 * ε.1 * h - k * h ^ 2 / (1 + h) := by
    have hqcenter : ε.1 + q ^ 2 - q ≤ 2 * ε.1 ^ 2 := q_radial_centering ε
    linarith only [hA, hRrad, hcross, hqcenter]
  have hrad : (τ.1 / ε.1 ^ 2) * (ε.1 * R + q ^ 2 - A) ≤
      2 * τ.1 + 2 * τ.1 * |r| - (τ.1 * k) * |r| ^ 2 / (1 + ε.1 * |r|) := calc
    _ ≤ (τ.1 / ε.1 ^ 2) * (2 * ε.1 ^ 2 + 2 * ε.1 * h - k * h ^ 2 / (1 + h)) :=
      mul_le_mul_of_nonneg_left hcenter (div_nonneg τ.2.le (sq_nonneg _))
    _ = _ := by
      dsimp only [h]
      field_simp [ε.2.ne', (add_pos_of_pos_of_nonneg zero_lt_one hh).ne']
  -- Absorb the two linear terms using the radial estimate and the angular square.
  have hrow := habsorb ε.1 ⟨ε.2, hεabs⟩ r
  have hangle := vertical_angular_loss τ ε q Y hq hY
  have hlinear := vertical_angular_absorption L kY Y hkY
  rw [scaled_vertical_phase_eq τ ε r y Y hperiod, mul_sub]
  change (τ.1 / ε.1 ^ 2) * (ε.1 * R + q ^ 2 - A) -
    (τ.1 / ε.1 ^ 2) * (q ^ 2 * (1 - Real.cos (ε.1 * Y))) + B * R + L * |Y| ≤ _
  change kY * Y ^ 2 ≤ _ at hangle
  rw [add_mul] at hrow
  linarith only [hrad, hBR, hrow, hangle, hlinear]

end

end KPZErgodicity.GridTail
