module

public import PathLaws.Polymer.OCY.OcyQProductStrip
public import PathLaws.Polymer.OCY.OcyQReciprocalGamma
public import PathLaws.Polymer.OCY.OcyQScaledGeometry

@[expose] public section

open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem principal_vertical_representative (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ∃ Y : ℝ, |ε * Y| ≤ Real.pi ∧
      Complex.exp (-(ε * Y : ℝ) * Complex.I) =
        Complex.exp (-(ε * t : ℝ) * Complex.I) := by
  -- Take the principal argument of the rotation and rescale it to the vertical coordinate.
  let z : ℂ := Complex.exp (-(ε * t : ℝ) * Complex.I)
  have h : ε * (-z.arg / ε) = -z.arg := by field_simp
  refine ⟨-z.arg / ε, ?_, ?_⟩
  · rw [h, abs_neg]
    exact Complex.abs_arg_le_pi z
  · rw [h, Complex.ofReal_neg, neg_neg]
    have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem vertical_product_argument (ε : PositiveTime) (r y : ℝ) :
    let q := qWhittakerQ ε
    let w := (qLaplaceContour q.1 (ε.1 * r)).1
    let v := bcfQLogPoint ε r
    let R := bcfQScaledOffset ε r
    w * Complex.exp (-(ε.1 : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)) =
      (q.1 : ℂ) ^ 2 * Complex.exp (-(ε.1 * (v.im + y) : ℝ) * Complex.I) := by
  intro q w v R
  -- Invert the logarithmic coordinate, using the positive real part of the outer ray.
  have hcos : 0 ≤ Real.cos (Real.pi / 8) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
  have hre : q.1 ≤ w.re := by
    simp only [w, qLaplaceContour, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hcos (abs_nonneg _))
  have hw : w ≠ 0 := fun h => q.2.1.not_ge (by simpa only [h, Complex.zero_re] using hre)
  have hlog : Real.log q.1 = -ε.1 := Real.log_exp _
  have hw_exp : Complex.exp (-(ε.1 : ℂ) * v) = w := by
    change Complex.exp (-(ε.1 : ℂ) * (Complex.log w / (Real.log q.1 : ℂ))) = w
    rw [hlog, Complex.ofReal_neg,
      mul_div_cancel₀ _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ε.2.ne')),
      Complex.exp_log hw]
  -- The offset gives Re(v + R + iy) = 2. Separate its real contraction from the rotation.
  have hsplit :
      -(ε.1 : ℂ) * (v + ((R : ℂ) + (y : ℂ) * Complex.I)) =
        (((-ε.1 + -ε.1 : ℝ) : ℂ) + (-(ε.1 * (v.im + y) : ℝ)) * Complex.I) := by
    have hR : R = 2 - v.re := rfl
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero,
        add_zero, zero_add, neg_zero]
    · rw [hR]
      ring
    · ring
  rw [← hw_exp, ← Complex.exp_add, ← mul_add, hsplit, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_add, Complex.ofReal_mul]
  change ((q.1 : ℂ) * (q.1 : ℂ)) * _ = (q.1 : ℂ) ^ 2 * _
  rw [pow_two]

private theorem norm_qPochhammerInf_at_radius_le (q : QParameter) (z : ℂ)
    (hz : ‖z‖ < 1) :
    ‖qPochhammerInf q (‖z‖ : ℂ)‖ ≤ ‖qPochhammerInf q z‖ := by
  -- Reverse triangle inequality gives the minimum of each factor at zero argument.
  have hfactor (j : ℕ) : ‖1 - (‖z‖ : ℂ) * (q.1 : ℂ) ^ j‖ ≤ ‖1 - z * (q.1 : ℂ) ^ j‖ := by
    have hle : ‖z‖ * q.1 ^ j ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ q.2.1.le q.2.2.le)).trans hz.le
    have hreal : (1 : ℂ) - (‖z‖ : ℂ) * (q.1 : ℂ) ^ j = ((1 - ‖z‖ * q.1 ^ j : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hreal, Complex.norm_of_nonneg (sub_nonneg.mpr hle)]
    simpa only [norm_one, norm_mul, norm_pow, Complex.norm_of_nonneg q.2.1.le] using
      (norm_sub_norm_le (1 : ℂ) (z * (q.1 : ℂ) ^ j))
  -- Multiply on finite ranges and pass to the norms of the infinite products.
  apply le_of_tendsto_of_tendsto'
    (PathLaws.Macdonald.tendsto_qPochhammer q (‖z‖ : ℂ)).norm
    (PathLaws.Macdonald.tendsto_qPochhammer q z).norm
  intro n
  simpa only [qPochhammer, norm_prod] using
    (Finset.prod_le_prod₀ (s := Finset.range n)
      (fun j _ => norm_nonneg (1 - (‖z‖ : ℂ) * (q.1 : ℂ) ^ j))
      (fun j _ => hfactor j))

private theorem normalized_product_vertical_le (ε : PositiveTime) (r y Y : ℝ)
    (hY : Complex.exp (-(ε.1 * Y : ℝ) * Complex.I) =
      Complex.exp (-(ε.1 * ((bcfQLogPoint ε r).im + y) : ℝ) * Complex.I)) :
    let R := bcfQScaledOffset ε r
    ‖bcfQNormalizedProduct ε r ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ‖bcfQNormalizedProduct ε r (R : ℂ)‖ * Real.exp (Real.pi * |Y| / 2) := by
  intro R
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  let s := (R : ℂ) + (y : ℂ) * Complex.I
  let z := fun t : ℂ => w * Complex.exp (-(ε.1 : ℂ) * t)
  -- Express the two numerator arguments on the circle of radius q².
  have hrot : z s = (q.1 : ℂ) ^ 2 * Complex.exp (-(ε.1 * Y : ℝ) * Complex.I) :=
    (vertical_product_argument ε r y).trans (congrArg (fun u => (q.1 : ℂ) ^ 2 * u) hY.symm)
  have hzR : ‖z (R : ℂ)‖ = q.1 ^ 2 := by
    have h := vertical_product_argument ε r 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    change z (R : ℂ) = _ at h
    rw [h, ← Complex.ofReal_neg, norm_mul, norm_pow, Complex.norm_of_nonneg q.2.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq₂ : q.1 ^ 2 < 1 := pow_lt_one₀ q.2.1.le q.2.2 (by norm_num)
  have hq_ne : qPochhammerInf q ((q.1 : ℂ) ^ 2) ≠ 0 := by
    apply PathLaws.Macdonald.qPochhammerInf_ne_zero
    rwa [norm_pow, Complex.norm_of_nonneg q.2.1.le]
  -- Use the reciprocal-Gamma estimate at the representative, with the sign of rotation reversed.
  have hγ : ‖qPochhammerInf q (z s) / qPochhammerInf q ((q.1 : ℂ) ^ 2)‖ ≤
      Real.exp (Real.pi * |Y| / 2) := by
    rw [hrot]
    simpa only [mul_neg, Complex.ofReal_neg, mul_comm Complex.I, abs_neg] using
      bcf_q_reciprocal_gamma_two_bound ε (-Y)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hq_ne)] at hγ
  -- The positive-radius product is no larger than the unrotated row numerator.
  have hmin := norm_qPochhammerInf_at_radius_le q (z (R : ℂ)) (hzR.trans_lt hq₂)
  rw [hzR, Complex.ofReal_pow] at hmin
  have hnum : ‖qPochhammerInf q (z s)‖ ≤
      ‖qPochhammerInf q (z (R : ℂ))‖ * Real.exp (Real.pi * |Y| / 2) := by
    rw [mul_comm]
    exact hγ.trans (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le)
  -- Both normalized products have the same exponential norm and row denominator.
  have hs : s.re = R := by simp [s, Complex.mul_re]
  have hnorm (t : ℂ) : ‖bcfQNormalizedProduct ε r t‖ =
      Real.exp (Real.log (1 - q.1) * t.re) * (‖qPochhammerInf q (z t)‖ / ‖qPochhammerInf q w‖) := by
    simp only [bcfQNormalizedProduct, norm_mul, norm_div, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, q, w, z]
  change ‖bcfQNormalizedProduct ε r s‖ ≤ _
  rw [hnorm, hnorm, hs, Complex.ofReal_re]
  calc
    _ ≤ Real.exp (Real.log (1 - q.1) * R) *
        (‖qPochhammerInf q (z (R : ℂ))‖ * Real.exp (Real.pi * |Y| / 2) / ‖qPochhammerInf q w‖) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (norm_nonneg _))
        (Real.exp_pos _).le
    _ = _ := by ring

section

/-- BCF `festatement` and Astra §2B, (6). A principal representative gives
the same rotated numerator and controls the normalized product on every period. -/
theorem bcf_q_normalized_product_vertical :
    ∃ C > (0 : ℝ), ∃ B > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < ε₀ → ∀ r y : ℝ,
        let R := bcfQScaledOffset ε r
        let v := bcfQLogPoint ε r
        ∃ Y : ℝ, |ε.1 * Y| ≤ Real.pi ∧
          Complex.exp (-(ε.1 * Y : ℝ) * Complex.I) =
            Complex.exp (-(ε.1 * (v.im + y) : ℝ) * Complex.I) ∧
          ‖bcfQNormalizedProduct ε r ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            C * Real.exp (B * R + Real.pi * |Y| / 2) := by
  obtain ⟨C, hC, B, hB, hstrip⟩ := bcf_q_normalized_product_strip
  obtain ⟨c, _, D, _, δ, hδ, hgeom⟩ := bcf_q_scaled_geometry
  refine ⟨C, hC, B, hB, min δ (Real.log 2), lt_min hδ (Real.log_pos (by norm_num)), ?_⟩
  intro ε hε r y R v
  obtain ⟨Y, hYsize, hY⟩ := principal_vertical_representative ε.1 ε.2 (v.im + y)
  refine ⟨Y, hYsize, hY, ?_⟩
  -- Apply the strip bound at the real offset and combine the two exponentials.
  have hgeometry := hgeom ε (hε.trans_le (min_le_left _ _)) r r
  have hR : 1 ≤ R := hgeometry.1
  have hd : 0 ≤ Real.tan (Real.pi / 8) / 4 :=
    hgeometry.2.1.le.trans hgeometry.2.2.1
  have hreal := hstrip ε (hε.trans_le (min_le_right _ _)).le r (R : ℂ)
    (by simpa only [Complex.ofReal_re] using zero_le_one.trans hR)
    (by simpa only [Complex.ofReal_im, abs_zero] using hd)
  simpa only [Complex.ofReal_re, Real.exp_add, ← mul_assoc] using
    (normalized_product_vertical_le ε r y Y hY).trans
      (mul_le_mul_of_nonneg_right hreal (Real.exp_pos _).le)

end

end KPZErgodicity.GridTail
