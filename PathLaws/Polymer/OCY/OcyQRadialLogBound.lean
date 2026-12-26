module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceDefs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Set

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private lemma qLaplaceContour_fst_norm_sq (q t : ℝ) :
    ‖(qLaplaceContour q t).1‖ ^ 2 =
      q ^ 2 + |t| ^ 2 + 2 * q * |t| * Real.cos (Real.pi / 8) := by
  -- The imaginary coordinate uses the signed ray parameter, whose square equals |t|².
  rw [← Complex.normSq_eq_norm_sq]
  simp only [qLaplaceContour, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
  nlinarith only [sq_abs t, Real.sin_sq_add_cos_sq (Real.pi / 8)]

private lemma radial_polynomial_pos {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    0 < 1 + 2 * c * z + z ^ 2 := by positivity

private lemma hasDerivAt_sq_real (z : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
  simpa using (hasDerivAt_pow 2 z)

private lemma hasDerivAt_centered_log_radius {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    HasDerivAt (fun x => c * x - Real.log (1 + 2 * c * x + x ^ 2) / 2)
      (z * (2 * c ^ 2 - 1 + c * z) / (1 + 2 * c * z + z ^ 2)) z := by
  -- Differentiate log H using half the logarithm of its positive square.
  have hpos := radial_polynomial_pos hc hz
  have hlin : HasDerivAt (fun x : ℝ => 2 * c * x) (2 * c) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (2 * c)
  have hpoly : HasDerivAt (fun x => 1 + 2 * c * x + x ^ 2) (2 * c + 2 * z) z := by
    exact (hlin.const_add 1).add (hasDerivAt_sq_real z)
  have hc' : HasDerivAt (fun x : ℝ => c * x) c z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul c
  have hderiv := hc'.sub ((hpoly.log hpos.ne').div_const 2)
  have hslope :
      c - (2 * c + 2 * z) / (1 + 2 * c * z + z ^ 2) / 2 =
        z * (2 * c ^ 2 - 1 + c * z) / (1 + 2 * c * z + z ^ 2) := by
    field_simp [hpos.ne']
    ring
  rw [← hslope]
  exact hderiv

private lemma hasDerivAt_radial_fraction {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x)) (z * (z + 2) / (1 + z) ^ 2) z := by
  -- Apply the quotient rule to the quadratic-to-linear loss.
  have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 z :=
    (hasDerivAt_id z).const_add 1
  have hne : 1 + z ≠ 0 := by positivity
  convert (hasDerivAt_sq_real z).div hden hne using 1
  ring

private lemma centered_log_radius_deriv_lower {c z : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (ha : 0 < 2 * c ^ 2 - 1) (hz : 0 ≤ z) :
    (2 * c ^ 2 - 1) * z / (1 + z) ≤
      z * (2 * c ^ 2 - 1 + c * z) / (1 + 2 * c * z + z ^ 2) := by
  -- Bound the denominator by (1+z)² and the numerator from below using c ≥ 2c²−1.
  have hac : 2 * c ^ 2 - 1 ≤ c := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁) (show 0 ≤ 2 * c + 1 by positivity)]
  have hden : 1 + 2 * c * z + z ^ 2 ≤ (1 + z) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁) hz]
  have hnum : 0 ≤ z * (2 * c ^ 2 - 1 + c * z) := by positivity
  calc
    (2 * c ^ 2 - 1) * z / (1 + z) =
        ((2 * c ^ 2 - 1) * z * (1 + z)) / (1 + z) ^ 2 := by
      have hne : 1 + z ≠ 0 := by positivity
      field_simp [hne]
    _ ≤ z * (2 * c ^ 2 - 1 + c * z) / (1 + z) ^ 2 := by
      apply (div_le_div_iff_of_pos_right (by positivity)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg z)]
    _ ≤ _ := div_le_div_of_nonneg_left hnum (radial_polynomial_pos hc hz) hden

private lemma radial_log_sqrt_le {c z : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (ha : 0 < 2 * c ^ 2 - 1) (hz : 0 ≤ z) :
    Real.log (Real.sqrt (1 + 2 * c * z + z ^ 2)) ≤
      c * z - ((2 * c ^ 2 - 1) / 2) * (z ^ 2 / (1 + z)) := by
  let k : ℝ := (2 * c ^ 2 - 1) / 2
  -- Compare the centered logarithm with k times the proposed loss.
  let difference := fun x : ℝ =>
    c * x - Real.log (1 + 2 * c * x + x ^ 2) / 2 - k * (x ^ 2 / (1 + x))
  have hderiv (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt difference
        (x * (2 * c ^ 2 - 1 + c * x) / (1 + 2 * c * x + x ^ 2) -
          k * (x * (x + 2) / (1 + x) ^ 2)) x :=
    (hasDerivAt_centered_log_radius hc hx).sub ((hasDerivAt_radial_fraction hx).const_mul k)
  have hcompare (x : ℝ) (hx : 0 ≤ x) :
      k * (x * (x + 2) / (1 + x) ^ 2) ≤ (2 * c ^ 2 - 1) * x / (1 + x) := by
    have hne : 1 + x ≠ 0 := by positivity
    calc
      k * (x * (x + 2) / (1 + x) ^ 2) ≤ k * (x * (2 * (1 + x)) / (1 + x) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg ha.le (by norm_num))
        apply (div_le_div_iff_of_pos_right (by positivity)).2
        exact mul_le_mul_of_nonneg_left (by linarith only [hx]) hx
      _ = _ := by
        dsimp [k]
        field_simp [hne]
  -- Integrate the derivative comparison by monotonicity, starting at zero.
  have hmono : MonotoneOn difference (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x hx.le).deriv]
      exact sub_nonneg.mpr ((hcompare x hx.le).trans
        (centered_log_radius_deriv_lower hc hc₁ ha hx.le))
  have hzero : difference 0 = 0 := by simp [difference]
  have hbound : 0 ≤ difference z := by
    rw [← hzero]
    exact hmono (le_refl 0) hz hz
  rw [Real.log_sqrt (radial_polynomial_pos hc hz).le]
  dsimp only [difference, k] at hbound
  linarith only [hbound]

private lemma radial_fraction_le {h z : ℝ} (hh : 0 ≤ h) (hhz : h ≤ z) :
    h ^ 2 / (1 + h) ≤ z ^ 2 / (1 + z) := by
  -- After clearing the positive denominators the difference factors by z − h.
  have hz := hh.trans hhz
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hhz) (show 0 ≤ z + h + z * h by positivity)]

section

/-- Astra §2C, (7), for the centered phase of BCF `pwlimits4`.
The logarithmic radius has a quadratic loss at the vertex and a linear loss far out. -/
theorem bcf_q_radial_log_bound :
    ∃ c₁ > (0 : ℝ), ∀ (ε : PositiveTime), ε.1 ≤ Real.log 2 → ∀ r : ℝ,
      let q := qWhittakerQ ε
      let h := ε.1 * |r|
      Real.log ‖(qLaplaceContour q.1 (ε.1 * r)).1‖ ≤
        -ε.1 + Real.cos (Real.pi / 8) * h / q.1 - c₁ * h ^ 2 / (1 + h) := by
  -- The angle fixes a strictly positive coefficient independent of ε and r.
  let c := Real.cos (Real.pi / 8)
  have hc : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hc₁ : c ≤ 1 := Real.cos_le_one _
  have ha : 0 < 2 * c ^ 2 - 1 := by
    change 0 < 2 * Real.cos (Real.pi / 8) ^ 2 - 1
    rw [← Real.cos_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  let k := (2 * c ^ 2 - 1) / 2
  have hk : 0 < k := div_pos ha (by norm_num)
  refine ⟨k, hk, ?_⟩
  intro ε _hε r q h
  -- Normalize the radius by q and put z = h/q.
  have hq : 0 < q.1 := q.2.1
  have hlogq : Real.log q.1 = -ε.1 := Real.log_exp _
  have hh : 0 ≤ h := mul_nonneg ε.2.le (abs_nonneg r)
  have habs : |ε.1 * r| = h := by rw [abs_mul, abs_of_pos ε.2]
  let z := h / q.1
  have hz : 0 ≤ z := div_nonneg hh hq.le
  have hqz : q.1 * z = h := by
    dsimp only [z]
    field_simp [hq.ne']
  have hpos := radial_polynomial_pos hc hz
  have hnorm : ‖(qLaplaceContour q.1 (ε.1 * r)).1‖ =
      q.1 * Real.sqrt (1 + 2 * c * z + z ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hq.le (Real.sqrt_nonneg _))).1
    rw [qLaplaceContour_fst_norm_sq, habs]
    conv_rhs => rw [mul_pow, Real.sq_sqrt hpos.le]
    change q.1 ^ 2 + h ^ 2 + 2 * q.1 * h * c = _
    rw [← hqz]
    ring
  -- Return to h using z ≥ h, which follows from q ≤ 1.
  have hhz : h ≤ z := (le_div_iff₀ hq).2 (mul_le_of_le_one_right hh q.2.2.le)
  have hloss := mul_le_mul_of_nonneg_left (radial_fraction_le hh hhz) hk.le
  rw [hnorm, Real.log_mul hq.ne' (Real.sqrt_pos.2 hpos).ne', hlogq]
  calc
    -ε.1 + Real.log (Real.sqrt (1 + 2 * c * z + z ^ 2)) ≤
        -ε.1 + (c * z - k * (z ^ 2 / (1 + z))) :=
      add_le_add le_rfl (radial_log_sqrt_le hc hc₁ ha hz)
    _ ≤ -ε.1 + (c * z - k * (h ^ 2 / (1 + h))) :=
      add_le_add le_rfl (sub_le_sub_left hloss _)
    _ = -ε.1 + Real.cos (Real.pi / 8) * h / q.1 - k * h ^ 2 / (1 + h) := by
      dsimp only [z, c]
      ring

end

end KPZErgodicity.GridTail

end
