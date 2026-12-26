module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceDefs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
noncomputable section

namespace OpenMathHelpers

lemma radial_separation (a b c d s k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hcd : c ^ 2 + d ^ 2 = 1)
    (hc : c = 1 - 2 * s ^ 2)
    (hsk : s ^ 2 + k ^ 2 = 1) :
    s * (a + b) ≤ Real.sqrt ((a - b * c) ^ 2 + (b * d) ^ 2) := by
  have hnorm : (a - b * c) ^ 2 + (b * d) ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * c := by
    calc
      (a - b * c) ^ 2 + (b * d) ^ 2 =
          a ^ 2 + b ^ 2 * (c ^ 2 + d ^ 2) - 2 * a * b * c := by ring
      _ = a ^ 2 + b ^ 2 - 2 * a * b * c := by rw [hcd]; ring
  have hk : k ^ 2 = 1 - s ^ 2 := by linarith
  have hmain : a ^ 2 + b ^ 2 - 2 * a * b * c =
      (s * (a + b)) ^ 2 + k ^ 2 * (a - b) ^ 2 := by
    rw [hc, hk]
    ring
  have hT : 0 ≤ s * (a + b) := mul_nonneg hs (add_nonneg ha hb)
  have hsquare : (s * (a + b)) ^ 2 ≤ (a - b * c) ^ 2 + (b * d) ^ 2 := by
    rw [hnorm, hmain]
    nlinarith [sq_nonneg (k * (a - b))]
  calc
    s * (a + b) = Real.sqrt ((s * (a + b)) ^ 2) := (Real.sqrt_sq hT).symm
    _ ≤ Real.sqrt ((a - b * c) ^ 2 + (b * d) ^ 2) :=
      Real.sqrt_le_sqrt hsquare

end OpenMathHelpers

/-- In the zero-drift specialization of BCF `gwwprimeeqn`, `1 - w*q^j` is a q-Pochhammer denominator factor. Astra §2B, equation (4), bounds it; the proof expands the norm and completes the half-angle square. -/
theorem bcf_q_factor_separation (q : QParameter) (x : ℝ) (j : ℕ) :
    Real.sin (Real.pi / 16) * (1 - q.1 ^ (j + 1) + |x| * q.1 ^ j) ≤
      ‖1 - (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j‖ := by
  set a : ℝ := 1 - q.1 ^ (j + 1) with ha_def
  set b : ℝ := |x| * q.1 ^ j with hb_def
  have ha : 0 ≤ a := by
    rw [ha_def]
    have hpow : q.1 ^ (j + 1) ≤ (1 : ℝ) :=
      pow_le_one₀ q.2.1.le q.2.2.le
    linarith
  have hb : 0 ≤ b := by
    rw [hb_def]
    exact mul_nonneg (abs_nonneg x) (pow_nonneg q.2.1.le j)
  have hs : 0 ≤ Real.sin (Real.pi / 16) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
  have hhalf : Real.cos (Real.pi / 8) =
      1 - 2 * Real.sin (Real.pi / 16) ^ 2 := by
    have htwo := Real.cos_two_mul (Real.pi / 16)
    have hang : 2 * (Real.pi / 16) = Real.pi / 8 := by ring
    rw [hang] at htwo
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 16)]
  have hcd : Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  -- Expand the norm into its real and imaginary parts, as in Astra's squared-norm step.
  have hnorm :
      ‖1 - (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j‖ =
        Real.sqrt ((a - b * Real.cos (Real.pi / 8)) ^ 2 +
          (b * Real.sin (Real.pi / 8)) ^ 2) := by
    have hpow : (q.1 : ℂ) ^ j = ((q.1 ^ j : ℝ) : ℂ) :=
      (Complex.ofReal_pow q.1 j).symm
    have hre : ((q.1 : ℂ) ^ j).re = q.1 ^ j := by
      simp only [hpow, Complex.ofReal_re]
    have him : ((q.1 : ℂ) ^ j).im = 0 := by
      simp only [hpow, Complex.ofReal_im]
    have hprod_re :
        ((qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j).re =
          (q.1 + |x| * Real.cos (Real.pi / 8)) * q.1 ^ j := by
      rw [Complex.mul_re, hre]
      simp [qLaplaceContour]
      rw [him]
      ring
    have hprod_im :
        ((qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j).im *
            ((qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j).im =
          (x * Real.sin (Real.pi / 8) * q.1 ^ j) *
            (x * Real.sin (Real.pi / 8) * q.1 ^ j) := by
      simp [qLaplaceContour, hre, him]; ring
    have hq : q.1 ^ (j + 1) = q.1 * q.1 ^ j := by
      rw [pow_succ]
      ring
    have hx :
        (x * Real.sin (Real.pi / 8) * q.1 ^ j) *
            (x * Real.sin (Real.pi / 8) * q.1 ^ j) =
          (|x| * Real.sin (Real.pi / 8) * q.1 ^ j) *
            (|x| * Real.sin (Real.pi / 8) * q.1 ^ j) := by
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      calc
        (x * Real.sin (Real.pi / 8) * q.1 ^ j) *
            (x * Real.sin (Real.pi / 8) * q.1 ^ j) =
            x ^ 2 * Real.sin (Real.pi / 8) ^ 2 * (q.1 ^ j) ^ 2 := by ring
        _ = |x| ^ 2 * Real.sin (Real.pi / 8) ^ 2 * (q.1 ^ j) ^ 2 := by
          rw [hx2]
        _ = (|x| * Real.sin (Real.pi / 8) * q.1 ^ j) *
            (|x| * Real.sin (Real.pi / 8) * q.1 ^ j) := by ring
    rw [Complex.norm_def]
    congr 1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub, neg_mul_neg]
    rw [hprod_re, hprod_im, ha_def, hb_def, hq, hx]
    simp only [pow_two]
    ring
  rw [hnorm]
  -- Complete the half-angle square and take square roots, yielding Astra's bound (4).
  exact OpenMathHelpers.radial_separation a b
    (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8))
    (Real.sin (Real.pi / 16)) (Real.cos (Real.pi / 16))
    ha hb hs hcd hhalf (Real.sin_sq_add_cos_sq (Real.pi / 16))

end
end KPZErgodicity.GridTail
