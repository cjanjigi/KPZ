module

public import PathLaws.Polymer.OCY.OcyLaplaceTransform
public import PathLaws.Macdonald.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! The Euler sine-product estimate for the normalized Pochhammer quotient at radius q². -/

open Filter
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_q_rotated_factor_norm_sq (t θ : ℝ) (ht : 0 ≤ t) :
    ‖1 - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - t) ^ 2 + t * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 := by
  -- Expand the squared norm using that the rotation has modulus one.
  let u := Complex.exp (Complex.I * (θ : ℂ))
  have hn : ‖u‖ = 1 := by
    simpa only [u, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I θ
  have hn₁ : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hn, one_pow]
  have hn₂ : Complex.normSq ((t : ℂ) * u) = t ^ 2 := by
    rw [← Complex.sq_norm, norm_mul, hn, mul_one, Complex.norm_of_nonneg ht]
  change ‖1 - (t : ℂ) * u‖ ^ 2 = (1 - t) ^ 2 + t * ‖u - 1‖ ^ 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub, hn₁, hn₂]
  simp only [map_mul, map_one, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero,
    one_mul, mul_one]
  ring

private theorem bcf_q_rotated_factor_bound (ε : PositiveTime) (y : ℝ) (n : ℕ) :
    let q := qWhittakerQ ε
    let t := q.1 ^ (n + 2)
    ‖1 - (t : ℂ) * Complex.exp (Complex.I * ((ε.1 * y : ℝ) : ℂ))‖ ^ 2 /
      (1 - t) ^ 2 ≤ 1 + (y / ((n : ℝ) + 1)) ^ 2 := by
  intro q t
  let x := ε.1 * ((n : ℝ) + 2)
  let b := Real.exp (-(x / 2))
  have hx : 0 < x := mul_pos ε.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num))
  have hb : 0 < b := Real.exp_pos _
  have ht : t = Real.exp (-x) := by
    change Real.exp (-ε.1) ^ (n + 2) = Real.exp (-x)
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    dsimp only [x]
    ring
  have hb₂ : b ^ 2 = t := by
    rw [ht]
    dsimp only [b]
    rw [pow_two, ← Real.exp_add, show -(x / 2) + -(x / 2) = -x by ring]
  have ht0 : 0 < t := ht ▸ Real.exp_pos _
  have ht1 : t < 1 := ht.symm ▸ Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  -- The radial gap is twice the square root of the radius times sinh(x/2).
  have hgap : b * x ≤ 1 - t := by
    have hs := Real.self_le_sinh_iff.mpr (half_pos hx).le
    rw [Real.sinh_eq] at hs
    have hh := mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hs) hb.le
    dsimp only [b] at hh
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -(x / 2) + -(x / 2) = -x by ring, ← ht] at hh
    simpa only [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  -- The unit-circle chord is at most the magnitude of the rotation angle.
  have hdiff : ‖Complex.exp (Complex.I * ((ε.1 * y : ℝ) : ℂ)) - 1‖ ≤ ε.1 * |y| := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos ε.2] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := ε.1 * y)
  -- Combine the gap and chord estimates before squaring.
  have hscaled : b * ε.1 ≤ (1 - t) / ((n : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ hgap
    dsimp only [x]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ε.2.le) hb.le
  have hmain : b * ‖Complex.exp (Complex.I * ((ε.1 * y : ℝ) : ℂ)) - 1‖ ≤
      (1 - t) * |y / ((n : ℝ) + 1)| := by
    have h₁ := (mul_le_mul_of_nonneg_left hdiff hb.le).trans_eq
      (mul_assoc b ε.1 |y|).symm
    have h₂ := mul_le_mul_of_nonneg_right hscaled (abs_nonneg y)
    have he : (1 - t) / ((n : ℝ) + 1) * |y| = (1 - t) * |y / ((n : ℝ) + 1)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_mul_eq_mul_div,
        mul_div_assoc]
    exact h₁.trans (h₂.trans_eq he)
  have hsq := pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg _)) hmain 2
  rw [mul_pow, mul_pow, hb₂, sq_abs] at hsq
  rw [bcf_q_rotated_factor_norm_sq t _ ht0.le]
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr ht1))).mpr
  nlinarith only [hsq]

private theorem bcf_abs_sinh_le (y : ℝ) : |Real.sinh y| ≤ |y| * Real.exp |y| := by
  have h : |Real.sinh y| = Real.sinh |y| := Real.abs_sinh y
  rw [h, Real.sinh_eq]
  have hh := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (2 * |y|)) (Real.exp_pos |y|).le
  rw [sub_mul, one_mul, ← Real.exp_add, show - (2 * |y|) + |y| = -|y| by ring] at hh
  linarith only [hh]

/-- The Euler sine-product estimate at radius q² used in Astra §2B to derive (6)
in the replacement argument for the periodic bound in BCF `festatement`. -/
theorem bcf_q_reciprocal_gamma_two_bound (ε : PositiveTime) (y : ℝ) :
    let q := qWhittakerQ ε
    let z := (q.1 : ℂ) ^ 2 * Complex.exp (Complex.I * ((ε.1 * y : ℝ) : ℂ))
    ‖qPochhammerInf q z / qPochhammerInf q ((q.1 : ℂ) ^ 2)‖ ≤ Real.exp (Real.pi * |y| / 2) := by
  intro q z
  let w := (q.1 : ℂ) ^ 2
  let f := fun (p : ℂ) (n : ℕ) => 1 - p * (q.1 : ℂ) ^ n
  -- Radial separation gives nonvanishing of the denominator.
  have hw : (∏' n, f w n) ≠ 0 := by
    have hlt : ‖w‖ < 1 := by
      dsimp only [w]
      rw [norm_pow, Complex.norm_of_nonneg q.2.1.le]
      exact pow_lt_one₀ q.2.1.le q.2.2 (by norm_num)
    exact PathLaws.Macdonald.qPochhammerInf_ne_zero q hlt
  -- At zero rotation the quotient is one.
  by_cases hy : y = 0
  · have hz : z = w := by simp [z, w, hy]
    rw [hz]
    have hw' : qPochhammerInf q w ≠ 0 := hw
    rw [div_self hw', norm_one, hy, abs_zero, mul_zero, zero_div, Real.exp_zero]
  · let A := ‖qPochhammerInf q z / qPochhammerInf q w‖
    let u := fun n : ℕ => ‖f z n / f w n‖ ^ 2
    let g := fun n : ℕ => 1 + (y / ((n : ℝ) + 1)) ^ 2
    -- Compare each squared quotient with the corresponding Euler product factor.
    have hu : ∀ n, u n ≤ g n := by
      intro n
      let t := q.1 ^ (n + 2)
      have hn : (q.1 : ℂ) ^ n * w = (t : ℂ) := by
        dsimp only [w, t]
        rw [Complex.ofReal_pow, pow_add]
      have hfz : f z n = 1 - (t : ℂ) * Complex.exp (Complex.I * ((ε.1 * y : ℝ) : ℂ)) := by
        simp only [f, z]
        rw [mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, mul_comm ((q.1 : ℂ) ^ 2) _, hn]
      have hfw : f w n = (1 - t : ℝ) := by
        dsimp only [f]
        rw [mul_comm, hn, Complex.ofReal_sub, Complex.ofReal_one]
      have ht : 0 ≤ 1 - t := sub_nonneg.mpr (pow_le_one₀ q.2.1.le q.2.2.le)
      dsimp only [u, g]
      rw [hfz, hfw, norm_div, Complex.norm_of_nonneg ht, div_pow]
      exact bcf_q_rotated_factor_bound ε y n
    -- The finite squared quotients converge to the squared norm of the infinite quotient.
    have hprod : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, u j) atTop (𝓝 (A ^ 2)) := by
      have hnat := (PathLaws.Macdonald.tendsto_qPochhammer q z).div
        (PathLaws.Macdonald.tendsto_qPochhammer q w) hw
      have hn' := ((continuous_norm.tendsto _).comp hnat).pow 2
      convert hn' using 1
      · funext n
        simp only [Function.comp_apply, Pi.div_apply, qPochhammer, ← Finset.prod_div_distrib,
          norm_prod, Finset.prod_pow, u, f]
    let Y := (y : ℂ) * Complex.I
    let a := Real.pi * |y|
    have ha : 0 < a := mul_pos Real.pi_pos (abs_pos.2 hy)
    -- Evaluate the comparison product by Euler’s sine formula on the imaginary axis.
    have hEuler : Tendsto (fun n : ℕ => a * ∏ j ∈ Finset.range n, g j) atTop
        (𝓝 ‖Complex.sin ((Real.pi : ℂ) * Y)‖) := by
      have h := (continuous_norm.tendsto _).comp (Complex.tendsto_euler_sin_prod Y)
      convert h using 1
      funext n
      simp only [Function.comp_apply, norm_mul, norm_prod, Y, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, a]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hj : ((1 : ℂ) - ((y : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) = (g j : ℂ) := by
        dsimp only [g]
        rw [mul_pow, Complex.I_sq, mul_neg_one, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one, div_pow, neg_div, sub_neg_eq_add]
      rw [hj, Complex.norm_of_nonneg (show 0 ≤ g j by dsimp only [g]; positivity)]
    have hle : a * A ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * Y)‖ :=
      le_of_tendsto_of_tendsto' (hprod.const_mul a) hEuler fun n =>
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => hu i)) ha.le
    -- Bound the resulting sinh and take square roots.
    have hsin : ‖Complex.sin ((Real.pi : ℂ) * Y)‖ ≤ a * Real.exp a := by
      rw [show (Real.pi : ℂ) * Y = ((Real.pi * y : ℝ) : ℂ) * Complex.I by simp only
        [Y, Complex.ofReal_mul, mul_assoc], Complex.sin_mul_I, ← Complex.ofReal_sinh,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simpa only [a, abs_mul, abs_of_pos Real.pi_pos] using bcf_abs_sinh_le (Real.pi * y)
    have hA := (mul_le_mul_iff_of_pos_left ha).mp (hle.trans hsin)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    have he : Real.exp (Real.pi * |y| / 2) ^ 2 = Real.exp a := by
      rw [← Real.exp_nat_mul]
      congr 1
      change (2 : ℝ) * (Real.pi * |y| / 2) = Real.pi * |y|
      ring
    rw [he]
    exact hA

end KPZErgodicity.GridTail
