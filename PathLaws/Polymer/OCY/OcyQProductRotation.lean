module

public import PathLaws.Polymer.OCY.OcyQProductGeometry
public import PathLaws.Polymer.OCY.OcyQAngularSum
public import PathLaws.Macdonald.QPochhammer

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

private theorem norm_one_sub_sq (z : ℂ) :
    ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem rotated_norm_sq_le (z : ℂ) (θ : ℝ) (hz : 0 ≤ z.re) :
    ‖1 - z * Complex.exp (-(θ : ℝ) * Complex.I)‖ ^ 2 ≤
      ‖1 - z‖ ^ 2 + z.re * θ ^ 2 + 2 * |z.im| * |θ| := by
  -- The half-angle identity bounds the cosine increment by a quadratic.
  have hhalf := (sq_le_sq₀ (abs_nonneg (Real.sin (θ / 2))) (abs_nonneg (θ / 2))).2
    (Real.abs_sin_le_abs : |Real.sin (θ / 2)| ≤ |θ / 2|)
  simp only [sq_abs] at hhalf
  have hdouble := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hdouble
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    nlinarith only [hhalf, hdouble, Real.sin_sq_add_cos_sq (θ / 2)]
  -- Rotation preserves the modulus and gives the stated real-part expansion.
  have hnorm : ‖z * Complex.exp (-(θ : ℝ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp
  have hre :
      (z * Complex.exp (-(θ : ℝ) * Complex.I)).re =
        z.re * Real.cos θ + z.im * Real.sin θ := by
    simp [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  have hdiff :
      ‖1 - z * Complex.exp (-(θ : ℝ) * Complex.I)‖ ^ 2 - ‖1 - z‖ ^ 2 =
        2 * z.re * (1 - Real.cos θ) - 2 * z.im * Real.sin θ := by
    rw [norm_one_sub_sq, norm_one_sub_sq, hnorm, hre]
    ring
  have hquadratic : 2 * z.re * (1 - Real.cos θ) ≤ z.re * θ ^ 2 := by
    calc
      _ ≤ 2 * z.re * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = _ := by ring
  have hlinear : -(z.im * Real.sin θ) ≤ |z.im| * |θ| := by
    calc
      -(z.im * Real.sin θ) ≤ |z.im * Real.sin θ| := neg_le_abs _
      _ = |z.im| * |Real.sin θ| := abs_mul _ _
      _ ≤ |z.im| * |θ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  linarith only [hdiff, hquadratic, hlinear]

private theorem rotation_factor_le (q : QParameter) (x θ : ℝ) (k : ℕ) :
    let z := (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ k
    let s := Real.sin (Real.pi / 16)
    let B := 1 - q.1 ^ (k + 1) + |x| * q.1 ^ k
    let K := ((1 + |x|) * θ ^ 2 + |x| * |θ|) / s ^ 2
    ‖1 - z * Complex.exp (-(θ : ℝ) * Complex.I)‖ ≤
      ‖1 - z‖ * Real.exp (K * (q.1 ^ k / B ^ 2)) := by
  intro z s B K
  -- Bound the real and imaginary parts using the contour parametrization.
  have hp : 0 ≤ q.1 ^ k := pow_nonneg q.2.1.le _
  have hre : z.re = (q.1 + Real.cos (Real.pi / 8) * |x|) * q.1 ^ k := by
    simp [z, qLaplaceContour, ← Complex.ofReal_pow, Complex.mul_re, Complex.sub_re]
  have him : z.im = -(Real.sin (Real.pi / 8) * x) * q.1 ^ k := by
    simp [z, qLaplaceContour, ← Complex.ofReal_pow, Complex.mul_im, Complex.sub_im]
  have hcos : 0 ≤ Real.cos (Real.pi / 8) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre_nonneg : 0 ≤ z.re := by
    rw [hre]
    exact mul_nonneg (add_nonneg q.2.1.le (mul_nonneg hcos (abs_nonneg x))) hp
  have hre_le : z.re ≤ (1 + |x|) * q.1 ^ k := by
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (add_le_add q.2.2.le (mul_le_of_le_one_left (abs_nonneg x) (Real.cos_le_one _))) hp
  have him_le : |z.im| ≤ |x| * q.1 ^ k := by
    rw [him, abs_mul, abs_neg, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg x) (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)) hp
  -- Square the separation bound (4) to normalize the angular increment.
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])
  have hB : 0 < B := add_pos_of_pos_of_nonneg
    (sub_pos.mpr (pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero k)))
    (mul_nonneg (abs_nonneg _) hp)
  have hsep : s ^ 2 * B ^ 2 ≤ ‖1 - z‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hs.le hB.le) (norm_nonneg _)).2
      (bcf_q_factor_separation q x k)
  let a := K * (q.1 ^ k / B ^ 2)
  have ha : 0 ≤ a := by dsimp [a, K]; positivity
  have hinc :
      z.re * θ ^ 2 + 2 * |z.im| * |θ| ≤ s ^ 2 * B ^ 2 * (2 * a) := by
    have hreal := mul_le_mul_of_nonneg_right hre_le (sq_nonneg θ)
    have himag := mul_le_mul_of_nonneg_right him_le (by positivity : 0 ≤ 2 * |θ|)
    have hquad : 0 ≤ (1 + |x|) * q.1 ^ k * θ ^ 2 := by positivity
    have hcancel : s ^ 2 * B ^ 2 * (2 * a) =
        2 * (((1 + |x|) * θ ^ 2 + |x| * |θ|) * q.1 ^ k) := by
      dsimp [a, K]
      field_simp [hs.ne', hB.ne']
    rw [hcancel]
    linarith only [hreal, himag, hquad]
  -- Apply 1 + 2a ≤ exp(2a) and take square roots.
  have hexp : 1 + 2 * a ≤ (Real.exp a) ^ 2 := by
    rw [← Real.exp_nat_mul]
    simpa [add_comm] using Real.add_one_le_exp (2 * a)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).1
  calc
    _ ≤ ‖1 - z‖ ^ 2 + (z.re * θ ^ 2 + 2 * |z.im| * |θ|) := by
      simpa only [add_assoc] using rotated_norm_sq_le z θ hre_nonneg
    _ ≤ ‖1 - z‖ ^ 2 + ‖1 - z‖ ^ 2 * (2 * a) :=
      add_le_add (le_refl _) (hinc.trans (mul_le_mul_of_nonneg_right hsep (by positivity)))
    _ = ‖1 - z‖ ^ 2 * (1 + 2 * a) := by ring
    _ ≤ ‖1 - z‖ ^ 2 * (Real.exp a) ^ 2 := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

private theorem epsilon_le_two_sub_q (ε : PositiveTime) (hε : ε.1 ≤ Real.log 2) :
    ε.1 ≤ 2 * (1 - (qWhittakerQ ε).1) := by
  change ε.1 ≤ 2 * (1 - Real.exp (-ε.1))
  -- Multiply the exponential tangent inequality by q and use q ≥ 1/2.
  have hhalf : 1 / 2 ≤ Real.exp (-ε.1) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hε)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [one_div] using h
  have hprod := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε.1) (Real.exp_pos (-ε.1)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
  have hmul := mul_le_mul_of_nonneg_left hhalf ε.2.le
  linarith only [hprod, hmul]

private theorem angular_coefficient_le (t d h y : ℝ)
    (ht : 0 ≤ t) (hd : 0 < d) (hd_one : d ≤ 1) (hh : 0 ≤ h) (htd : t ≤ 2 * d) :
    (1 + h) * (t * y) ^ 2 + h * |t * y| ≤ 4 * (d * (d + h)) * (|y| + y ^ 2) := by
  -- The quadratic term uses one factor of d for each power of t.
  have htsq : t ^ 2 ≤ (2 * d) ^ 2 := (sq_le_sq₀ ht (by positivity)).2 htd
  have hweight : (1 + h) * d ^ 2 ≤ d * (d + h) := by
    have hdh := mul_le_of_le_one_left hh hd_one
    calc
      (1 + h) * d ^ 2 = d * (d + d * h) := by ring
      _ ≤ d * (d + h) := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hdh) hd.le
  have hquadratic : (1 + h) * (t * y) ^ 2 ≤ 4 * (d * (d + h)) * y ^ 2 := by
    calc
      (1 + h) * (t * y) ^ 2 = ((1 + h) * y ^ 2) * t ^ 2 := by ring
      _ ≤ ((1 + h) * y ^ 2) * (2 * d) ^ 2 := mul_le_mul_of_nonneg_left htsq (by positivity)
      _ = (4 * y ^ 2) * ((1 + h) * d ^ 2) := by ring
      _ ≤ (4 * y ^ 2) * (d * (d + h)) := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  -- The linear term uses h ≤ d + h to absorb the contour parameter.
  have hlinear : h * |t * y| ≤ 4 * (d * (d + h)) * |y| := by
    calc
      h * |t * y| = (h * |y|) * t := by rw [abs_mul, abs_of_nonneg ht]; ring
      _ ≤ (h * |y|) * (2 * d) := mul_le_mul_of_nonneg_left htd (by positivity)
      _ = (2 * d * |y|) * h := by ring
      _ ≤ (2 * d * |y|) * (d + h) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (by positivity : 0 ≤ d * (d + h)) (abs_nonneg y)]
  linarith only [hquadratic, hlinear]

section

/-- Astra §2B, (5), replacing the product estimate in BCF `compactifyprop`.
Rotation changes the modulus of every tail product by at most the stated factor. -/
theorem bcf_q_product_rotation :
    ∃ C > (0 : ℝ), ∀ (ε : PositiveTime), ε.1 ≤ Real.log 2 →
      ∀ (r y : ℝ) (m : ℕ),
        let q := qWhittakerQ ε
        let w := (qLaplaceContour q.1 (ε.1 * r)).1 * (q.1 : ℂ) ^ m
        ‖qPochhammerInf q (w * Complex.exp (-(ε.1 * y : ℝ) * Complex.I))‖ ≤
          ‖qPochhammerInf q w‖ * Real.exp (C * (|y| + y ^ 2)) := by
  let s := Real.sin (Real.pi / 16)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨8 / s ^ 2, by positivity, ?_⟩
  intro ε hε r y m q w
  let x := ε.1 * r
  let θ := ε.1 * y
  let e := Complex.exp (-(θ : ℝ) * Complex.I)
  let d := 1 - q.1
  let B (k : ℕ) := 1 - q.1 ^ (k + 1) + |x| * q.1 ^ k
  let a (k : ℕ) := q.1 ^ k / (B k) ^ 2
  let K := ((1 + |x|) * θ ^ 2 + |x| * |θ|) / s ^ 2
  have ha (k : ℕ) : 0 ≤ a k := div_nonneg (pow_nonneg q.2.1.le k) (sq_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  -- The finite sum of nonnegative angular corrections in any tail is bounded by (QSUM).
  have htail (n : ℕ) : (∑ j ∈ Finset.range n, a (m + j)) ≤ 2 / (d * (d + |x|)) := by
    obtain ⟨hsum, hbound⟩ := bcf_q_angular_sum q |x| (abs_nonneg _)
    change Summable a at hsum
    change (∑' k, a k) ≤ 2 / (d * (d + |x|)) at hbound
    have hle := hsum.sum_le_tsum ((Finset.range n).map ⟨(m + ·), fun _ _ h => Nat.add_left_cancel h⟩)
      (fun k _ => ha k)
    rw [Finset.sum_map] at hle
    exact hle.trans hbound
  -- Convert the telescoping bound into a uniform exponent using ε ≤ 2(1 - q).
  have hd : 0 < d := sub_pos.mpr q.2.2
  have hden : 0 < d * (d + |x|) := by positivity
  have hcoefficient := angular_coefficient_le ε.1 d |x| y ε.2.le hd
    (sub_le_self _ q.2.1.le) (abs_nonneg _) (epsilon_le_two_sub_q ε hε)
  have huniform : K * (2 / (d * (d + |x|))) ≤ (8 / s ^ 2) * (|y| + y ^ 2) := by
    have hdivide :
        ((1 + |x|) * θ ^ 2 + |x| * |θ|) / (d * (d + |x|)) ≤ 4 * (|y| + y ^ 2) := by
      apply (div_le_iff₀ hden).2
      convert hcoefficient using 1
      ring
    calc
      K * (2 / (d * (d + |x|))) =
          (2 / s ^ 2) * (((1 + |x|) * θ ^ 2 + |x| * |θ|) / (d * (d + |x|))) := by
        dsimp [K]
        ring
      _ ≤ (2 / s ^ 2) * (4 * (|y| + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hdivide (by positivity)
      _ = _ := by ring
  -- The j-th factor of the tail has the original contour index m + j.
  have hfactor (j : ℕ) :
      ‖1 - (w * e) * (q.1 : ℂ) ^ j‖ ≤
        ‖1 - w * (q.1 : ℂ) ^ j‖ * Real.exp (K * a (m + j)) := by
    have hw : w * (q.1 : ℂ) ^ j =
        (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ (m + j) := by
      simp only [w, x, pow_add, mul_assoc]
    rw [show w * e * (q.1 : ℂ) ^ j = (w * (q.1 : ℂ) ^ j) * e by ac_rfl, hw]
    exact rotation_factor_le q x θ (m + j)
  -- Multiply the factor inequalities and combine the exponentials.
  have hfinite (n : ℕ) :
      ‖qPochhammer q (w * e) n‖ ≤ ‖qPochhammer q w n‖ * Real.exp ((8 / s ^ 2) * (|y| + y ^ 2)) := by
    simp only [qPochhammer, norm_prod]
    calc
      _ ≤ ∏ j ∈ Finset.range n, (‖1 - w * (q.1 : ℂ) ^ j‖ * Real.exp (K * a (m + j))) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hfactor j)
      _ = (∏ j ∈ Finset.range n, ‖1 - w * (q.1 : ℂ) ^ j‖) *
          Real.exp (K * ∑ j ∈ Finset.range n, a (m + j)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (htail n) hK).trans huniform))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  -- Use the accepted natural-order convergence for both partial products.
  exact le_of_tendsto_of_tendsto
    (PathLaws.Macdonald.tendsto_qPochhammer q (w * e)).norm
    ((PathLaws.Macdonald.tendsto_qPochhammer q w).norm.mul_const _)
    (Eventually.of_forall hfinite)

end

end
end KPZErgodicity.GridTail
