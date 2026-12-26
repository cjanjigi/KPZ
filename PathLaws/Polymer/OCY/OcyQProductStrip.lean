module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import PathLaws.Polymer.OCY.OcyQProductRotation
public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

private theorem row_factor_lower (q : QParameter) (x : ℝ) (j : ℕ) :
    Real.sin (Real.pi / 16) * (1 - q.1) ≤
      ‖1 - (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j‖ := by
  have hq : q.1 ^ (j + 1) ≤ q.1 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left q.2.1.le (pow_le_one₀ q.2.1.le q.2.2.le)
  have hx : 0 ≤ |x| * q.1 ^ j := mul_nonneg (abs_nonneg _) (pow_nonneg q.2.1.le _)
  have hsin : 0 ≤ Real.sin (Real.pi / 16) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  exact (mul_le_mul_of_nonneg_left (by linarith only [hq, hx]) hsin).trans
    (bcf_q_factor_separation q x j)

private theorem row_product_ne_zero (q : QParameter) (x : ℝ)
    (hsin : 0 < Real.sin (Real.pi / 16)) :
    qPochhammerInf q (qLaplaceContour q.1 x).1 ≠ 0 := by
  apply qPochhammerInf_ne_zero
  intro j hj
  have hpos := (mul_pos hsin (sub_pos.mpr q.2.2)).trans_le (row_factor_lower q x j)
  rw [hj, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr q.2.1.ne')),
    sub_self, norm_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem row_prefix_bound (q : QParameter) (x L : ℝ) (m : ℕ)
    (hsin : 0 < Real.sin (Real.pi / 16))
    (hL : (Real.sin (Real.pi / 16))⁻¹ ≤ L) :
    (1 - q.1) ^ m ≤ L ^ m * ‖qPochhammer q (qLaplaceContour q.1 x).1 m‖ := by
  -- Multiply the factor bounds (4) for the finite prefix.
  calc
    (1 - q.1) ^ m = ∏ _j ∈ Finset.range m, (1 - q.1) := by simp
    _ ≤ ∏ j ∈ Finset.range m, ((Real.sin (Real.pi / 16))⁻¹ *
        ‖1 - (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j‖) := by
      apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr q.2.2.le)
      intro j _
      rw [← div_eq_inv_mul, le_div_iff₀ hsin, mul_comm]
      exact row_factor_lower q x j
    _ ≤ ∏ j ∈ Finset.range m, (L * ‖1 - (qLaplaceContour q.1 x).1 * (q.1 : ℂ) ^ j‖) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun _ _ => mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    _ = _ := by rw [qPochhammer, norm_prod, Finset.prod_mul_distrib]; simp

private theorem norm_real_mul_exp (a : ℝ) (z : ℂ) :
    ‖Complex.exp ((a : ℂ) * z)‖ = Real.exp (a * z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

private theorem exp_at_integer_offset (ε : PositiveTime) (z : ℂ) (m : ℕ)
    (hm : z.re = m) :
    Complex.exp (-(ε.1 : ℂ) * z) =
      ((qWhittakerQ ε).1 : ℂ) ^ m * Complex.exp (-(ε.1 * z.im : ℝ) * Complex.I) := by
  have hz : z = (m : ℂ) + (z.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z, hm, Complex.ofReal_natCast]
  have hsplit : -(ε.1 : ℂ) * z =
      (m : ℂ) * -(ε.1 : ℂ) + -(ε.1 * z.im : ℝ) * Complex.I := by
    conv_lhs => rw [hz]
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rfl

private theorem normalized_product_boundary (ε : PositiveTime) (r K L : ℝ)
    (hsin : 0 < Real.sin (Real.pi / 16))
    (hL : (Real.sin (Real.pi / 16))⁻¹ ≤ L)
    (hrot : ∀ (y : ℝ) (m : ℕ),
      let q := qWhittakerQ ε
      let w := (qLaplaceContour q.1 (ε.1 * r)).1 * (q.1 : ℂ) ^ m
      ‖qPochhammerInf q (w * Complex.exp (-(ε.1 * y : ℝ) * Complex.I))‖ ≤
        ‖qPochhammerInf q w‖ * Real.exp (K * (|y| + y ^ 2)))
    (z : ℂ) (m : ℕ) (hm : z.re = m) :
    ‖bcfQNormalizedProduct ε r z‖ ≤ L ^ m * Real.exp (K * (|z.im| + z.im ^ 2)) := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  have hd : 0 < 1 - q.1 := sub_pos.mpr q.2.2
  have hden : 0 < ‖qPochhammerInf q w‖ :=
    norm_pos_iff.mpr (row_product_ne_zero q (ε.1 * r) hsin)
  have hprefactor : ‖Complex.exp ((Real.log (1 - q.1) : ℂ) * z)‖ = (1 - q.1) ^ m := by
    rw [norm_real_mul_exp, hm, mul_comm, Real.exp_nat_mul, Real.exp_log hd]
  -- At a boundary line the numerator is the integer tail with a pure rotation.
  have hangular :
      ‖qPochhammerInf q (w * Complex.exp (-(ε.1 : ℂ) * z))‖ ≤
        ‖qPochhammerInf q (w * (q.1 : ℂ) ^ m)‖ * Real.exp (K * (|z.im| + z.im ^ 2)) := by
    rw [exp_at_integer_offset ε z m hm, ← mul_assoc]
    exact hrot z.im m
  -- Separate the finite prefix from the original product and cancel the common denominator.
  have htail := congrArg norm (PathLaws.Macdonald.qPochhammer_mul_tail_arg q w m)
  rw [norm_mul] at htail
  unfold bcfQNormalizedProduct
  change ‖Complex.exp ((Real.log (1 - q.1) : ℂ) * z) *
      (qPochhammerInf q (w * Complex.exp (-(ε.1 : ℂ) * z)) / qPochhammerInf q w)‖ ≤ _
  rw [norm_mul, norm_div, hprefactor, ← mul_div_assoc, div_le_iff₀ hden]
  calc
    _ ≤ (1 - q.1) ^ m *
        (‖qPochhammerInf q (w * (q.1 : ℂ) ^ m)‖ * Real.exp (K * (|z.im| + z.im ^ 2))) :=
      mul_le_mul_of_nonneg_left hangular (pow_nonneg hd.le m)
    _ ≤ (L ^ m * ‖qPochhammer q w m‖) *
        (‖qPochhammerInf q (w * (q.1 : ℂ) ^ m)‖ * Real.exp (K * (|z.im| + z.im ^ 2))) :=
      mul_le_mul_of_nonneg_right (row_prefix_bound q (ε.1 * r) L m hsin hL) (by positivity)
    _ = _ := by rw [← htail]; ring

private theorem differentiable_normalized_product (ε : PositiveTime) (r : ℝ) :
    Differentiable ℂ (bcfQNormalizedProduct ε r) := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  exact ((differentiable_id.const_mul (Real.log (1 - q.1) : ℂ)).cexp).mul
    (((differentiable_qPochhammerInf q).comp
      ((differentiable_id.const_mul (-(ε.1 : ℂ))).cexp.const_mul w)).div_const _)

private theorem normalized_product_bounded (ε : PositiveTime) (r : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖bcfQNormalizedProduct ε r z‖ ≤ M := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  -- The product argument stays in the closed disk of radius |w|.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ‖w‖).exists_bound_of_continuousOn
    (continuous_qPochhammerInf q).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 (Metric.mem_closedBall_self (norm_nonneg w)))
  refine ⟨M / ‖qPochhammerInf q w‖, by positivity, ?_⟩
  intro z hz
  have harg : w * Complex.exp (-(ε.1 : ℂ) * z) ∈ Metric.closedBall 0 ‖w‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, ← Complex.ofReal_neg, norm_real_mul_exp]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ε.2.le) hz))
  have hprefactor : ‖Complex.exp ((Real.log (1 - q.1) : ℂ) * z)‖ ≤ 1 := by
    rw [norm_real_mul_exp]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (sub_nonneg.mpr q.2.2.le) (sub_le_self _ q.2.1.le)) hz)
  change ‖Complex.exp ((Real.log (1 - q.1) : ℂ) * z) *
      (qPochhammerInf q (w * Complex.exp (-(ε.1 : ℂ) * z)) / qPochhammerInf q w)‖ ≤ _
  rw [norm_mul, norm_div]
  exact (mul_le_of_le_one_left (by positivity) hprefactor).trans
    (div_le_div_of_nonneg_right (hM _ harg) (norm_nonneg _))

private theorem norm_gaussian (D : ℝ) (m : ℕ) (z : ℂ) :
    ‖Complex.exp ((D : ℂ) * (z - (m : ℂ)) ^ 2)‖ =
      Real.exp (D * ((z.re - m) ^ 2 - z.im ^ 2)) := by
  rw [norm_real_mul_exp, pow_two, Complex.mul_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
  ring_nf

private theorem normalized_product_interpolate (A : ℂ → ℂ) (K L : ℝ) (m : ℕ) (s : ℂ)
    (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hA : Differentiable ℂ A)
    (hbound : ∃ M ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖A z‖ ≤ M)
    (hline : ∀ (z : ℂ) (n : ℕ), z.re = n →
      ‖A z‖ ≤ L ^ n * Real.exp (K * (|z.im| + z.im ^ 2)))
    (hms : (m : ℝ) ≤ s.re) (hsm : s.re ≤ (m : ℝ) + 1) :
    ‖A s‖ ≤ L ^ (m + 1) * Real.exp (3 * K + 2 * K * s.im ^ 2) := by
  let F (z : ℂ) := A z * Complex.exp (((2 * K : ℝ) : ℂ) * (z - (m : ℂ)) ^ 2)
  have hnorm (z : ℂ) : ‖F z‖ =
      ‖A z‖ * Real.exp (2 * K * ((z.re - m) ^ 2 - z.im ^ 2)) := by
    change ‖A z * Complex.exp (((2 * K : ℝ) : ℂ) * (z - (m : ℂ)) ^ 2)‖ = _
    rw [norm_mul, norm_gaussian]
  have hdF : Differentiable ℂ F :=
    hA.mul ((((differentiable_id.sub_const (m : ℂ)).pow 2).const_mul _).cexp)
  -- The Gaussian is bounded on the vertical strip. Combine this with the disk bound.
  have hgrowth : Asymptotics.IsBigO
      (comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (m : ℝ) ((m : ℝ) + 1)))
      F (fun _ => (1 : ℝ)) := by
    obtain ⟨M, hM, hAM⟩ := hbound
    refine Asymptotics.isBigO_iff.mpr ⟨M * Real.exp (2 * K), ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall ?_)
    intro z hz
    change (m : ℝ) < z.re ∧ z.re < (m : ℝ) + 1 at hz
    have hx : 0 ≤ z.re - m := by linarith only [hz.1]
    have hx' : z.re - m ≤ 1 := by linarith only [hz.2]
    have hsq : (z.re - m) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hx hx' 2
    rw [hnorm, norm_one, mul_one]
    exact mul_le_mul (hAM z ((Nat.cast_nonneg m).trans hz.1.le))
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
        (by linarith only [hsq, sq_nonneg z.im]))) (by positivity) hM
  -- On each boundary the angular exponent is absorbed by the Gaussian.
  have hboundary (z : ℂ) (n : ℕ) (hn : n = m ∨ n = m + 1) (hz : z.re = n) :
      ‖F z‖ ≤ L ^ (m + 1) * Real.exp (3 * K) := by
    have hsq : (z.re - m) ^ 2 ≤ 1 := by
      rcases hn with rfl | rfl
      · rw [hz, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact zero_le_one
      · simp [hz]
    have habs : |z.im| ≤ 1 + z.im ^ 2 := by
      nlinarith only [sq_nonneg (|z.im| - 1), sq_abs z.im]
    have he :
        K * (|z.im| + z.im ^ 2) + 2 * K * ((z.re - m) ^ 2 - z.im ^ 2) ≤ 3 * K := by
      have h := mul_le_mul_of_nonneg_left (by linarith only [habs, hsq] :
        |z.im| - z.im ^ 2 + 2 * (z.re - m) ^ 2 ≤ 3) hK
      convert h using 1 <;> ring
    have hnle : n ≤ m + 1 := by rcases hn with rfl | rfl <;> omega
    rw [hnorm]
    calc
      _ ≤ (L ^ n * Real.exp (K * (|z.im| + z.im ^ 2))) *
          Real.exp (2 * K * ((z.re - m) ^ 2 - z.im ^ 2)) :=
        mul_le_mul_of_nonneg_right (hline z n hz) (by positivity)
      _ = L ^ n * Real.exp (K * (|z.im| + z.im ^ 2) +
          2 * K * ((z.re - m) ^ 2 - z.im ^ 2)) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hL hnle) (Real.exp_le_exp.mpr he)
        (by positivity) (pow_nonneg (zero_le_one.trans hL) _)
  -- Interpolate the damped function with growth parameters c = B = 0.
  have hF : ‖F s‖ ≤ L ^ (m + 1) * Real.exp (3 * K) := by
    apply PhragmenLindelof.vertical_strip hdF.diffContOnCl ?_ ?_ ?_ hms hsm
    · refine ⟨0, ?_, 0, ?_⟩
      · rw [add_sub_cancel_left, div_one]
        exact Real.pi_pos
      · simpa only [zero_mul, Real.exp_zero] using hgrowth
    · exact fun z hz => hboundary z m (Or.inl rfl) hz
    · exact fun z hz => hboundary z (m + 1) (Or.inr rfl) (by simpa only [Nat.cast_add, Nat.cast_one])
  -- Undo the damping. The real displacement contributes a nonnegative square.
  have hundamp : Real.exp (-(2 * K * s.im ^ 2)) ≤
      Real.exp (2 * K * ((s.re - m) ^ 2 - s.im ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hK (sq_nonneg (s.re - m))
    linarith only [h]
  have h := (mul_le_mul_of_nonneg_left hundamp (norm_nonneg (A s))).trans ((hnorm s) ▸ hF)
  rw [← le_div_iff₀ (Real.exp_pos _), Real.exp_neg, div_inv_eq_mul, mul_assoc,
    ← Real.exp_add] at h
  exact h

/-- Astra §2B, (3), replacing the horizontal product bound in BCF `compactifyprop`.
The strip estimate is uniform in the row, the real offset and small ε. -/
theorem bcf_q_normalized_product_strip :
    ∃ C > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (ε : PositiveTime), ε.1 ≤ Real.log 2 →
      ∀ (r : ℝ) (s : ℂ), 0 ≤ s.re → |s.im| ≤ Real.tan (Real.pi / 8) / 4 →
        ‖bcfQNormalizedProduct ε r s‖ ≤ C * Real.exp (B * s.re) := by
  obtain ⟨K, hK, hrot⟩ := bcf_q_product_rotation
  have hsin : 0 < Real.sin (Real.pi / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let L := 1 + (Real.sin (Real.pi / 16))⁻¹
  have hL : 1 < L := lt_add_of_pos_right _ (inv_pos.mpr hsin)
  let B := Real.log L
  have hB : 0 < B := Real.log_pos hL
  let d := Real.tan (Real.pi / 8) / 4
  refine ⟨Real.exp (3 * K + 2 * K * d ^ 2 + B), Real.exp_pos _, B, hB, ?_⟩
  intro ε hε r s hs hy
  -- Use the strip between the floor of Re s and its successor.
  let m := ⌊s.re⌋₊
  have hms : (m : ℝ) ≤ s.re := Nat.floor_le hs
  have hsm : s.re ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one s.re).le
  have hline := normalized_product_boundary ε r K L hsin
    (le_add_of_nonneg_left zero_le_one) (hrot ε hε r)
  have hinterp := normalized_product_interpolate (bcfQNormalizedProduct ε r) K L m s
    hK.le hL.le (differentiable_normalized_product ε r) (normalized_product_bounded ε r)
    hline hms hsm
  have hy2 : s.im ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs s.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hpow : L ^ (m + 1) = Real.exp (B * ((m : ℝ) + 1)) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, mul_comm, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hL)]
  calc
    _ ≤ L ^ (m + 1) * Real.exp (3 * K + 2 * K * s.im ^ 2) := hinterp
    _ = Real.exp (B * ((m : ℝ) + 1) + (3 * K + 2 * K * s.im ^ 2)) := by
      rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (3 * K + 2 * K * d ^ 2 + B) * Real.exp (B * s.re) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hx := mul_le_mul_of_nonneg_left hms hB.le
      have hy' := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 2 * K)
      linarith only [hx, hy']

end
end KPZErgodicity.GridTail
