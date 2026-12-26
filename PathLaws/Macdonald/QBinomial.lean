/-
Adapted from Google DeepMind PaperLib, PaperLib/Analysis/QCalculus/QBinomial.lean,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, licensed under Apache-2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The proof is specialized to complex bases and uses explicit products and the local
q-Pochhammer convergence lemmas. The coefficient and tail bounds use a common
geometric majorant in place of the general basic hypergeometric API.
-/
module

public import PathLaws.Macdonald.QPochhammer
public import PathLaws.Macdonald.Defs.Cauchy
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

open Filter KPZErgodicity.GridTail
open scoped BigOperators Topology

namespace PathLaws.Macdonald

noncomputable section

/-- The finite products in Borodin–Corwin `qSec` converge for a complex base
in the open unit disk. -/
theorem tendsto_qPochhammer_complex (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 - a * q ^ k)) atTop
      (𝓝 (∏' k : ℕ, (1 - a * q ^ k))) := by
  have hs : Summable (fun k : ℕ => ‖-(a * q ^ k)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  have hp : Multipliable (fun k : ℕ => 1 - a * q ^ k) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  exact hp.hasProd.tendsto_prod_nat

/-- The infinite product in Borodin–Corwin `qSec` is nonzero when both the
base and its argument lie in the open unit disk. -/
theorem qPochhammerInf_complex_ne_zero (q a : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    (∏' k : ℕ, (1 - a * q ^ k)) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(a * q ^ k))
  · intro k
    have hk : ‖a * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
    have hne : a * q ^ k ≠ 1 := by
      intro h
      simp [h] at hk
    simpa only [← sub_eq_add_neg, sub_ne_zero] using hne.symm
  · simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

private def qPochhammerFinite (q b : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - b * q ^ k)

private theorem qPochhammerFinite_zero (q b : ℂ) : qPochhammerFinite q b 0 = 1 := by
  simp [qPochhammerFinite]

private theorem qPochhammerFinite_succ (q b : ℂ) (n : ℕ) :
    qPochhammerFinite q b (n + 1) = qPochhammerFinite q b n * (1 - b * q ^ n) :=
  Finset.prod_range_succ _ n

private theorem qPochhammerFinite_succ_left (q b : ℂ) (n : ℕ) :
    qPochhammerFinite q b (n + 1) = qPochhammerFinite q (b * q) n * (1 - b) := by
  unfold qPochhammerFinite
  rw [Finset.prod_range_succ']
  simp only [pow_succ', pow_zero, mul_one, mul_assoc]

private theorem qPochhammerFinite_sub_shift (q a : ℂ) (n : ℕ) :
    qPochhammerFinite q a (n + 1) - qPochhammerFinite q (a * q) (n + 1) =
      -a * (1 - q ^ (n + 1)) * qPochhammerFinite q (a * q) n := by
  rw [qPochhammerFinite_succ_left, qPochhammerFinite_succ q (a * q), pow_succ']
  ring

private theorem norm_pow_mul_le (q x : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q ^ n * x‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq.le)

private theorem one_sub_pow_succ_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact (lt_irrefl 1) hlt

private theorem qPochhammerFinite_self_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerFinite q q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [← pow_succ']
  exact one_sub_pow_succ_ne_zero q hq k

private def qBinomialSeries (q a x : ℂ) : ℂ :=
  ∑' n : ℕ, qPochhammerFinite q a n / qPochhammerFinite q q n * x ^ n

private theorem qBinomialCoeff_bounded (q a : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖qPochhammerFinite q a n / qPochhammerFinite q q n‖ ≤ C := by
  -- The coefficients converge because the limiting denominator is nonzero.
  have hratio := (tendsto_qPochhammer_complex q a hq).div
    (tendsto_qPochhammer_complex q q hq) (qPochhammerInf_complex_ne_zero q q hq hq)
  obtain ⟨C, hC⟩ := hratio.norm.bddAbove_range
  exact ⟨C, fun n => hC (Set.mem_range_self n)⟩

private theorem summable_qBinomial (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => qPochhammerFinite q a n / qPochhammerFinite q q n * x ^ n) := by
  -- Multiply a uniform coefficient bound by a summable geometric sequence.
  obtain ⟨C, hC⟩ := qBinomialCoeff_bounded q a hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C) fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg x) n)

private theorem qBinomialSeries_sub_mul_q (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    qBinomialSeries q a x - qBinomialSeries q a (q * x) =
      (1 - a) * x * qBinomialSeries q (a * q) x := by
  have hqx : ‖q * x‖ < 1 := by
    simpa only [pow_one] using (norm_pow_mul_le q x hq 1).trans_lt hx
  have hs := summable_qBinomial q a x hq hx
  have hshift := summable_qBinomial q a (q * x) hq hqx
  -- Subtract the series and cancel their equal constant terms.
  simp only [qBinomialSeries]
  rw [← hs.tsum_sub hshift, (hs.sub hshift).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  -- The difference of the powers supplies the last denominator factor.
  rw [qPochhammerFinite_succ_left q a, qPochhammerFinite_succ q q,
    mul_pow, ← pow_succ' q, pow_succ' x]
  field_simp [qPochhammerFinite_self_ne_zero q hq n, one_sub_pow_succ_ne_zero q hq n]

private theorem qBinomialSeries_sub_shift_a (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    qBinomialSeries q a x - qBinomialSeries q (a * q) x =
      -(a * x) * qBinomialSeries q (a * q) x := by
  have hs := summable_qBinomial q a x hq hx
  have hshift := summable_qBinomial q (a * q) x hq hx
  -- Subtract the two series with arguments a and aq in their numerator products.
  simp only [qBinomialSeries]
  rw [← hs.tsum_sub hshift, (hs.sub hshift).tsum_eq_zero_add]
  simp only [qPochhammerFinite_zero, div_one, pow_zero, mul_one, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  -- The contiguous product identity supplies the last denominator factor again.
  rw [← sub_mul, ← sub_div, qPochhammerFinite_sub_shift, qPochhammerFinite_succ q q,
    ← pow_succ' q, pow_succ' x]
  field_simp [qPochhammerFinite_self_ne_zero q hq n, one_sub_pow_succ_ne_zero q hq n]

private theorem qBinomialSeries_functional_eq (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    (1 - x) * qBinomialSeries q a x = (1 - a * x) * qBinomialSeries q a (q * x) := by
  -- Eliminate the series with the shifted numerator parameter.
  have hxshift := qBinomialSeries_sub_mul_q q a x hq hx
  have hashift := qBinomialSeries_sub_shift_a q a x hq hx
  linear_combination (1 - a * x) * hxshift - (1 - a) * x * hashift

private theorem qBinomialSeries_iter (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (N : ℕ) :
    qPochhammerFinite q x N * qBinomialSeries q a x =
      qPochhammerFinite q (a * x) N * qBinomialSeries q a (q ^ N * x) := by
  -- Apply the functional equation successively at x, qx, and the subsequent shifts.
  induction N with
  | zero => simp [qPochhammerFinite_zero]
  | succ N ih =>
    have hstep := qBinomialSeries_functional_eq q a (q ^ N * x) hq
      ((norm_pow_mul_le q x hq N).trans_lt hx)
    rw [← mul_assoc q (q ^ N) x, ← pow_succ'] at hstep
    calc
      qPochhammerFinite q x (N + 1) * qBinomialSeries q a x
          = (1 - q ^ N * x) * (qPochhammerFinite q x N * qBinomialSeries q a x) := by
            rw [qPochhammerFinite_succ]
            ring
      _ = qPochhammerFinite q (a * x) N * ((1 - q ^ N * x) * qBinomialSeries q a (q ^ N * x)) := by
            rw [ih, mul_left_comm]
      _ = qPochhammerFinite q (a * x) (N + 1) * qBinomialSeries q a (q ^ (N + 1) * x) := by
            rw [hstep, qPochhammerFinite_succ]
            ring

private theorem tendsto_qBinomialSeries_pow_mul (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Tendsto (fun N : ℕ => qBinomialSeries q a (q ^ N * x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := qBinomialCoeff_bounded q a hq
  let majorant : ℕ → ℝ := fun n => C * ‖x‖ ^ n
  have hmajorant : Summable majorant :=
    (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C
  -- The tail after the constant term carries a factor q^N x, which tends to zero.
  have hzero : Tendsto (fun N : ℕ => ‖q ^ N * x‖ * ∑' n, majorant n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    simpa only [zero_mul, norm_zero] using (hpow.mul_const x).norm.mul_const (∑' n, majorant n)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hzero
  let y := q ^ N * x
  have hy : ‖y‖ ≤ ‖x‖ := norm_pow_mul_le q x hq N
  have hs := summable_qBinomial q a y hq (hy.trans_lt hx)
  change ‖qBinomialSeries q a y - 1‖ ≤ ‖y‖ * ∑' n, majorant n
  rw [qBinomialSeries, hs.tsum_eq_zero_add]
  simp only [qPochhammerFinite_zero, div_one, pow_zero, mul_one, add_sub_cancel_left]
  have htail :
      (∑' n : ℕ, qPochhammerFinite q a (n + 1) / qPochhammerFinite q q (n + 1) * y ^ (n + 1)) =
        y * ∑' n : ℕ, qPochhammerFinite q a (n + 1) / qPochhammerFinite q q (n + 1) * y ^ n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_succ, mul_comm y, mul_assoc]
  rw [htail, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
  -- The remaining shifted tail is bounded by the common geometric majorant.
  have hle (n : ℕ) :
      ‖qPochhammerFinite q a (n + 1) / qPochhammerFinite q q (n + 1) * y ^ n‖ ≤ majorant n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hC (n + 1)) (pow_le_pow_left₀ (norm_nonneg y) hy n)
      (pow_nonneg (norm_nonneg y) n) ((norm_nonneg _).trans (hC (n + 1)))
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hmajorant
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hmajorant)

/-- Borodin–Corwin state the q-binomial theorem in `qSec`, citing Andrews,
Askey and Roy, Theorem 10.2.1. This proof uses the attributed PaperLib
derivation for a complex base in the open unit disk. -/
theorem hasSum_qBinomial_complex (q a x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    let finite (b : ℂ) (n : ℕ) := ∏ k ∈ Finset.range n, (1 - b * q ^ k)
    let infinite (b : ℂ) := ∏' k : ℕ, (1 - b * q ^ k)
    HasSum (fun n : ℕ => finite a n / finite q n * x ^ n)
      (infinite (a * x) / infinite x) := by
  let infinite (b : ℂ) := ∏' k : ℕ, (1 - b * q ^ k)
  change HasSum (fun n : ℕ => qPochhammerFinite q a n / qPochhammerFinite q q n * x ^ n)
    (infinite (a * x) / infinite x)
  -- Both sides of the iterated equation converge, with the shifted series tending to one.
  have hleft : Tendsto (fun N : ℕ => qPochhammerFinite q x N * qBinomialSeries q a x)
      atTop (𝓝 (infinite x * qBinomialSeries q a x)) :=
    (tendsto_qPochhammer_complex q x hq).mul_const (qBinomialSeries q a x)
  have hright : Tendsto (fun N : ℕ => qPochhammerFinite q x N * qBinomialSeries q a x)
      atTop (𝓝 (infinite (a * x))) := by
    have hmul : Tendsto
        (fun N : ℕ => qPochhammerFinite q (a * x) N * qBinomialSeries q a (q ^ N * x))
        atTop (𝓝 (infinite (a * x) * 1)) :=
      (tendsto_qPochhammer_complex q (a * x) hq).mul (tendsto_qBinomialSeries_pow_mul q a x hq hx)
    rw [mul_one] at hmul
    exact hmul.congr fun N => (qBinomialSeries_iter q a x hq hx N).symm
  have hprod := tendsto_nhds_unique hleft hright
  -- Divide the limiting identity by the nonzero denominator and identify the sum.
  have hsum : qBinomialSeries q a x = infinite (a * x) / infinite x :=
    eq_div_of_mul_eq (qPochhammerInf_complex_ne_zero q x hq hx)
      ((mul_comm _ _).trans hprod)
  rw [← hsum]
  exact (summable_qBinomial q a x hq hx).hasSum

/-- The one-variable q-binomial theorem of Borodin–Corwin `qSec`, as convergence
of its Taylor series for the real Macdonald base. -/
theorem hasSum_qBinomial (q : QParameter) (a x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => qBinomialCoeff q a n * x ^ n)
      (qPochhammerInf q (a * x) / qPochhammerInf q x) := by
  -- The real parameter embeds into the complex unit disk.
  have hq : ‖(q.1 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg q.2.1.le]
    exact q.2.2
  exact hasSum_qBinomial_complex (q.1 : ℂ) a x hq hx

end

end PathLaws.Macdonald
