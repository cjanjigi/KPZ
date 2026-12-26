module
public import PathLaws.Polymer.OCY.OcyFredholmAsymptotics
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval BigOperators ENNReal NNReal unitInterval

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section
/-- Astra §2B, replacing the product estimate in BCF `compactifyprop`.
Telescoping the reciprocal denominators bounds the sum used for angular variation. -/
theorem bcf_q_angular_sum (q : QParameter) (h : ℝ) (hh : 0 ≤ h) :
    let B := fun j : ℕ => 1 - q.1 ^ (j + 1) + h * q.1 ^ j
    Summable (fun j => q.1 ^ j / (B j) ^ 2) ∧
      (∑' j, q.1 ^ j / (B j) ^ 2) ≤ 2 / ((1 - q.1) * (1 - q.1 + h)) := by
  let B : ℕ → ℝ := fun j => 1 - q.1 ^ (j + 1) + h * q.1 ^ j
  change Summable (fun j => q.1 ^ j / (B j) ^ 2) ∧
    (∑' j, q.1 ^ j / (B j) ^ 2) ≤ 2 / ((1 - q.1) * (1 - q.1 + h))
  have hq0 : 0 < q.1 := q.2.1
  have hq1 : q.1 < 1 := q.2.2
  have h1q : 0 < 1 - q.1 := sub_pos.mpr hq1
  have hB_eq (j : ℕ) :
      B j = (1 - q.1) + (q.1 * (1 - q.1 ^ j) + h * q.1 ^ j) := by
    dsimp [B]
    rw [pow_succ]
    ring
  have hB_lower (j : ℕ) : 1 - q.1 ≤ B j := by
    have hpj : q.1 ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hn : 0 ≤ q.1 * (1 - q.1 ^ j) + h * q.1 ^ j :=
      add_nonneg
        (mul_nonneg hq0.le (sub_nonneg.mpr hpj))
        (mul_nonneg hh (pow_nonneg hq0.le j))
    rw [hB_eq]
    linarith
  have hB_pos (j : ℕ) : 0 < B j :=
    lt_of_lt_of_le h1q (hB_lower j)
  have hB_succ (j : ℕ) : B (j + 1) = (1 - q.1) + q.1 * B j := by
    dsimp [B]
    simp only [pow_succ]
    ring
  have hB_two (j : ℕ) : B (j + 1) ≤ 2 * B j := by
    have hqB : q.1 * B j ≤ B j := by
      have hm := mul_le_mul_of_nonneg_right hq1.le (hB_pos j).le
      nlinarith
    rw [hB_succ]
    nlinarith [hB_lower j]
  have hB_prod (j : ℕ) : B j * B (j + 1) ≤ 2 * (B j) ^ 2 := by
    calc
      B j * B (j + 1) ≤ B j * (2 * B j) :=
        mul_le_mul_of_nonneg_left (hB_two j) (hB_pos j).le
      _ = 2 * (B j) ^ 2 := by ring
  have hnum (j : ℕ) :
      q.1 ^ j * B (j + 1) - B j * q.1 ^ (j + 1) =
        (1 - q.1) * q.1 ^ j := by
    rw [hB_succ, pow_succ]
    ring
  have hdiff (j : ℕ) :
      q.1 ^ j / B j - q.1 ^ (j + 1) / B (j + 1) =
        (1 - q.1) * q.1 ^ j / (B j * B (j + 1)) := by
    have hBj : B j ≠ 0 := ne_of_gt (hB_pos j)
    have hBj1 : B (j + 1) ≠ 0 := ne_of_gt (hB_pos (j + 1))
    rw [div_sub_div _ _ hBj hBj1, hnum j]
  have hpoint (j : ℕ) :
      q.1 ^ j / (B j) ^ 2 ≤
        (2 / (1 - q.1)) *
          (q.1 ^ j / B j - q.1 ^ (j + 1) / B (j + 1)) := by
    have hprod_pos : 0 < B j * B (j + 1) :=
      mul_pos (hB_pos j) (hB_pos (j + 1))
    have heq :
        (2 / (1 - q.1)) *
            ((1 - q.1) * q.1 ^ j / (B j * B (j + 1))) =
          2 * q.1 ^ j / (B j * B (j + 1)) := by
      field_simp [ne_of_gt h1q, ne_of_gt hprod_pos]
    rw [hdiff j, heq]
    apply (div_le_div_iff₀ (pow_pos (hB_pos j) 2) hprod_pos).2
    have hcross :=
      mul_le_mul_of_nonneg_left (hB_prod j) (pow_nonneg hq0.le j)
    nlinarith [hcross]
  have htel (n : ℕ) :
      (∑ j ∈ Finset.range n,
          (q.1 ^ j / B j - q.1 ^ (j + 1) / B (j + 1))) =
        q.1 ^ 0 / B 0 - q.1 ^ n / B n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, q.1 ^ j / (B j) ^ 2) ≤
        2 / ((1 - q.1) * (1 - q.1 + h)) := by
    calc
      (∑ j ∈ Finset.range n, q.1 ^ j / (B j) ^ 2) ≤
          ∑ j ∈ Finset.range n,
            (2 / (1 - q.1)) *
              (q.1 ^ j / B j - q.1 ^ (j + 1) / B (j + 1)) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = (2 / (1 - q.1)) *
          ∑ j ∈ Finset.range n,
            (q.1 ^ j / B j - q.1 ^ (j + 1) / B (j + 1)) := by
        rw [Finset.mul_sum]
      _ = (2 / (1 - q.1)) *
          (q.1 ^ 0 / B 0 - q.1 ^ n / B n) := by
        rw [htel n]
      _ ≤ (2 / (1 - q.1)) * (q.1 ^ 0 / B 0) := by
        have han : 0 ≤ q.1 ^ n / B n :=
          div_nonneg (pow_nonneg hq0.le n) (hB_pos n).le
        have hC : 0 ≤ 2 / (1 - q.1) :=
          div_nonneg (by norm_num) h1q.le
        have hm := mul_nonneg hC han
        nlinarith
      _ = 2 / ((1 - q.1) * (1 - q.1 + h)) := by
        have hB0 : B 0 = 1 - q.1 + h := by simp [B]
        have hden0 : 1 - q.1 + h ≠ 0 := by
          rw [← hB0]
          exact ne_of_gt (hB_pos 0)
        simp only [pow_zero]
        rw [hB0]
        field_simp [ne_of_gt h1q, hden0]

  have hnonneg (j : ℕ) : 0 ≤ q.1 ^ j / (B j) ^ 2 :=
    div_nonneg (pow_nonneg hq0.le j) (sq_nonneg (B j))
  have hs : Summable (fun j => q.1 ^ j / (B j) ^ 2) :=
    summable_of_sum_range_le hnonneg hsum
  have htsum : (∑' j, q.1 ^ j / (B j) ^ 2) ≤
      2 / ((1 - q.1) * (1 - q.1 + h)) :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hsum)
  exact ⟨hs, htsum⟩

end

end KPZErgodicity.GridTail
