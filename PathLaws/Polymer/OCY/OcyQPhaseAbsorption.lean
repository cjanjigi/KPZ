module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Set
open scoped Interval

namespace KPZErgodicity.GridTail

/-- Astra §2C, replacing the uniform tail step of BCF `compactifyprop`.
The quadratic-to-linear radial loss absorbs linear growth uniformly for small ε. -/
theorem bcf_q_phase_absorption (B c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∃ a > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r : ℝ,
      B * |r| - c * |r| ^ 2 / (1 + ε * |r|) ≤ C - a * |r| := by
  refine ⟨(B + 1) ^ 2 / (2 * c), 1, by norm_num,
    c / (2 * (|B| + 2)), by positivity, ?_⟩
  intro ε hε r
  rcases hε with ⟨hε, hεlt⟩
  set x : ℝ := |r| with hxdef
  have hx : 0 ≤ x := by rw [hxdef]; exact abs_nonneg r
  have hden : 0 < 1 + ε * x := by
    have hnonneg : 0 ≤ ε * x := mul_nonneg hε.le hx
    linarith
  -- Complete the square to control the quadratic regime.
  have hcomplete :
      (B + 1) * x - c * x ^ 2 / 2 ≤ (B + 1) ^ 2 / (2 * c) := by
    have hnonneg : 0 ≤ (c * x - (B + 1)) ^ 2 / (2 * c) := by positivity
    have hid : (B + 1) ^ 2 / (2 * c) - ((B + 1) * x - c * x ^ 2 / 2) =
        (c * x - (B + 1)) ^ 2 / (2 * c) := by
      field_simp [hc.ne']; ring
    linarith only [hnonneg, hid]
  -- Split at ε|r| = 1 to obtain quadratic and linear decay.

  by_cases hcase : ε * x ≤ 1
  · have hden_le : 1 + ε * x ≤ 2 := by linarith
    have hloss : c * x ^ 2 / 2 ≤ c * x ^ 2 / (1 + ε * x) := by
      apply (le_div_iff₀ hden).2
      calc
        c * x ^ 2 / 2 * (1 + ε * x) ≤ c * x ^ 2 / 2 * 2 :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = c * x ^ 2 := by ring
    calc
      B * x - c * x ^ 2 / (1 + ε * x) ≤ B * x - c * x ^ 2 / 2 :=
        sub_le_sub_left hloss (B * x)
      _ ≤ (B + 1) ^ 2 / (2 * c) - 1 * x := by nlinarith [hcomplete]
  · have hcase' : 1 ≤ ε * x := le_of_lt (lt_of_not_ge hcase)
    have hden_le : 1 + ε * x ≤ 2 * ε * x := by nlinarith
    have hloss : c * x / (2 * ε) ≤ c * x ^ 2 / (1 + ε * x) := by
      apply (le_div_iff₀ hden).2
      calc
        c * x / (2 * ε) * (1 + ε * x) ≤ c * x / (2 * ε) * (2 * ε * x) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = c * x ^ 2 := by field_simp [hε.ne']
    have hD : 0 < |B| + 2 := by have := abs_nonneg B; linarith
    have hBplus : B + 1 ≤ |B| + 2 := by have := le_abs_self B; linarith
    have hprod : ε * (2 * (|B| + 2)) < c :=
      (lt_div_iff₀ (show 0 < 2 * (|B| + 2) by positivity)).mp hεlt
    have hbound : (|B| + 2) * (2 * ε) < c := by
      calc (|B| + 2) * (2 * ε) = ε * (2 * (|B| + 2)) := by ring
        _ < c := hprod
    have hcoef : B + 1 ≤ c / (2 * ε) := by
      have hstrict : B + 1 < c / (2 * ε) := by
        apply (lt_div_iff₀ (show 0 < 2 * ε by positivity)).2
        calc (B + 1) * (2 * ε) ≤ (|B| + 2) * (2 * ε) :=
            mul_le_mul_of_nonneg_right hBplus (by positivity)
          _ < c := hbound
      exact hstrict.le
    have hmul : (B + 1) * x ≤ (c / (2 * ε)) * x :=
      mul_le_mul_of_nonneg_right hcoef hx
    have hC : 0 ≤ (B + 1) ^ 2 / (2 * c) := by positivity
    calc
      B * x - c * x ^ 2 / (1 + ε * x) ≤ B * x - c * x / (2 * ε) :=
        sub_le_sub_left hloss (B * x)
      _ ≤ -x := by
        have heq : c * x / (2 * ε) = (c / (2 * ε)) * x := by ring
        rw [heq]
        nlinarith [hmul]
      _ ≤ (B + 1) ^ 2 / (2 * c) - 1 * x := by nlinarith

end KPZErgodicity.GridTail
