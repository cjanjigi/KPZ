module

public import KPZErgodicity.Main.Shape.HomogenizationLaplace

@[expose] public section

namespace KPZErgodicity.UniformFamily

open MeasureTheory Filter
open scoped Topology

-- Subdivide a displacement into n equal increments of length less than d.
private theorem subdivision (f : ℝ → ℝ) (d : ℝ)
    (hf : ∀ x y : ℝ, |x - y| < d → |f x - f y| ≤ 1)
    (x v : ℝ) (hv : |v| < d) (n : ℕ) :
    |f (x + n * v) - f x| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hf (x + ↑(n + 1) * v) (x + n * v) (by
      rw [Nat.cast_add, Nat.cast_one, show x + (n + 1 : ℝ) * v - (x + n * v) = v by ring]
      exact hv)
    rw [Nat.cast_succ] at hstep ⊢
    exact (abs_sub_le _ (f (x + n * v)) _).trans ((add_le_add hstep ih).trans (add_comm _ _).le)

/-- In the family strengthening of `cor:StHom` (Astra §3B), subdivision gives
a common linear bound on centered increments after the square-root time scaling. -/
theorem centered_growth (A : Set HomogenizationPotential)
    (hA : UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ))) (T : ℝ) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ (U : A) (t : Set.Ioi (0 : ℝ)), t.1 ≤ T → ∀ x w : ℝ,
      |U.1.1 (x + Real.sqrt t.1 * w) - U.1.1 x| ≤ 1 + B * |w| := by
  -- Take one common step size at oscillation one.
  obtain ⟨d, hd, hmod⟩ := Metric.uniformEquicontinuous_iff.mp hA 1 zero_lt_one
  refine ⟨Real.sqrt T / d, by positivity, ?_⟩
  intro U t ht x w
  have hstep : ∀ y z : ℝ, |y - z| < d → |U.1.1 y - U.1.1 z| ≤ 1 := by
    intro y z hyz
    simpa only [Real.dist_eq] using (hmod y z (by rwa [Real.dist_eq]) U).le
  -- Round the required number of steps strictly upwards.
  let v := Real.sqrt t.1 * w
  let n := ⌊|v| / d⌋₊ + 1
  have hn : |v| / d < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (|v| / d)
  have hn0 : 0 < (n : ℝ) := by positivity
  have hv : |v / n| < d := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  have h := subdivision _ d hstep x _ hv n
  rw [mul_div_cancel₀ _ hn0.ne'] at h
  apply h.trans
  have hf := Nat.floor_le (show 0 ≤ |v| / d by positivity)
  have hs := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (abs_nonneg w)
  dsimp [v] at hf
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hf
  dsimp [n, v]
  rw [Nat.cast_add, Nat.cast_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div]
  linarith [div_le_div_of_nonneg_right hs hd.le]

/-- In the joint extension of `cor:StHom` (Astra §3A), square-root scaling removes the time
denominator in the quadratic cost of `hopfLaxReadout`. -/
theorem cost_eq (t : Set.Ioi (0 : ℝ)) (x w : ℝ) :
    (x - (x + Real.sqrt t.1 * w)) ^ 2 / (2 * t.1) = w ^ 2 / 2 := by
  rw [show x - (x + Real.sqrt t.1 * w) = -(Real.sqrt t.1 * w) by ring,
    neg_sq, mul_pow, Real.sq_sqrt t.2.le]
  have ht : 0 < t.1 := t.2
  field_simp

/-- After the affine substitution, `homogenization_exponent_le` and
`homogenization_exists_near_optimizer` identify the same target exponent. -/
theorem transformed_target (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (x δ : ℝ) (hδ : 0 < δ) :
    let m := t.1 / 24 - hopfLaxReadout U t x
    let V := fun w => U.1 (x + Real.sqrt t.1 * w)
    (∀ w : ℝ, -(w ^ 2 / 2 + V w) ≤ m) ∧
      ∃ w : ℝ, m - δ < -(w ^ 2 / 2 + V w) := by
  constructor
  · intro w
    simpa only [cost_eq] using homogenization_exponent_le U t x (x + Real.sqrt t.1 * w)
  · obtain ⟨z, hz⟩ := homogenization_exists_near_optimizer U t x δ hδ
    -- Every original source point has a rescaled preimage for positive time.
    have hs := Real.sqrt_pos.mpr t.2
    refine ⟨(z - x) / Real.sqrt t.1, ?_⟩
    dsimp only
    rw [← cost_eq t x, mul_div_cancel₀ _ hs.ne', add_sub_cancel]
    exact hz

end KPZErgodicity.UniformFamily

end
