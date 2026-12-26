module

public import KPZErgodicity.Main.Homogenization.UniformFamily.Cost
public import KPZErgodicity.Main.Homogenization.UniformFamily.HeightFamily

@[expose] public section

namespace KPZErgodicity.UniformFamily

open MeasureTheory Filter
open scoped Topology

-- Keep both integrability and positivity through the affine substitution.
private theorem affine_integral (f : ℝ → ℝ) (hf : Integrable f) (hp : 0 < ∫ z, f z)
    (x s : ℝ) (hs : 0 < s) :
    Integrable (fun w : ℝ => f (x + s * w)) ∧
    0 < (∫ w : ℝ, f (x + s * w)) ∧
    Real.log (∫ z, f z) = Real.log s + Real.log (∫ w : ℝ, f (x + s * w)) := by
  -- Translation preserves volume, and dilation divides the integral by s.
  have hi := (hf.comp_add_left x).comp_mul_left' hs.ne'
  have heq := Measure.integral_comp_mul_left (fun z : ℝ => f (x + z)) s
  rw [integral_add_left_eq_self f x, abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at heq
  refine ⟨hi, heq.symm ▸ mul_pos (inv_pos.mpr hs) hp, ?_⟩
  rw [heq, Real.log_mul (inv_ne_zero hs.ne') hp.ne', Real.log_inv]
  ring

/-- In `homogenization_height_laplace` the Jacobian at square-root time cancels
the singular time factor, as required for the family strengthening of `cor:StHom`. -/
theorem height_rescaled (g : PositiveGreenFunction)
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (a x : ℝ) (ha : 0 < a) (h : ℝ → ℝ)
    (hh : is_height_evolution g.1 (a * t.1) 0 (mul_pos ha t.2).le
      (homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩) h) :
    let F := fun w : ℝ => -(w ^ 2 / 2 + U.1 (x + Real.sqrt t.1 * w)) +
      greenShapeLogError g ⟨(0, a * (x + Real.sqrt t.1 * w), a * t.1, a * x),
        (mul_pos ha t.2).le⟩ / a
    Integrable (fun w : ℝ => Real.exp (a * F w)) ∧
    0 < (∫ w : ℝ, Real.exp (a * F w)) ∧
    h (a * x) = Real.log a - Real.log (Real.sqrt (2 * Real.pi * (a * 1))) -
      a * t.1 / 24 + Real.log (∫ w : ℝ, Real.exp (a * F w)) := by
  -- The accepted representation includes integrability and strict positivity at every scale.
  obtain ⟨hi, hp, hv⟩ := homogenization_height_laplace g U t a x ha h hh
  have hs := Real.sqrt_pos.mpr t.2
  obtain ⟨hi', hp', hlog⟩ := affine_integral _ hi hp x _ hs
  simp_rw [cost_eq] at hi' hp' hlog
  refine ⟨hi', hp', ?_⟩
  -- Split the heat logarithm before estimating it, so no small-time logarithm remains.
  have hbase : 0 < 2 * Real.pi * a := by positivity
  have hcancel : Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) =
      Real.log (Real.sqrt (2 * Real.pi * (a * 1))) + Real.log (Real.sqrt t.1) := by
    rw [← mul_assoc, mul_one, Real.sqrt_mul hbase.le,
      Real.log_mul (Real.sqrt_pos.mpr hbase).ne' hs.ne']
  dsimp only
  rw [hv, hlog, hcancel]
  ring

-- Bound the transformed source uniformly, including unbounded w.
private theorem source_bound (T C x w : ℝ) (t : Set.Ioi (0 : ℝ))
    (ht : t.1 ≤ T) (hx : |x| ≤ C) :
    |x + Real.sqrt t.1 * w| ≤ C + Real.sqrt T * (1 + w ^ 2) := by
  have hw : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (|w| - 1 / 2), sq_abs w]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add hx (mul_le_mul (Real.sqrt_le_sqrt ht) hw (abs_nonneg _) (by positivity))

/-- The coordinate estimate `greenShapeLogError_le_coordinate_sum` gives a single
perturbation envelope on the whole positive time strip in the extension of `cor:StHom`. -/
theorem green_error (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (T C η : ℝ) (hT : 0 < T) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ a : ℝ in atTop, ∀ (ha : 0 < a) (t : Set.Ioi (0 : ℝ)), t.1 ≤ T →
      ∀ x : ℝ, |x| ≤ C → ∀ w : ℝ,
        |greenShapeLogError g ⟨(0, a * (x + Real.sqrt t.1 * w), a * t.1, a * x),
          (mul_pos ha t.2).le⟩ / a| ≤ η * (1 + w ^ 2) := by
  -- Choose the box tolerance with the horizon and terminal window already fixed.
  let D := 1 + C + T + C + Real.sqrt T
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨K, _, hbound⟩ :=
    greenShapeLogError_le_coordinate_sum g hshape (η / D) (by positivity)
  filter_upwards [eventually_ge_atTop K] with a haK
  intro ha t ht x hx w
  let z := x + Real.sqrt t.1 * w
  have hb := hbound 0 (a * z) (a * t.1) (a * x) (mul_pos ha t.2).le
  rw [abs_zero, abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos t.2] at hb
  -- Absorb the fixed box threshold in a, then dominate the coordinate sum.
  have hsum : K + 0 + a * |z| + a * t.1 + a * |x| ≤ a * (D * (1 + w ^ 2)) := by
    have hz : |z| ≤ C + Real.sqrt T * (1 + w ^ 2) := source_bound T C x w t ht hx
    have hq := mul_nonneg (show 0 ≤ 1 + C + T + C by positivity) (sq_nonneg w)
    calc
      _ ≤ a * (1 + |z| + t.1 + |x|) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) ha.le
  have he := hb.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg hη.le hD.le))
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact he.trans_eq (by field_simp)

end KPZErgodicity.UniformFamily

end
