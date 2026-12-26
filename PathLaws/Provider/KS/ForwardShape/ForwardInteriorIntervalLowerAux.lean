module

public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

@[expose] public section

namespace PathLaws.KS

open Filter KPZErgodicity
open scoped Topology

-- Apply the coordinate-sum consequence of JRS `thm:Z-cont` at the forward point,
-- as required by KS-E12 for Dunlap–Sørensen `lem:shapefn`.
private theorem forward_green_error_uniform (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (t r y v : ℝ), A ≤ t → |r| ≤ C → |y| ≤ C →
      ∀ htr : 0 ≤ t + r,
        |greenShapeLogError z ⟨(0, t * v, t + r, y), htr⟩| ≤
          η * t * (1 + v ^ 2) := by
  -- Choose a threshold that absorbs the coordinate-independent error and the shifts.
  obtain ⟨K, _, hb⟩ := greenShapeLogError_le_coordinate_sum z hshape (η / 8) (by positivity)
  let A : ℝ := max 1 (K + 2 * C + 1)
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro t r y v ht hr hy htr
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htK : K + 2 * C + 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  -- The source point t*v contributes at most t times the weight 1 + v².
  have hv : |v| ≤ 1 + v ^ 2 := by
    have h := sq_nonneg (|v| - 1 / 2)
    nlinarith [sq_abs v]
  have hscale : t * |v| ≤ t * (1 + v ^ 2) := mul_le_mul_of_nonneg_left hv ht0
  have hbase := hb 0 (t * v) (t + r) y htr
  rw [abs_zero, abs_mul, abs_of_nonneg ht0] at hbase
  have htrabs : |t + r| ≤ t + C := by
    have h := abs_add_le t r
    rw [abs_of_nonneg ht0] at h
    linarith
  have hsum : K + 0 + t * |v| + |t + r| + |y| ≤
      t * (2 + (1 + v ^ 2)) := by nlinarith [hscale]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ η / 8 by positivity)
  have hsq : 0 ≤ v ^ 2 := sq_nonneg v
  have hpos : 0 ≤ η * t := mul_nonneg hη.le ht0
  nlinarith [mul_nonneg hpos hsq]

/-- The forward tilted Green integrand has a uniform logarithmic bound for
Dunlap–Sørensen `lem:shapefn` with KS-E12. The Green-box input comes from
`greenShapeLogError_le_coordinate_sum` for JRS `thm:Z-cont`. The Gaussian terms
use `gaussian_log_prefactor_uniform` and `gaussian_scaled_quadratic_bound`. -/
theorem forward_tilted_log_uniform
    (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (θ C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (t r y v : ℝ), A ≤ t → |r| ≤ C → |y| ≤ C →
        ∀ htr : 0 < t + r,
          |Real.log (tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr (t * v)) -
            t * integralQuadraticRate θ v| ≤ η * t * (1 + v ^ 2) := by
  -- Choose one cutoff for the Green bound and all heat-kernel errors.
  obtain ⟨Ag, hAg, hg⟩ := forward_green_error_uniform z hshape C (η / 4) hC (by positivity)
  obtain ⟨Ap, _, hp⟩ := gaussian_log_prefactor_uniform (η / 4) (by positivity)
  let K : ℝ := 3 * C + C ^ 2 + C
  let A : ℝ := max Ag (max Ap (max 1 (max (2 * C) (4 * K / η + 1))))
  refine ⟨A, hAg.trans_le (le_max_left _ _), ?_⟩
  intro t r y v ht hr hy htr
  obtain ⟨htg, htp, ht1, htC, htK⟩ :
      Ag ≤ t ∧ Ap ≤ t ∧ 1 ≤ t ∧ 2 * C ≤ t ∧ 4 * K / η + 1 ≤ t := by
    simpa only [A, max_le_iff] using ht
  have hr' := abs_le.mp hr
  have ht0 : 0 < t := by linarith
  -- The bounded time shift leaves the heat duration comparable to t.
  have hslo : t / 2 ≤ t + r := by linarith
  have hshi : t + r ≤ 2 * t := by linarith
  have hgreen := abs_le.mp (hg t r y v htg hr hy htr.le)
  have hpref := abs_le.mp (hp t (t + r) htp hslo hshi)
  have hquad := abs_le.mp (gaussian_scaled_quadratic_bound C t r y v hC ht1 htC hr hy)
  have hcoeff : K ≤ η * t / 4 := by
    have h := (div_le_iff₀ hη).mp (show 4 * K / η ≤ t by linarith)
    nlinarith
  have hw : 0 ≤ 1 + v ^ 2 := by positivity
  have hweighted := mul_le_mul_of_nonneg_right hcoeff hw
  have hconst : C ≤ K := by
    dsimp only [K]
    nlinarith [sq_nonneg C]
  have hconst' : C ≤ η * t / 4 := hconst.trans hcoeff
  have hweighted' : η * t / 4 ≤ η * t / 4 * (1 + v ^ 2) := by
    nlinarith [mul_nonneg (show 0 ≤ η * t / 4 by positivity) (sq_nonneg v)]
  -- Combine the Green error, Gaussian prefactor, quadratic error, and time shift.
  rw [log_tiltedVelocityIntegrand]
  simp only [sub_zero]
  dsimp [integralQuadraticRate]
  apply abs_le.mpr
  dsimp [K] at hweighted
  have hcw : 0 ≤ C * (1 + v ^ 2) := mul_nonneg hC hw
  constructor <;>
    nlinarith only [hgreen.1, hgreen.2, hpref.1, hpref.2, hquad.1, hquad.2,
      hweighted, hweighted', hr'.1, hr'.2, hconst', hcw]

end PathLaws.KS

end
