module

public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

@[expose] public section

namespace PathLaws.KS

open Filter KPZErgodicity
open scoped Topology

/-- In Dunlap–Sørensen, Lemma 2.6 (`lem:shapefn`, KS-E12), the forward
logarithmic envelope follows from `greenShapeLogError_le_coordinate_sum`,
`gaussian_log_prefactor_uniform` and `gaussian_scaled_quadratic_bound`. -/
theorem forward_tiltedVelocityIntegrand_log_uniform (z : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (θ C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (t r y v : ℝ), A ≤ t → |r| ≤ C → |y| ≤ C →
      ∀ htr : 0 < t + r,
        |Real.log (tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr (t * v)) -
          t * integralQuadraticRate θ v| ≤ η * t * (1 + v ^ 2) := by
  -- Choose a common threshold for the Green, Gaussian and duration errors.
  obtain ⟨K, hK, hbox⟩ :=
    greenShapeLogError_le_coordinate_sum z hshape (η / 16) (by positivity)
  obtain ⟨B, _, hpref⟩ := gaussian_log_prefactor_uniform (η / 4) (by positivity)
  have hthreshold : ∀ᶠ t : ℝ in atTop,
      B ≤ t ∧ 1 ≤ t ∧ K + 2 * C ≤ t ∧ 4 * (4 * C + C ^ 2) / η ≤ t :=
    (eventually_ge_atTop B).and ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop (K + 2 * C)).and
        (eventually_ge_atTop (4 * (4 * C + C ^ 2) / η))))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hthreshold
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t r y v ht hr hy htr
  obtain ⟨htB, ht1, htK, htη⟩ := hA t ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have htC : 2 * C ≤ t := by linarith only [hK, htK]
  have hr' := abs_le.mp hr
  -- Apply the box bound at the forward point, with spatial source t * v.
  have hv : |v| ≤ 1 + v ^ 2 := by
    nlinarith only [sq_nonneg (|v| - 1 / 2), sq_abs v]
  have hscale := mul_le_mul_of_nonneg_left hv ht0.le
  have hgreen := hbox 0 (t * v) (t + r) y htr.le
  rw [abs_zero, add_zero, abs_mul, abs_of_pos ht0, abs_of_pos htr] at hgreen
  have hcoord : K + t * |v| + (t + r) + |y| ≤ 4 * t * (1 + v ^ 2) := by
    nlinarith only [hscale, hr'.2, hy, htK, ht0, mul_nonneg ht0.le (sq_nonneg v)]
  have hgreen' : |greenShapeLogError z ⟨(0, t * v, t + r, y), htr.le⟩| ≤
      η * t / 4 * (1 + v ^ 2) := by
    refine hgreen.trans ?_
    calc
      _ ≤ (η / 16) * (4 * t * (1 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)
      _ = _ := by ring
  -- The duration lies between half and twice t, so the prefactor is sublinear.
  have hp := hpref t (t + r) htB
    (by linarith only [hr'.1, htC]) (by linarith only [hr'.2, htC, hC])
  rw [show η / 4 * t = η * t / 4 by ring] at hp
  have hw : 0 ≤ 1 + v ^ 2 := by positivity
  have hweight : η * t / 4 ≤ η * t / 4 * (1 + v ^ 2) := by
    nlinarith only [mul_nonneg (show 0 ≤ η * t / 4 by positivity) (sq_nonneg v)]
  -- Bound the Gaussian quadratic correction and the change in the duration cost.
  have hquad := gaussian_scaled_quadratic_bound C t r y v hC ht1 htC hr hy
  have hcoeff : 4 * C + C ^ 2 ≤ η * t / 4 := by
    have h := (div_le_iff₀ hη).mp htη
    linarith only [h]
  have hq := hquad.trans (mul_le_mul_of_nonneg_right
    (show 3 * C + C ^ 2 ≤ η * t / 4 by linarith only [hC, hcoeff]) hw)
  have hd : |r| ≤ η * t / 4 * (1 + v ^ 2) :=
    hr.trans ((show C ≤ η * t / 4 by linarith only [hC, sq_nonneg C, hcoeff]).trans hweight)
  -- Expand the logarithm and add the four error bounds.
  rw [log_tiltedVelocityIntegrand, sub_zero, integralQuadraticRate]
  have hg := abs_le.mp hgreen'
  have hp' := abs_le.mp (hp.trans hweight)
  have hq' := abs_le.mp hq
  have hd' := abs_le.mp hd
  have hbudget : 0 ≤ η * t / 4 * (1 + v ^ 2) := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [hg.1, hg.2, hp'.1, hp'.2, hq'.1, hq'.2, hd'.1, hd'.2, hbudget]

end PathLaws.KS

end
