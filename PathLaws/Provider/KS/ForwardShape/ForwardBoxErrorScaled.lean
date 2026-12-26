module

public import PathLaws.Frozen.KS.ForwardShape.ForwardBoxRadius
import KPZErgodicity.Main.Provider.GreenShape.GreenShape
import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The scaled forward Green error for Dunlap–Sørensen, Lemma 2.6
(`lem:shapefn`, KS-E12), follows from `green_shape_provider` (JRS `thm:Z-cont`)
and `greenShapeLogError_eventually_le` on the prescribed expanding box. -/
theorem forward_box_error_scaled_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (C : ℝ) (hC : 0 ≤ C), ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      C < t ∧ ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
        ∀ (x : ℝ) (htr : 0 < t + r) (hCt : C < t),
          0 < physicalGreen (Z ω) (t + r) y 0 x htr ∧
          |Real.log (physicalGreen (Z ω) (t + r) y 0 x htr) +
            (t + r) / 24 - Real.log (heat (t + r) (y - x))| / t ≤
            ε * (forwardBoxRadius ⟨C, hC⟩ ⟨t, hCt⟩ x : ℝ) / t := by
  -- Use the uniform Green box estimate and positivity on the same event.
  filter_upwards [green_shape_provider P W hW Z hZ] with ω hω
  obtain ⟨hz, hshape⟩ := hω
  intro C hC ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (greenShapeLogError_eventually_le ⟨Z ω, hz⟩ 1 (hshape 1 one_pos) ε hε)
  -- Taking t above both cutoffs ensures every prescribed radius exceeds N.
  filter_upwards [eventually_gt_atTop (max C (N : ℝ))] with t ht
  have hCt' : C < t := (le_max_left _ _).trans_lt ht
  have hNt : (N : ℝ) < t := (le_max_right _ _).trans_lt ht
  refine ⟨hCt', ?_⟩
  intro r hr y hy x htr hCt
  have htpos : 0 < t := hC.trans_lt hCt
  have habsx : 0 ≤ |x| := abs_nonneg x
  let n : ℕ+ := ⟨forwardBoxRadius ⟨C, hC⟩ ⟨t, hCt⟩ x,
    Nat.ceil_pos.mpr (by linarith only [htpos, hC, habsx])⟩
  have hceil : t + 2 * C + |x| + 1 ≤ (n : ℝ) := Nat.le_ceil _
  have hNn : N ≤ n := by
    have hle : (N : ℝ) ≤ (n : ℝ) := by linarith only [hNt, hceil, hC, habsx]
    exact_mod_cast hle
  -- The ordered point fits because the radius bounds each coordinate in absolute value.
  let p : ↥timeOrderedQuadruples := ⟨(0, x, t + r, y), htr.le⟩
  have hbox : p ∈ greenExpandingBox 1 n := by
    change 0 ≤ t + r ∧ 0 ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      t + r ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      x ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      y ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ))
    have hnpos : 0 ≤ (n : ℝ) := by positivity
    have htime : |t + r| ≤ (n : ℝ) := by
      rw [abs_of_pos htr]
      linarith only [hr.2, hceil, hC, habsx]
    have hsource : |x| ≤ (n : ℝ) := by linarith only [hceil, hC, htpos]
    have htarget : |y| ≤ (n : ℝ) := by
      have hyC := abs_le.mpr hy
      linarith only [hyC, hceil, hC, htpos, habsx]
    simp only [one_mul, Set.mem_Icc, ← abs_le, abs_zero]
    exact ⟨htr.le, hnpos, htime, hsource, htarget⟩
  have herror := hN n hNn p hbox
  -- Restore the positive heat factor and identify the logarithmic error.
  have hheat : 0 < heat (t + r) (y - x) := HeatKernel.heat_pos htr _
  have hnorm : 0 < normalizedGreen (Z ω) 1 0 x (t + r) y htr.le := hz p
  have hphysical : physicalGreen (Z ω) (t + r) y 0 x htr =
      heat (t + r) (y - x) * normalizedGreen (Z ω) 1 0 x (t + r) y htr.le := by
    rw [physicalGreen, greenFunction, sub_zero]
  have hlog : Real.log (physicalGreen (Z ω) (t + r) y 0 x htr) +
      (t + r) / 24 - Real.log (heat (t + r) (y - x)) =
      greenShapeLogError ⟨Z ω, hz⟩ p := by
    rw [hphysical, Real.log_mul hheat.ne' hnorm.ne']
    simp only [greenShapeLogError, p, sub_zero]
    ring
  -- Divide the box bound by the positive scaling time.
  refine ⟨hphysical.symm ▸ mul_pos hheat hnorm, ?_⟩
  rw [hlog]
  exact div_le_div_of_nonneg_right herror htpos.le

end PathLaws.KS

end
