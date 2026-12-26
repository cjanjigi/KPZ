module

public import KPZErgodicity.Main.Shape.CghOcyUnitTemperature
public import KPZErgodicity.Main.Shape.CghSpatialShift

import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity.GridTail

open MeasureTheory Filter

/-- The Horizon refinements sample cofinal jump counts for the BCF
`scalinglimit` and `ThmCDRPdets`(a) limits at fixed physical duration. -/
theorem tendsto_ocyJumpCount_atTop (d : Set.Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ+ => ocyJumpCount k d) atTop atTop := by
  -- Restrict the natural floor limit to positive refinement indices.
  simpa only [Function.comp_def, ocyJumpCount, Int.floor_toNat] using
    (tendsto_nat_floor_mul_atTop d.1 d.2).comp tendsto_PNat_val_atTop_atTop

/-- On the common positive event, the test on the physical SHE value in Duke
`MomentMatch` agrees with the double-exponential height test in EJP
`ppn:PropConnection`, with `S = exp(-α b)`. -/
theorem she_origin_laplace_eq_cgh_height_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d α : Set.Ioi (0 : ℝ)) (b : ℝ) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      Real.exp (-Real.exp (-α.1 * b) * Real.exp (d.1 / 24) *
        GreensCDRP.sheGreen (Z ω) 1 ⟨(0, 0, d.1, 0), d.2⟩) =
      Real.exp (-Real.exp (α.1 *
        (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α.1 - b))) := by
  -- Use the same positive sample for the physical value and the height.
  filter_upwards [cgh_green_positive_ae P W hW Z hZ] with ω hz
  refine ⟨hz, ?_⟩
  have hpos : 0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(0, 0, d.1, 0), d.2⟩ := by
    change 0 < GreensCDRP.heat (d.1 - 0) (0 - 0) * (Z ω) (⟨(0, 0, d.1, 0), d.2.le⟩, 1)
    rw [sub_zero, sub_self]
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos d.2 0) (hz _)
  -- At the origin the parabola vanishes and the two powers of duration cancel.
  have hheight :
      d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 =
        Real.log (GreensCDRP.sheGreen (Z ω) 1 ⟨(0, 0, d.1, 0), d.2⟩) + d.1 / 24 := by
    have hscaled : cghParabolicHeight ⟨Z ω, hz⟩ d 0 = d.1 ^ (-(1 / 3 : ℝ)) *
        (Real.log (GreensCDRP.sheGreen (Z ω) 1 ⟨(0, 0, d.1, 0), d.2⟩) + d.1 / 24) := by
      norm_num [cghParabolicHeight, cghScaledHeight, narrowWedgeHeight]
    rw [hscaled, ← mul_assoc, ← Real.rpow_add d.2]
    norm_num
  -- Put the threshold and the deterministic centering into the exponential.
  have hexponent :
      α.1 * (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α.1 - b) =
        -α.1 * b + d.1 / 24 +
          Real.log (GreensCDRP.sheGreen (Z ω) 1 ⟨(0, 0, d.1, 0), d.2⟩) := by
    rw [mul_sub, mul_div_cancel₀ _ α.2.ne', hheight]
    ring
  simp only [hexponent, Real.exp_add, Real.exp_log hpos, neg_mul]

end KPZErgodicity.GridTail

end
