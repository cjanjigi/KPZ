module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialTranslatePair
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Frozen.KS.Spaces.Y
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.X0


@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

namespace OpenMathHelpers

private theorem tendsto_div_spatialTranslate_atTop
    {f : ℝ → ℝ} {a x : ℝ}
    (h : Filter.Tendsto (fun y : ℝ => f y / y) Filter.atTop (nhds a)) :
    Filter.Tendsto (fun y : ℝ => f (x + y) / y) Filter.atTop (nhds a) := by
  -- Translate the argument and retain the original slope limit.
  have hshift : Filter.Tendsto (fun y : ℝ => x + y) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_id
  have hcomp : Filter.Tendsto (fun y : ℝ => f (x + y) / (x + y))
      Filter.atTop (nhds a) := by
    simpa only [Function.comp_def] using h.comp hshift
  -- The ratio of the translated and original arguments tends to one.
  have hdiv : Filter.Tendsto (fun y : ℝ => x / y) Filter.atTop (nhds 0) :=
    tendsto_id.const_div_atTop x
  have hfactor : Filter.Tendsto (fun y : ℝ => (x + y) / y)
      Filter.atTop (nhds 1) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    have hadd := hconst.add hdiv
    have hadd' : Filter.Tendsto (fun y : ℝ => 1 + x / y)
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using hadd
    refine hadd'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : y ≠ 0 := by linarith
    field_simp [hy0]; ring
  -- Multiply the two limits and cancel away from zero.
  have hmul : Filter.Tendsto
      (fun y : ℝ => (f (x + y) / (x + y)) * ((x + y) / y))
      Filter.atTop (nhds a) := by
    have hm := hcomp.mul hfactor
    simpa only [mul_one] using hm
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 - x))] with y hy
  have hy1 : (1 : ℝ) ≤ y :=
    (le_max_left (1 : ℝ) (1 - x)).trans hy
  have hyx : 1 - x ≤ y :=
    (le_max_right (1 : ℝ) (1 - x)).trans hy
  have hxy1 : (1 : ℝ) ≤ x + y := by linarith
  have hy0 : y ≠ 0 := by linarith
  have hxy0 : x + y ≠ 0 := by linarith
  field_simp [hy0, hxy0]

private theorem tendsto_div_spatialTranslate_atBot
    {f : ℝ → ℝ} {a x : ℝ}
    (h : Filter.Tendsto (fun y : ℝ => f y / y) Filter.atBot (nhds a)) :
    Filter.Tendsto (fun y : ℝ => f (x + y) / y) Filter.atBot (nhds a) := by
  -- Translate the argument and retain the original slope limit.
  have hshift : Filter.Tendsto (fun y : ℝ => x + y) Filter.atBot Filter.atBot :=
    tendsto_atBot_add_const_left atBot x tendsto_id
  have hcomp : Filter.Tendsto (fun y : ℝ => f (x + y) / (x + y))
      Filter.atBot (nhds a) := by
    simpa only [Function.comp_def] using h.comp hshift
  -- The ratio of the translated and original arguments tends to one.
  have hdiv : Filter.Tendsto (fun y : ℝ => x / y) Filter.atBot (nhds 0) :=
    tendsto_id.const_div_atBot x
  have hfactor : Filter.Tendsto (fun y : ℝ => (x + y) / y)
      Filter.atBot (nhds 1) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atBot (nhds 1) :=
      tendsto_const_nhds
    have hadd := hconst.add hdiv
    have hadd' : Filter.Tendsto (fun y : ℝ => 1 + x / y)
        Filter.atBot (nhds 1) := by
      simpa only [add_zero] using hadd
    refine hadd'.congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    have hy0 : y ≠ 0 := by linarith
    field_simp [hy0]; ring
  -- Multiply the two limits and cancel away from zero.
  have hmul : Filter.Tendsto
      (fun y : ℝ => (f (x + y) / (x + y)) * ((x + y) / y))
      Filter.atBot (nhds a) := by
    have hm := hcomp.mul hfactor
    simpa only [mul_one] using hm
  refine hmul.congr' ?_
  filter_upwards [eventually_le_atBot (min (-1 : ℝ) (-1 - x))] with y hy
  have hy1 : y ≤ (-1 : ℝ) := hy.trans (min_le_left _ _)
  have hyx : y ≤ -1 - x := hy.trans (min_le_right _ _)
  have hxy1 : x + y ≤ (-1 : ℝ) := by linarith
  have hy0 : y ≠ 0 := by linarith
  have hxy0 : x + y ≠ 0 := by linarith
  field_simp [hy0, hxy0]

end OpenMathHelpers

/-- S, eq. (Ythetadef) defines the pair slopes and eq. (taudef) defines translation.
The provider derives preservation by composing both end limits with the common shift
and applying the factor `1 + x / y`. The carrier input is `spatialTranslate_mem`. -/
theorem spatialTranslate_Y_provider (θ : Set.Ioi (0 : ℝ)) (x : ℝ)
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ Y θ) :
    spatialTranslatePair x p ∈ Y θ := by
  -- Apply the scalar limit at each end to both coordinates.
  simp only [Y, Set.mem_ofPred_eq, spatialTranslatePair] at hp ⊢
  rcases hp with ⟨h11, h12, h21, h22⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_div_spatialTranslate_atTop (x := x) h11)
  · simpa [spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_div_spatialTranslate_atBot (x := x) h12)
  · simpa [spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_div_spatialTranslate_atTop (x := x) h21)
  · simpa [spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_div_spatialTranslate_atBot (x := x) h22)

end PathLaws.KS


end
