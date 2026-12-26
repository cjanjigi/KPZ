module

import PathLaws.Provider.KS.Spaces.Instances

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


/-- S, eq. (taudef) defines translation; eq. (Ythetadef) gives the two-end slope condition. The provider derives preservation by shifting the quotient and applying the denominator correction 1+x/y. -/
theorem spatialTranslate_slope_provider (x a : ℝ) (f : ↥GreensCDRP.ckpz)
    (h : hasTwoEndSlopes a f.1) :
    hasTwoEndSlopes a (spatialTranslate x f.1) := by
  rcases h with ⟨hbot, htop⟩
  -- A fixed numerator divided by the spatial variable vanishes at either end.
  have hdivTop (c : ℝ) : Tendsto (fun y : ℝ => c / y) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id)
  have hdivBot (c : ℝ) : Tendsto (fun y : ℝ => c / y) atBot (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atBot tendsto_id)
  -- Translation tends to the same end, so the original slope limits compose with it.
  have hshiftBot : Tendsto (fun y : ℝ => x + y) atBot atBot :=
    tendsto_atBot_add_const_left atBot x tendsto_id
  have hshiftTop : Tendsto (fun y : ℝ => x + y) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_id
  have hquotBot :
      Tendsto (fun y : ℝ => f.1 (x + y) / (x + y)) atBot (nhds a) :=
    hbot.comp hshiftBot
  have hquotTop :
      Tendsto (fun y : ℝ => f.1 (x + y) / (x + y)) atTop (nhds a) :=
    htop.comp hshiftTop
  -- The correction factor for the changed denominator tends to one.
  have hfactorBot : Tendsto (fun y : ℝ => 1 + x / y) atBot (nhds 1) := by
    simpa using
      (tendsto_const_nhds.add (hdivBot x) :
        Tendsto (fun y : ℝ => 1 + x / y) atBot (nhds (1 + 0)))
  have hfactorTop : Tendsto (fun y : ℝ => 1 + x / y) atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds.add (hdivTop x) :
        Tendsto (fun y : ℝ => 1 + x / y) atTop (nhds (1 + 0)))
  -- Eventually both denominators are nonzero, giving the translated quotient.
  constructor
  · have hprod :
        Tendsto
          (fun y : ℝ => (f.1 (x + y) / (x + y)) * (1 + x / y))
          atBot (nhds a) := by
      simpa using hquotBot.mul hfactorBot
    refine hprod.congr' ?_
    filter_upwards [eventually_le_atBot (min (-1 : ℝ) (-x - 1))] with y hy
    have hyone : y ≤ (-1 : ℝ) := hy.trans (min_le_left _ _)
    have hyx : y ≤ -x - 1 := hy.trans (min_le_right _ _)
    have hy_lt : y < 0 := by linarith
    have hxy_lt : x + y < 0 := by linarith
    have hy0 : y ≠ 0 := ne_of_lt hy_lt
    have hxy0 : x + y ≠ 0 := ne_of_lt hxy_lt
    simp only [spatialTranslate]
    field_simp [hy0, hxy0] ; ring
  · have hprod :
        Tendsto
          (fun y : ℝ => (f.1 (x + y) / (x + y)) * (1 + x / y))
          atTop (nhds a) := by
      simpa using hquotTop.mul hfactorTop
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 - x))] with y hy
    have hyone : (1 : ℝ) ≤ y := (le_max_left _ _).trans hy
    have hyx : 1 - x ≤ y := (le_max_right _ _).trans hy
    have hy_lt : 0 < y := by linarith
    have hxy_lt : 0 < x + y := by linarith
    have hy0 : y ≠ 0 := ne_of_gt hy_lt
    have hxy0 : x + y ≠ 0 := ne_of_gt hxy_lt
    simp only [spatialTranslate]
    field_simp [hy0, hxy0] ; ring

end PathLaws.KS

end
