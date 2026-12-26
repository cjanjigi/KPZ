module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

@[expose] public section


namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `eq:tildeVreln`, lines 2098–2111: centering the log-sum gives the
weighted log-sum of the centered heights. Proof outline: factor the exponentials
at zero and cancel their normalizing sum. -/
theorem centered_mixingV_provider (fMinus fPlus : ↥GreensCDRP.ckpz) :
    spatialCenterHeight 0 (mixingV fMinus fPlus) =
      weightedV (centeredMixingWeight fMinus fPlus)
        (spatialCenterHeight 0 fMinus) (spatialCenterHeight 0 fPlus) := by
  ext x
  simp only [spatialCenterHeight, mixingV, weightedV, centeredMixingWeight,
    spatialCenter, GreensCDRP.logCICM, zero_add]
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  simp only [Real.exp_sub]
  have hsum :
      Real.exp (fMinus.1 0) + Real.exp (fPlus.1 0) ≠ 0 := by
    positivity
  have hmid :
      1 / 2 * Real.exp (fMinus.1 0) +
        (1 - 1 / 2) * Real.exp (fPlus.1 0) ≠ 0 := by
    positivity
  have hweight :
      1 + Real.exp (fPlus.1 0) / Real.exp (fMinus.1 0) ≠ 0 := by
    positivity
  field_simp [Real.exp_ne_zero, hsum, hmid, hweight]; ring

end PathLaws.KS
