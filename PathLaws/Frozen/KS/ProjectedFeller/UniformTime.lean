module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The law of the independent time U_T, Theorem 1.6(ii) (`enu:convtomixture`). -/
noncomputable def uniformTime (T : Ioi (0 : ℝ)) : ProbabilityMeasure ℝ := by
  refine ⟨ProbabilityTheory.cond volume (Icc 0 T.1), ?_⟩
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, sub_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr T.2)
  · simp [Real.volume_Icc]

end ProjectedFeller
end PathLaws.KS
end
