module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The state space `E_g = g⁻¹(0)` of the projected process in Proposition 2.1
(`prop:projected-feller`), with KS-E7 and the author's equivariance ruling for KS-E8. -/
abbrev State {N : ℕ} (g : HeightTuple N → Fin N → ℝ) := {f // g f = 0}

end ProjectedFeller
end PathLaws.KS
end
