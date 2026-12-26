module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The diagonal subspace of shifts associated to `J` in
`eq:hunderlinesconverging`, with KS-E28. -/
def diagonalConstants : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {c | c 0 = c 1}
  zero_mem' := rfl
  add_mem' hc hd := congrArg₂ (· + ·) hc hd
  smul_mem' a _ hc := congrArg (a * ·) hc

end ProjectedFeller
end PathLaws.KS
end
