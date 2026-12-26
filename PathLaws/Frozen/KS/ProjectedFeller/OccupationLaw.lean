module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.UniformTime
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The law averaged against the independent uniform time U_T in the
Krylov–Bogoliubov steps of Proposition 4.3 (`eq:hunderlinesconverging`) and Theorem 1.6(ii)
(`enu:convtomixture`). -/
noncomputable def occupationLaw {E : Type*} [MeasurableSpace E]
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K]
    (ν : ProbabilityMeasure E) (T : Ioi (0 : ℝ)) : ProbabilityMeasure E := by
  let times := (uniformTime T).map Real.toNNReal
  refine ⟨((times : Measure ℝ≥0).prod (ν : Measure E)).bind K, ⟨?_⟩⟩
  rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
  simp

end ProjectedFeller
end PathLaws.KS
end
