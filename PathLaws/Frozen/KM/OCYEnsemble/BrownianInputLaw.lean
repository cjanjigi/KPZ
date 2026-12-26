module

public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

noncomputable def brownianInputLaw (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Measure (InputPaths N) := Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ))

end PathLaws.Polymer.OCY

end
