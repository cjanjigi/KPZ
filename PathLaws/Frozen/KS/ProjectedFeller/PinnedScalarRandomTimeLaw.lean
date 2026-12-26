module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter
public import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLaw
public import PathLaws.Provider.KS.ProjectedFeller.CoordinateCenterContinuous
public import PathLaws.Frozen.KS.ProjectedFeller.ScalarStateHomeomorph
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The pinned scalar law at `U_T` in `enu:convtomixture`. -/
noncomputable def pinnedScalarRandomTimeLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) (ν : ProbabilityMeasure (HeightTuple 1))
    (T : Ioi (0 : ℝ)) : ProbabilityMeasure KPZErgodicity.HeightState :=
  (randomTimeLaw ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl)
    P Z W hW hZ coordinateCenter_continuous_provider ν T).map scalarStateHomeomorph

end ProjectedFeller
end PathLaws.KS
end
