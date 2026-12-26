module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenter
public import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.DiagonalConstants
public import PathLaws.Provider.KS.ProjectedFeller.CommonCenterContinuous
public import PathLaws.Provider.KS.ProjectedFeller.CommonCenterEquivariant
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common-centered law at `U_T` in `eq:hunderlinesconverging`, with KS-E28. -/
noncomputable def commonCenterRandomTimeLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) (ν : ProbabilityMeasure (HeightTuple 2))
    (T : Ioi (0 : ℝ)) : ProbabilityMeasure (State commonCenter) :=
  randomTimeLaw diagonalConstants commonCenter (fun _ => rfl)
    commonCenter_equivariant_provider P Z W hW hZ commonCenter_continuous_provider ν T

end ProjectedFeller
end PathLaws.KS
end
