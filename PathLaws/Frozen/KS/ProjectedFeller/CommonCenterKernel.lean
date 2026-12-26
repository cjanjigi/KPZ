module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenter
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.DiagonalConstants
public import PathLaws.Provider.KS.ProjectedFeller.CommonCenterContinuous
public import PathLaws.Provider.KS.ProjectedFeller.CommonCenterEquivariant
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common-center transition kernel for `eq:hunderlinesconverging`, with the corrected center in
KS-E28. -/
noncomputable def commonCenterKernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    Kernel (ℝ≥0 × State commonCenter) (State commonCenter) :=
  kernel diagonalConstants commonCenter (fun _ => rfl)
    commonCenter_equivariant_provider
    P Z W hW hZ commonCenter_continuous_provider

end ProjectedFeller
end PathLaws.KS
end
