module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Provider.KS.ProjectedFeller.CoordinateCenterContinuous
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The coordinatewise `π₀` transition kernel from `eq:pidef`
and `prop:projected-feller`. -/
noncomputable def coordinateKernel
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    Kernel (ℝ≥0 × State (coordinateCenter (N := N))) (State (coordinateCenter (N := N))) :=
  kernel ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl) P Z W hW hZ
    coordinateCenter_continuous_provider

end ProjectedFeller
end PathLaws.KS
end
