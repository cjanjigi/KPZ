module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The zero fiber is homeomorphic to the pinned tuples of `eq:pidef`. -/
noncomputable def coordinateStateHomeomorph
    {N : ℕ} :
    State (coordinateCenter (N := N)) ≃ₜ (Fin N → KPZErgodicity.HeightState) where
  toFun f i := ⟨f.1 i, congrFun f.2 i⟩
  invFun f := ⟨fun i => (f i).1, funext fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

end ProjectedFeller
end PathLaws.KS
end
