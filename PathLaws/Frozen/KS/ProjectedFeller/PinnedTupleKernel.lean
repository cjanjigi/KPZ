module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateKernel
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateStateEquiv
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The coordinatewise kernel on the pinned tuple carrier of `eq:pidef`. -/
noncomputable def pinnedTupleKernel
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    Kernel (ℝ≥0 × (Fin N → KPZErgodicity.HeightState)) (Fin N → KPZErgodicity.HeightState) :=
  ((coordinateKernel P Z W hW hZ).comap
    (fun p => (p.1, coordinateStateEquiv.symm p.2))
    (measurable_fst.prodMk (coordinateStateEquiv.symm.measurable.comp measurable_snd))).map
      coordinateStateEquiv

end ProjectedFeller
end PathLaws.KS
end
