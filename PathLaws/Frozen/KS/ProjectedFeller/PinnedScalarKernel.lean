module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateKernel
public import PathLaws.Frozen.KS.ProjectedFeller.ScalarStateHomeomorph
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The pinned scalar kernel in `enu:convtomixture`. -/
noncomputable def pinnedScalarKernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    Kernel (ℝ≥0 × KPZErgodicity.HeightState) KPZErgodicity.HeightState :=
  let e := scalarStateHomeomorph.toMeasurableEquiv
  ((coordinateKernel P Z W hW hZ).comap (fun p => (p.1, e.symm p.2))
    (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))).map e

end ProjectedFeller
end PathLaws.KS
end
