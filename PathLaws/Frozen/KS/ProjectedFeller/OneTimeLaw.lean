module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Frozen.KS.ProjectedFeller.RegularSampleLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Provider.KS.ProjectedFeller.ProcessMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The law of the projected process at a fixed time, Proposition 2.1 (`prop:projected-feller`),
and `prop:spatially-homog-convergence`. The initial law is independent of the Green sample. -/
noncomputable def oneTimeLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (ν : ProbabilityMeasure (HeightTuple N)) (t : ℝ≥0) :
    ProbabilityMeasure (State g) :=
  have := (process_measurable_provider D g hD hg P Z hZ.1 hgc).comp
    (measurable_const.prodMk (g := id) measurable_id : Measurable (fun p => (t, p)))
  ProbabilityMeasure.map (⟨(ν : Measure _).prod (regularSampleLaw P Z W hW hZ : Measure _), inferInstance⟩ :
    ProbabilityMeasure (HeightTuple N × physicalSamples P Z)) (process D g hD hg P Z t)

end ProjectedFeller
end PathLaws.KS
end
