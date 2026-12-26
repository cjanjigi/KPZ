module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolution
public import PathLaws.Provider.KS.ProjectedFeller.ProjectedEvolutionMeasurable
public import PathLaws.Frozen.KS.ProjectedFeller.RegularSampleLaw
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The shared-slab transition law in `prop:projected-feller`. -/
noncomputable def slabTransitionLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (st : {st : ℝ × ℝ // st.1 ≤ st.2})
    (f : State g) : Measure (State g) :=
  have : Measurable (fun ω => projectedEvolution D g hD hg P Z ω st f.1) :=
    (projectedEvolution_measurable_provider D g hD hg P Z hZ.1 hgc).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ω => ((f.1, st), ω)))
  (regularSampleLaw P Z W hW hZ : Measure _).map
    (fun ω => projectedEvolution D g hD hg P Z ω st f.1)

end ProjectedFeller
end PathLaws.KS
end
