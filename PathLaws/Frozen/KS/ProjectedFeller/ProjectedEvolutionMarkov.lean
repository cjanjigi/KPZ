-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectState
public import PathLaws.Frozen.KS.ProjectedFeller.RegularSampleLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.IsProjectedMarkovProcess
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.ProjectedEvolutionMarkov

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- An independent start and a shared Green sample give a Markov process on `E_g`,
`prop:projected-feller`, with KS-E7 and KS-E9.
Proof outline: use the product probability instance, `kernel_probability`, and the
fixed-time restriction of `process_measurable`. Factor out the constant shifts at the time cut.
Projection cancels the shifts, and future-slab independence gives the transition on every past
event. -/
theorem projectedEvolution_markov
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (μ : ProbabilityMeasure (HeightTuple N)) :
    let M := (μ : Measure (HeightTuple N)).prod (regularSampleLaw P Z W hW hZ : Measure _)
    (∀ p, process D g hD hg P Z 0 p = projectState D g hD hg p.1) ∧
      IsProjectedMarkovProcess D g hD hg P Z M (kernel D g hD hg P Z W hW hZ hgc) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.projectedEvolution_markov_provider D g hD hg P Z W hW hZ hgc μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
