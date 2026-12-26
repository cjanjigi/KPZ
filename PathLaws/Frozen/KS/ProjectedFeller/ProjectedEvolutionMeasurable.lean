-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolution
public import GreensCDRP.Analysis.HeatMeasurable
public import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
public import GreensCDRP.Topology.Provider.CKPZTopologyEq
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.ProjectedEvolutionMeasurable

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The shared-driver transition is jointly measurable in time, initial height and
the Green sample, Proposition 2.1, `prop:projected-feller`, with KS-E9.
Proof outline: at each spatial evaluation use the measurable Green integrand and
integration in the source coordinate. Recover Borel measurability of the profile by
the injective compact-open readout, then apply the continuous projection coordinatewise. -/
theorem projectedEvolution_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (hZ : Measurable Z) (hgc : Continuous g) :
    Measurable (fun p : (HeightTuple N × {st : ℝ × ℝ // st.1 ≤ st.2}) × physicalSamples P Z =>
      projectedEvolution D g hD hg P Z p.2 p.1.2 p.1.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.projectedEvolution_measurable_provider D g hD hg P Z hZ hgc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
