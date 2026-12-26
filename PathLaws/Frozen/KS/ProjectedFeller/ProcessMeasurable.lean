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
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.ProcessMeasurable

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The joint time, start and sample measurability used in Proposition 2.1(i)
(`prop:projected-feller`). -/
theorem process_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (hZ : Measurable Z) (hgc : Continuous g) :
    Measurable (fun p : ℝ≥0 × (HeightTuple N × physicalSamples P Z) =>
      process D g hD hg P Z p.1 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.process_measurable_provider D g hD hg P Z hZ hgc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
