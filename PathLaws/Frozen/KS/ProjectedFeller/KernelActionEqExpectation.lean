-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Provider.KS.ProjectedFeller.KernelProbability
public import PathLaws.Frozen.KS.ProjectedFeller.KernelAction
import PathLaws.Provider.KS.ProjectedFeller.KernelActionEqExpectation

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The kernel test and the shared-noise expectation in Proposition 2.1(ii)
(`prop:projected-feller`) agree by integration against the transition pushforward. -/
theorem kernelAction_eq_expectation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (t : ℝ≥0) (F : State g →ᵇ ℝ) (f : State g) :
    let Q := (regularSampleLaw P Z W hW hZ : Measure _)
    let X := fun ω : physicalSamples P Z => process D g hD hg P Z t (f.1, ω)
    Integrable (F ∘ X) Q ∧
      @kernelAction _ _ _ _ (kernel D g hD hg P Z W hW hZ hgc)
        (kernel_probability_provider D g hD hg P Z W hW hZ hgc) t F f = ∫ ω, F (X ω) ∂Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.kernelAction_eq_expectation_provider D g hD hg P Z W hW hZ hgc t F f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
