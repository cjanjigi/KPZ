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
public import PathLaws.Frozen.KS.ProjectedFeller.OneTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import Mathlib.Probability.Kernel.Invariance
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.ProjectedPointwiseLimitInvariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The forward weak limit of the projected one-time laws is invariant, as used for
`prop:spatially-homog-convergence`.
Proof outline: fix a lag and use the semigroup identity to shift time on the left
and evolve a bounded continuous test on the right. The Feller property passes the
right-hand integral to the weak limit. The finite time shift preserves the limit. -/
theorem projected_pointwise_limit_invariant
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g)
    (f : HeightTuple N) (μ : ProbabilityMeasure (State g))
    (hlim : Tendsto (oneTimeLaw D g hD hg P Z W hW hZ hgc ⟨Measure.dirac f, inferInstance⟩)
      atTop (𝓝 μ)) :
    IsInvariantMeasure (kernel D g hD hg P Z W hW hZ hgc) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.projected_pointwise_limit_invariant_provider D g hD hg P Z W hW hZ hgc f μ hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
