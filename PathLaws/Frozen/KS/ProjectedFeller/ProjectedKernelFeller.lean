-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Provider.KS.ProjectedFeller.KernelProbability
public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelFeller

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Proposition 2.1(ii), `prop:projected-feller`.
The bounded continuous test `F` yields a bounded continuous `P_t^π F`
on the image state space (KS-E7, KS-E9).
Proof outline: apply the Green solution-map continuity in all coordinates of the
same regular sample. Constant shifts are jointly continuous by the compact-open
and Gaussian coordinates. Use bounded convergence with the uniform bound of `F`. -/
theorem projectedKernel_feller
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    @IsFeller _ _ _ _ (kernel D g hD hg P Z W hW hZ hgc)
      (kernel_probability_provider D g hD hg P Z W hW hZ hgc) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.projectedKernel_feller_provider D g hD hg P Z W hW hZ hgc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
