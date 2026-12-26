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
public import PathLaws.Frozen.KS.ProjectedFeller.SlabTransitionLaw
public import PathLaws.Frozen.KS.ProjectedFeller.ForwardTransitionLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelIsMarkov

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Proposition 2.1(i), `prop:projected-feller`, with KS-E7 and KS-E9.
The projected kernel is Markov, and the transition across a time slab has the law
at its elapsed time when the tuple starts in `E_g`.
Proof outline: the sample event has full measure by physical evolution existence.
Translation invariance of the white noise and the Green law identifies a slab's
transition with the time-zero formula. -/
theorem projectedKernel_isMarkov
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    IsMarkovKernel (kernel D g hD hg P Z W hW hZ hgc) ∧
      ∀ (s t : ℝ) (hst : s ≤ t) (f : State g),
        slabTransitionLaw D g hD hg P Z W hW hZ hgc ⟨(s, t), hst⟩ f =
          forwardTransitionLaw D g hD hg P Z W hW hZ hgc ⟨t - s, sub_nonneg.mpr hst⟩ f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.projectedKernel_isMarkov_provider D g hD hg P Z W hW hZ hgc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
