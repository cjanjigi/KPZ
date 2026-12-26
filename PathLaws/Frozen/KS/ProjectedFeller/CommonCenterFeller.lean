-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterKernel
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.CommonCenterFeller

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common-center semigroup on `{f : 𝒞_KPZ² | f₋(0)+f₊(0)=0}`
is Markov and Feller in the proof of `prop:noVshaped`, following
`eq:hunderlinesconverging`.
KS-E28 centers both coordinates by the average of their values at zero.
Proof outline: averaging the two evaluations intertwines diagonal shifts.
Apply Proposition 2.1 (`prop:projected-feller`) with that subspace and retain the height difference
at zero. -/
theorem commonCenter_feller
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    let K := commonCenterKernel P Z W hW hZ
    ∃ hK : IsMarkovKernel K, timeSlice K 0 = Kernel.id ∧
      (∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s)) ∧
      @IsFeller _ _ _ _ K hK :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.commonCenter_feller_provider P Z W hW hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
