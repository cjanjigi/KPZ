-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.OneTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Provider.KS.ProjectedFeller.KernelProbability
public import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.OccupationLaw
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.RandomTimeLawEqOccupationLaw

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The independent uniform observation has the occupation law in the proof
of `eq:hunderlinesconverging` and Theorem 1.6(ii) (`enu:convtomixture`).
Condition on the observation time and use the projected transition from time zero. -/
theorem randomTimeLaw_eq_occupationLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (ν : ProbabilityMeasure (HeightTuple N)) (T : Ioi (0 : ℝ)) :
    randomTimeLaw D g hD hg P Z W hW hZ hgc ν T =
      @occupationLaw _ _ (kernel D g hD hg P Z W hW hZ hgc)
        (kernel_probability_provider D g hD hg P Z W hW hZ hgc)
        (oneTimeLaw D g hD hg P Z W hW hZ hgc ν 0) T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.randomTimeLaw_eq_occupationLaw_provider D g hD hg P Z W hW hZ hgc ν T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
