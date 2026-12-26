-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.OccupationLaw
public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import Mathlib.Probability.Kernel.Invariance
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.OccupationLimitInvariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Krylov–Bogoliubov occupation-limit invariance, as used in
`eq:hunderlinesconverging` and Theorem 1.6(ii), `enu:convtomixture`.
Proof outline: a fixed lag shifts the uniform time average by the semigroup law.
For a bounded continuous test the two end intervals contribute at most twice
the lag times the bound divided by the averaging length. Use Feller continuity
to pass to the weak limit and identify the measures by bounded continuous tests. -/
theorem occupation_limit_invariant
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (hzero : timeSlice K 0 = Kernel.id)
    (hcomp : ∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s))
    (hFeller : IsFeller K) (ν : ProbabilityMeasure E) (T : ℕ → Ioi (0 : ℝ))
    (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure E) (hlim : Tendsto (fun n => occupationLaw K ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure K μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.occupation_limit_invariant_provider K hzero hcomp hFeller ν T hT μ hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
