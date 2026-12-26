module

public import KPZHorizon.Frozen.SHE.InvariantLaw.IsSheTupleEvolution
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheTupleFunctionSigma
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.Probability.IdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

open KPZErgodicity

/-- The invariant density law in H `thm:SHE_Buse_unique`.
At each positive time a continuous realization of the normalized
Green evolution exists and has the initial density tuple's law. -/
-- ERRATUM KH-E34: evolve g directly and compare its law with g.
def she_tuple_invariant_law {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (β : PathLaws.Queues.PositiveTemperature)
    (g : Ω → Fin k → ℝ → AppendixC.PositiveReal) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ U : Ω → C(ℝ, Fin k → ℝ),
    (∀ᵐ ω ∂μ, is_she_tuple_evolution (Z ω) β (g ω) t (U ω)) ∧
      @IdentDistrib Ω Ω (ℝ → Fin k → ℝ) inferInstance inferInstance
        (sheTupleFunctionSigma k) (fun ω x i => U ω x i)
        (fun ω x i => (g ω i x : ℝ)) μ μ

end KPZHorizon

end
