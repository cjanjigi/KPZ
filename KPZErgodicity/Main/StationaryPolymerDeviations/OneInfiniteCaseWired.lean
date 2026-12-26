module

public import KPZErgodicity.Main.StationaryPolymerDeviations.OneInfiniteCase

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The stationary polymer deviation bound of `Qb-LDP2` (source: theorem
`generic_polymer_deviations_finite_side` in the approved main-proofs interface). -/
theorem generic_polymer_deviations_finite_side
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
              ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
            (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
              ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) := by
  exact generic_polymer_deviations_finite_side_of_deps
    stationary_extension_properties_provider stationary_extension_green_marginal M P hP ν hν

end KPZErgodicity

end
