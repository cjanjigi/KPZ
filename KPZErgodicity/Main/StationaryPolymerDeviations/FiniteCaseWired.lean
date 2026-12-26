module

public import KPZErgodicity.Main.StationaryPolymerDeviations.FiniteCase
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

/-- The finite opposite-slope stationary polymer deviation bound in `Qb-LDP1`,
from the core estimate and the stationary extension properties and Green marginal. -/
theorem generic_polymer_deviations_finite_opposite
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          (∀ lam : ℝ, 0 < lam → lamPlus = (lam : EReal) →
            lamMinus = ((-lam : ℝ) : EReal) →
              (∀ mu nu : ℝ, -lam < mu → mu < nu → nu < lam →
                genericDeviationLimsup Q mu nu < 0) ∧
              (∀ nuPrime nu muPrime mu : ℝ, lam < nu → nu < nuPrime →
                muPrime < mu → mu < -lam →
                  genericDeviationLimsup Q muPrime mu < 0 ∧
                  genericDeviationLimsup Q nu nuPrime < 0)) := by
  exact generic_polymer_deviations_finite_opposite_of_deps
    stationary_extension_properties_provider stationary_extension_green_marginal
    M P hP ν hν

end KPZErgodicity

end
