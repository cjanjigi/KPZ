module

public import KPZErgodicity.Main.StationaryPolymerDeviations.InfiniteSide
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedLawProperties
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedEssentialEndpoints
public import KPZErgodicity.Main.Provider.UnboundedSpeedSupport.GenericSpatialIncrementDivergesOfUnboundedSpeedSupport

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The stationary polymer deviation bounds of `Qb-LDP3`, from the infinite side
core estimate and its five stationary extension, speed, and support dependencies
(source: `generic_polymer_deviations_infinite_side`, KM-PROVE-MAIN-PROOFS). -/
theorem generic_polymer_deviations_infinite_side
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
            (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
              genericDeviationLimsup Q mu 0 = ⊥)) := by
  exact generic_polymer_deviations_infinite_side_of_deps
    M P hP ν hν
    stationary_extension_properties_provider stationary_extension_green_marginal
    generic_speed_law_properties_provider generic_speed_essential_endpoints_provider
    generic_spatial_increment_diverges_of_unbounded_speed_support_provider

end KPZErgodicity

end
