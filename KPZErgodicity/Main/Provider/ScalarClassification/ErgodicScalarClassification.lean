module

public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarClassificationCore
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimit
public import KPZErgodicity.Main.ScalarClassification.StationarySliceLift
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- The ergodic scalar quotient laws are classified by their slopes (`thm:unique.ii`). -/
theorem ergodic_scalar_classification_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν = Measure.dirac cemeteryClass ∨
          (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
            (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
            ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
              am = ap ∧ ν = brownianClassLaw Q am)) := by
  exact ergodic_scalar_classification_provider_of_deps.{1, 1}
    stationary_quotient_lift_continuous
    stationary_scalar_extension_ratio_weak_limit_provider
    stationary_extension_properties_provider
    busemann_anchored_spatial_growth_provider M Q hQ

end KPZErgodicity

end
