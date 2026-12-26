module

public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimitCore
public import KPZErgodicity.Main.ScalarClassification.StationarySliceLift
public import KPZErgodicity.Main.Provider.GenericSpeed.DeterministicExtendedSlopes
public import KPZErgodicity.Main.Provider.FiniteSlopes.StationarySlopesFinite
public import KPZErgodicity.Main.GenericSpeed.SpeedBetweenStationarySlopes
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimitFixedSlope
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUnique

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- The static ratio limit for stationary scalar laws, under the classification guard (bb407). -/
theorem stationary_scalar_static_ratio_limit_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
          (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ᵐ p : NullMeasurableSpace HermiteSobolev.HDual P.1 × AppendixD.RadonQuotient
                ∂(@Measure.prod (NullMeasurableSpace HermiteSobolev.HDual P.1)
                  AppendixD.RadonQuotient inferInstance inferInstance
                  (HermiteSobolev.completedMeasure P.1) ν),
                ∃ hlam : lam ∈ equalSignDomain (B p.1),
                  ∀ f : AppendixCExtension.Profile,
                    continuousStateClass (AppendixCExtension.normalize f) = p.2 →
                    is_line_busemann_limit (Z p.1) (B p.1) ⟨lam,hlam⟩
                      (AppendixC.stationaryDatum (positiveStaticProfile f))) := by
  exact stationary_scalar_static_ratio_limit_provider_of_deps.{1, 1, 1, 1, 1}
    stationary_quotient_lift_continuous deterministic_extended_slopes_provider
    stationary_slopes_finite_provider generic_speed_between_stationary_slopes
    static_busemann_limit_fixed_slope_provider generic_polymer_exists_unique_provider
    ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
