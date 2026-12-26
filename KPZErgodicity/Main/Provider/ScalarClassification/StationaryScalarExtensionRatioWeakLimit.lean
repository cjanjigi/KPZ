module

public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimitCore
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimit
public import KPZErgodicity.Main.ScalarClassification.StationarySliceLift
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- The scalar restart ratios converge weakly on compact endpoint windows (`bb409`). -/
theorem stationary_scalar_extension_ratio_weak_limit_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.green = Z ∧
      ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ∃ μ : Measure AppendixCExtension.State, IsProbabilityMeasure μ ∧
          Measure.map continuousStateClass μ = ν ∧
          AppendixCExtension.is_ergodic_initial M μ ∧
          ∃ η : Measure AppendixCExtension.Gamma, AppendixCExtension.IsExtension M μ η ∧
          (∀ r : ℝ, Measure.map (fun γ => (genericCutProfile γ r, genericFutureGreen γ r)) η =
            (Measure.map stateContinuousProfile μ).prod
              (Measure.map (fun ω => tupleFutureGreen (M.green ω) r) M.probability)) ∧
          ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ m : ℝ, 0 < m →
                ∃ L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                  (L : Measure C(ScalarRatioWindow m, ℝ)) =
                    @Measure.map _ _ (HermiteSobolev.completedSigma P.1) inferInstance
                      (fun ω => busemannRatioWindow (B ω) lam m)
                      (HermiteSobolev.completedMeasure P.1) ∧
                  ∃ R : ScalarRatioRestart m → AppendixCExtension.Gamma →
                    C(ScalarRatioWindow m, ℝ),
                    (∀ r, AEMeasurable (R r) η ∧
                      ∀ᵐ γ ∂η, is_generic_ratio_window γ r.1 m (R r γ)) ∧
                    ∃ laws : ScalarRatioRestart m → ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                      (∀ r, (laws r : Measure C(ScalarRatioWindow m, ℝ)) = Measure.map (R r) η) ∧
                      Tendsto laws (Filter.comap Subtype.val atBot) (𝓝 L)) := by

  exact stationary_scalar_extension_ratio_weak_limit_provider_of_deps.{1, 1}
    stationary_scalar_static_ratio_limit_provider stationary_quotient_lift_continuous
    stationary_extension_properties_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
