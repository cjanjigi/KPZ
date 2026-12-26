module

public import KPZErgodicity.Main.GenericSpeed.TailBusemannThresholds
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedCutoffInequality
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedCutoffProbabilityLimit
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedEventsTailMeasurable
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericRatioMartingaleConvergence
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerTailHarmonic
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-- The four fixed-slope tail comparisons and their spatial reflections from `fofofo` and `b<bla`. -/
theorem generic_speed_tail_busemann_bounds
    (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann Pnoise.1 W Z B)
    (F : CountableGreenReadout → SignedCocycle)
    (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
    (hread : ∀ ω, B ω = F (countableGreenReadout (Z ω)))
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (lam : ℝ) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
      ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t x : ℝ,
          let a := Real.exp (genericBusemannReadout F γ lam .minus ((t,0),(t,x)))
          let b := Real.exp (genericCocycle γ t 0 t x)
          let lower := fun y : ℝ =>
            (genericWholeLaw t (Q t y)).toMeasure.real (genericLowerSpeedEvent lam)
          let upper := fun y : ℝ =>
            (genericWholeLaw t (Q t y)).toMeasure.real (genericUpperSpeedEvent lam)
          (x < 0 → a * lower 0 ≤ b ∧ b * upper x ≤ a * upper 0) ∧
          (0 < x → a * upper 0 ≤ b ∧ b * lower x ≤ a * lower 0) := by
  exact generic_speed_tail_busemann_bounds_of_deps
    generic_speed_cutoff_inequality_provider
    generic_speed_cutoff_probability_limit_provider
    generic_ratio_martingale_convergence_provider
    generic_polymer_tail_harmonic_provider
    stationary_extension_green_marginal
    generic_speed_events_tail_measurable_provider
    stationary_extension_properties_provider
    ι Pnoise W hW hrecall Z hZ B hB F hF hread M P hP ν hν lam

end KPZErgodicity

end
