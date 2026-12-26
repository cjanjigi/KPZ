module

public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedMixture
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
public import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedLawProperties
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericRatioMartingaleConvergence
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericRatioExpectation
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedMixtureBoundsCore
public import HermiteSobolev.Space.DualBorel
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

/-- The signed speed-mixture bounds `lm:bb555`, assembled from the speed-law,
ratio-convergence, ratio-expectation, and Green-marginal providers. -/
theorem generic_speed_mixture_bounds_provider
    (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann Pnoise.1 W Z B)
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ F : CountableGreenReadout → SignedCocycle,
      @Measurable _ _ inferInstance signedCocycleSigma F ∧
      (∀ ω, B ω = F (countableGreenReadout (Z ω))) ∧
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          (∀ (t x y : ℝ), x < y → ∀ sig : BusemannSign,
            Measurable (busemannMixtureWeight (genericBusemannReadout F γ) sig t x y)) ∧
          (∀ (t x y : ℝ), x < y →
            genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y ≤
              ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
            ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
              genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .plus x y) ∧
          ∀ (t x y : ℝ), x < y →
            Integrable (fun lam => Real.exp
              (genericBusemannReadout F γ lam .minus ((t,x),(t,y))))
              (genericSpeedLaw t (Q t x)) ∧
            genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y < ⊤ := by
  exact generic_speed_mixture_bounds_provider_of_deps
    generic_speed_law_properties_provider
    generic_ratio_martingale_convergence_provider
    generic_ratio_expectation_provider
    stationary_extension_green_marginal
    ι Pnoise W hW hrecall Z hZ B hB M P hP ν hν

end KPZErgodicity

end
