module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericGreen
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericCocycle
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTime
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericRatioExpectation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

set_option linter.unusedVariables false in
/-- The Q132 premise `generic_ratio_expectation_provider` is supplied by
`KM-PROVE-MAIN-RATIO-EXPECTATION`; M7800's finite-time equality follows by
specializing it with the same ratio-time witness at both endpoints. -/
theorem generic_ratio_expectation_same_time_provider_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_generic_ratio_expectation_provider :
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ (s x t y : ℝ) (r : GenericRatioTime γ t s x),
            Integrable (genericRatioMartingale γ t y s x r) (Q s x).toMeasure ∧
            (∫ X, genericRatioMartingale γ t y s x r X ∂(Q s x).toMeasure) =
              Real.exp (genericCocycle γ s x t y)) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x : ℝ) (r : GenericRatioTime γ t t 0),
          Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
          (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
            Real.exp (genericCocycle γ t 0 t x) := by
  -- Keep the full-measure environment and its Green positivity conclusion.
  obtain ⟨E, hE_meas, hE_mass, hE⟩ := h_generic_ratio_expectation_provider
  refine ⟨E, hE_meas, hE_mass, ?_⟩
  intro γ hγ
  obtain ⟨hGreen, hRatio⟩ := hE γ hγ
  refine ⟨hGreen, ?_⟩
  intro Q hQ t x r
  -- Specialize Q132 to `(s,x)=(t,0)` and numerator `(t,x)`.
  exact hRatio Q hQ t 0 t x r

/-- M7800: specialize the Q132 expected-ratio identity at equal times. -/
theorem generic_ratio_expectation_same_time_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x : ℝ) (r : GenericRatioTime γ t t 0),
          Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
          (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
            Real.exp (genericCocycle γ t 0 t x) := by
  exact generic_ratio_expectation_same_time_provider_of_deps M P hP ν hν
    (generic_ratio_expectation_provider M P hP ν hν)

end KPZErgodicity
