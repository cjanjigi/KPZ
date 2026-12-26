module

public import KPZErgodicity.Main.StationaryPolymerDeviations.FiniteCaseWired
public import KPZErgodicity.Main.StationaryPolymerDeviations.OneInfiniteCaseWired
public import KPZErgodicity.Main.StationaryPolymerDeviations.InfiniteSideWired
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

set_option linter.unusedVariables false in
/-- The common full-measure event for `Qb-LDP`, assembled from
`generic_polymer_deviations_finite_opposite` (`KM-PROVE-MAIN-DEVIATIONS-FINITE`,
Qb-LDP1), `generic_polymer_deviations_finite_side`
(`KM-PROVE-MAIN-DEVIATIONS-ONE-INFINITE`, Qb-LDP2), and
`generic_polymer_deviations_infinite_side`
(`KM-PROVE-MAIN-DEVIATIONS-INFINITE-SIDE`, Qb-LDP3). This theorem proves
the event intersection and keeps the same polymer and slopes in all three
conclusions. -/
theorem generic_polymer_deviations_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_generic_polymer_deviations_finite_opposite :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma)
        (hν : AppendixCExtension.IsExtension M P ν),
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
                    genericDeviationLimsup Q nu nuPrime < 0)))
    (h_generic_polymer_deviations_finite_side :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma)
        (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
            ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
                ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
              (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
                ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)))
    (h_generic_polymer_deviations_infinite_side :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma)
        (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
            ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
              (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
                genericDeviationLimsup Q mu 0 = ⊥))) :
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
                  genericDeviationLimsup Q nu nuPrime < 0)) ∧
          ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
              ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
            (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
              ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) ∧
          ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
            (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
              genericDeviationLimsup Q mu 0 = ⊥)) := by
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨A, hA, hA1, hAprop⟩ :=
    h_generic_polymer_deviations_finite_opposite M P hP ν hν
  obtain ⟨B, hB, hB1, hBprop⟩ :=
    h_generic_polymer_deviations_finite_side M P hP ν hν
  obtain ⟨C, hC, hC1, hCprop⟩ :=
    h_generic_polymer_deviations_infinite_side M P hP ν hν
  -- Intersect the three full-measure events once, before fixing the shared data.
  refine ⟨A ∩ B ∩ C, (hA.inter hB).inter hC, ?_, ?_⟩
  · rw [measure_inter_conull (by
      rw [measure_compl hC (measure_ne_top ν C), measure_univ, hC1, tsub_self]),
      measure_inter_conull (by
        rw [measure_compl hB (measure_ne_top ν B), measure_univ, hB1, tsub_self]), hA1]
  · intro γ hγ Q hQ lamMinus lamPlus hslopes
    have hfinite := hAprop γ hγ.1.1 Q hQ lamMinus lamPlus hslopes
    have hone := hBprop γ hγ.1.2 Q hQ lamMinus lamPlus hslopes
    have hinfinite := hCprop γ hγ.2 Q hQ lamMinus lamPlus hslopes
    exact ⟨hfinite, hone, hinfinite⟩

/-- The common full-measure event for the stationary polymer deviation bounds, `Qb-LDP`. -/
theorem generic_polymer_deviations_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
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
                  genericDeviationLimsup Q nu nuPrime < 0)) ∧

          ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
              ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
            (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
              ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) ∧

          ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
            (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
              genericDeviationLimsup Q mu 0 = ⊥)) := by
  exact generic_polymer_deviations_provider_of_deps M P hP ν hν
    generic_polymer_deviations_finite_opposite generic_polymer_deviations_finite_side
    generic_polymer_deviations_infinite_side

end KPZErgodicity

end
