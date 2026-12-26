module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.PolymerLimits.HasBackwardSlope
public import KPZErgodicity.Frozen.Main.PolymerLimits.PointPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.LinePolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerRootLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.SignedPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerSpeed.HasBackwardPolymerSpeed
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerExistsUnique
public import KPZErgodicity.Main.Provider.PolymerLimits.BackwardPolymerThermodynamicLimits
public import KPZErgodicity.Main.Provider.PolymerLimits.BackwardPolymerContinuity
public import KPZErgodicity.Main.Provider.PolymerSpeed.BackwardPolymerSpeed

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

set_option linter.unusedVariables false in
/-- The common event in `lm:sem-pol` and `pi`, conditional on the exact results
`backward_polymer_exists_unique` (KM-PROVE-MAIN-BACKWARD-EXISTS),
`backward_polymer_thermodynamic_limits` (KM-PROVE-MAIN-BACKWARD-LIMITS),
`backward_polymer_continuity` (KM-PROVE-MAIN-BACKWARD-CONTINUITY), and
`backward_polymer_speed` (KM-PROVE-MAIN-BACKWARD-SPEED). -/
theorem semi_infinite_polymers_provider_of_deps
    (h_backward_polymer_exists_unique : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B),
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X)
    (h_backward_polymer_thermodynamic_limits : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B),
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q)
    (h_backward_polymer_continuity : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B),
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q)
    (h_backward_polymer_speed : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B),
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X) ∧
      (∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q := by
  -- Obtain the four simultaneous environment events.
  obtain ⟨E₁, hE₁, hE₁m, hE₁p⟩ := h_backward_polymer_exists_unique ι P W hW hrecall Z hZ B hB
  obtain ⟨E₂, hE₂, hE₂m, hE₂p⟩ := h_backward_polymer_thermodynamic_limits ι P W hW hrecall Z hZ B hB
  obtain ⟨E₃, hE₃, hE₃m, hE₃p⟩ := h_backward_polymer_continuity ι P W hW hrecall Z hZ B hB
  obtain ⟨E₄, hE₄, hE₄m, hE₄p⟩ := h_backward_polymer_speed ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Intersect them and retain the original laws in every clause.
  refine ⟨((E₁ ∩ E₂) ∩ E₃) ∩ E₄, ((hE₁.inter hE₂).inter hE₃).inter hE₄, ?_, ?_⟩
  · rw [measure_inter_conull (by rw [measure_compl hE₄ (measure_ne_top _ _), measure_univ, hE₄m, tsub_self]),
      measure_inter_conull (by rw [measure_compl hE₃ (measure_ne_top _ _), measure_univ, hE₃m, tsub_self]),
      measure_inter_conull (by rw [measure_compl hE₂ (measure_ne_top _ _), measure_univ, hE₂m, tsub_self]), hE₁m]
  · intro ω hω
    exact ⟨hE₁p ω hω.1.1.1, hE₂p ω hω.1.1.2, hE₄p ω hω.2,
      (hE₃p ω hω.1.2).1, (hE₃p ω hω.1.2).2⟩

/-- The common full probability event for semi-infinite polymers, from `pi`
(`KM-PROVE-MAIN-SEMI-INFINITE`). -/
theorem semi_infinite_polymers_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X) ∧
      (∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q := by
  exact semi_infinite_polymers_provider_of_deps
    backward_polymer_exists_unique_provider
    backward_polymer_thermodynamic_limits_provider
    backward_polymer_continuity_provider
    backward_polymer_speed_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
