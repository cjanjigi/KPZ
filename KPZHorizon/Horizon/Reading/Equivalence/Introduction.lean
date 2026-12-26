module

public import KPZHorizon.Horizon.Reading.Equivalence.Queues
public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Frozen.SHE.InvariantHeight.BusedriftInvariantHeightLaw
public import KPZHorizon.Frozen.DifferenceLaw.HorizonDifferenceFullLineLaw
public import KPZHorizon.Frozen.DifferenceLaw.HorizonDifferenceHalfLineLaw
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpsEveryEdge
public import KPZHorizon.Frozen.HighTemperatureLimit.HorizonHighTemperatureLimit
public import KPZHorizon.Frozen.HighTemperatureLimit.HorizonRescaledHighTemperatureLimit

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The reading formulas use the same domains, measures and witnesses.
Each application checks the complete statement against its corresponding export.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- Theorem 1.1. Transport the frozen result to the horizon notation. -/
theorem busedrift_invariant_height_law_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsSpaceTimeWhiteNoise P W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (k : ℕ) (hk : 0 < k)
    (lam : OrderedDrifts k) :
    ∃ S : KpzHeightEvolution Ω lam.1,
      (∀ t : ℝ≥0, Measurable
        (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IsHeightEvolution (Z ω) β F.1 t (S ω t F).1) ∧
      ∃ ν : ProbabilityMeasure (HeightSlopeState lam.1),
        IsStationary P lam.1 S ν ∧
        IsTimeErgodic P lam.1 S ν ∧
        (∀ ν' : ProbabilityMeasure (HeightSlopeState lam.1),
          IsStationary P lam.1 S ν' →
          IsTimeErgodic P lam.1 S ν' → ν' = ν) ∧
        IsHorizonMarginal β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν) ∧
        (∀ νY : Measure (Fin k → PinnedPath), IsBrownianInputLaw lam νY →
          ∃ F : (Fin k → PinnedPath) → HeightSlopeState lam.1, Measurable F ∧
            (∀ᵐ Y ∂νY, IsBrownianSimplexTuple β Y (F Y).1) ∧
            Measure.map F νY = (ν : Measure (HeightSlopeState lam.1))) ∧
        ∀ i : Fin k, IsDriftedBrownianMotion
          (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) := by
  -- The same trajectory measurability witness gives the forward law in both directions.
  obtain ⟨S, hm, he, ν, hs, herg, hu, hμ, hb⟩ :=
    KPZHorizon.busedrift_invariant_height_law P W hW Z hZ β k hk lam
  exact ⟨S, hm, he, ν, hs, herg, hu, (marginal_eq _ _ _).mpr hμ, hb⟩

/-- Theorem 1.2. Transport the frozen result to the horizon notation. -/
theorem horizon_difference_full_line_law_reading (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : IsHorizonLaw β P)
    (lam : OrderedDrifts 2) {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ A : Ω → PositiveTailIntegralPath,
      AEMeasurable A Q ∧
      (∀ᵐ ω ∂Q, IsDifferenceTailIntegral β (differenceDrift lam) (B ω) (A ω)) ∧
      IdentDistrib (horizonDifference lam) (fun ω => differenceLogRatio β (A ω)) P Q := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hP
  exact KPZHorizon.horizon_difference_full_line_law β P hP lam Q B hB

/-- Theorem 1.2. Transport the frozen result to the horizon notation. -/
theorem horizon_difference_half_line_law_reading (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : IsHorizonLaw β P)
    (lam : OrderedDrifts 2) {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ (X : Ω → {x : ℝ // 0 < x}) (Y : Ω → NonnegativeHalfIntegralPath),
      HasLaw (fun ω => (X ω).1)
        (gammaMeasure (differenceDrift lam * β.1⁻¹) (β.1 ^ 2)⁻¹) Q ∧
      AEMeasurable Y Q ∧
      IndepFun (fun ω => (X ω).1) (fun ω => (Y ω).1) Q ∧
      (∀ᵐ ω ∂Q, IsDifferenceHalfIntegral β (differenceDrift lam) (B ω) (Y ω)) ∧
      IdentDistrib (horizonHalfDifference lam)
        (fun ω => differenceGammaProfile β (X ω) (Y ω)) P Q := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hP
  exact KPZHorizon.horizon_difference_half_line_law β P hP lam Q B hB

/-- Theorem 1.3. Transport the frozen result to the horizon notation. -/
theorem horizon_jumps_every_edge_reading (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : IsHorizonLaw β P) :
    ∃ E : Set HorizonPath, MeasurableSet E ∧ P E = 1 ∧
      ∀ F ∈ E, F ∈ horizonJumpEvent := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hP
  exact KPZHorizon.horizon_jumps_every_edge β P hP

/-- Theorem 1.5(i). Transport the frozen result to the horizon notation. -/
theorem horizon_high_temperature_limit_reading {k : ℕ} (lam : OrderedDrifts k)
    (μ : PositiveTemperature → Measure HorizonPath)
    (hμ : ∀ γ : PositiveTemperature, IsHorizonLaw γ (μ γ))
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ γ, (hμ γ).1⟩ : ProbabilityMeasure HorizonPath)
        (horizonTemperatureProfiles lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_high_temperature_limit lam μ hμ W hW

/-- Theorem 1.5(ii). Transport the frozen result to the horizon notation. -/
theorem horizon_rescaled_high_temperature_limit_reading (β : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ, hμ.1⟩ : ProbabilityMeasure HorizonPath)
        (horizonRescaledProfiles γ α lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_rescaled_high_temperature_limit β α lam μ hμ W hW

end

end KPZHorizon.Horizon.Reading.Transfer
