module

public import KPZHorizon.Horizon.Reading.Definitions.Horizon
public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Horizon.Reading.Equivalence.Introduction
public import KPZHorizon.Horizon.Reading.Equivalence.Signs

/-! # Stationarity, profile differences, jumps and the two high-temperature limits

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§1. β is inverse temperature. Brownian diffusivity is variance per unit distance.
The high-temperature limits use γ ↓ 0 in the compact-open topology.

| Source | Lean |
| --- | --- |
| Theorem 1.1 | exists_unique_invariant_height_law |
| Theorem 1.2 | horizon_difference_full_line_law |
| Theorem 1.2 | horizon_difference_half_line_law |
| Theorem 1.3 | horizon_jumps_every_edge |
| Theorem 1.4 | she_busemann_dense_jumps |
| Theorem 1.5(i) | horizon_high_temperature_limit |
| Theorem 1.5(ii) | horizon_rescaled_high_temperature_limit |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Theorem 1.1. For strictly increasing drifts and a single independent future noise, the
pinned heights have a unique stationary and time-ergodic joint law in the slope class. The
Brownian simplex formula gives this law, with variance rate one for every profile (KH-E1 and
KH-E2). -/
theorem exists_unique_invariant_height_law {Ω : Type*} [MeasurableSpace Ω]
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
          (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) :=
  Transfer.busedrift_invariant_height_law_reading P W hW Z hZ β k hk lam

/-- Theorem 1.2. On the entire real line the difference of two ordered profiles has the law of
the log of a ratio of positive Brownian tail integrals divided by β. Both tails use the same
Brownian path. -/
theorem horizon_difference_full_line_law (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : IsHorizonLaw β P)
    (lam : OrderedDrifts 2) {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B Q) :
    ∃ A : Ω → PositiveTailIntegralPath,
      AEMeasurable A Q ∧
      (∀ᵐ ω ∂Q, IsDifferenceTailIntegral β (differenceDrift lam) (B ω) (A ω)) ∧
      IdentDistrib (horizonDifference lam) (fun ω => differenceLogRatio β (A ω)) P Q :=
  Transfer.horizon_difference_full_line_law_reading β P hP lam Q B hB

/-- Theorem 1.2. On the positive half-line the ratio becomes one plus a gamma variable times the
Brownian integral. The gamma variable is independent of the entire integral path. -/
theorem horizon_difference_half_line_law (β : PositiveTemperature)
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
        (fun ω => differenceGammaProfile β (X ω) (Y ω)) P Q :=
  Transfer.horizon_difference_half_line_law_reading β P hP lam Q B hB

/-- Theorem 1.3. One measurable full event gives the same countably infinite dense set of
discontinuities in drift for every pair of distinct spatial points. -/
theorem horizon_jumps_every_edge (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : IsHorizonLaw β P) :
    ∃ E : Set HorizonPath, MeasurableSet E ∧ P E = 1 ∧
      ∀ F ∈ E, F ∈ horizonJumpEvent :=
  Transfer.horizon_jumps_every_edge_reading β P hP

/-- Theorem 1.4. On the canonical noise space, the family at β = 1 is obtained by
Green function reconstruction (`KPZErgodicity.exists_original_noise_busemann`). For each such
representative the exceptional directions of the temperature-β SHE cocycle form a countable
dense set almost surely. The scale of directions follows KH-E5. -/
theorem she_busemann_dense_jumps
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : IsCanonicalEvaluation ι W)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature) :
    ∀ B : HDual → SignedCocycle,
      IsOriginalNoiseBusemann P.1 W Z B →
        MeasurableSet[completedSigma P.1]
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) ∧
        completedMeasure P.1
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) = 1 :=
  Transfer.she_busemann_dense_jumps_reading ι P W hW hrecall Z hZ β

/-- Theorem 1.5(i). For γ decreasing to zero the joint profiles at 2x converge weakly to the
vector B(2x) + 2λᵢx driven by one common path B. The zero-temperature regime is deferred
(KH-E7 and KH-E8). -/
theorem horizon_high_temperature_limit {k : ℕ} (lam : OrderedDrifts k)
    (μ : PositiveTemperature → Measure HorizonPath)
    (hμ : ∀ γ : PositiveTemperature, IsHorizonLaw γ (μ γ))
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ γ, (hμ γ).1⟩ : ProbabilityMeasure HorizonPath)
        (horizonTemperatureProfiles lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) :=
  Transfer.horizon_high_temperature_limit_reading lam μ hμ W hW

/-- Theorem 1.5(ii). At fixed β and center α the recentered, rescaled profiles have the same
joint Brownian limit as γ decreases to zero. The zero-temperature regime is deferred (KH-E7
and KH-E8). -/
theorem horizon_rescaled_high_temperature_limit (β : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ, hμ.1⟩ : ProbabilityMeasure HorizonPath)
        (horizonRescaledProfiles γ α lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) :=
  Transfer.horizon_rescaled_high_temperature_limit_reading β α lam μ hμ W hW

end

end KPZHorizon.Horizon.Reading
