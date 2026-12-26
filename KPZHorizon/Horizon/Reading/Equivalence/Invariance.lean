module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Horizon.Reading.Equivalence.Queues
public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Frozen.SemiDiscrete.SemiDiscreteHorizonInvariant
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheHorizonInvariant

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

/-- Proposition 4.1. Transport the frozen result to the horizon notation. -/
theorem semi_discrete_horizon_invariant_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (B : Ω → BrownianRows)
    (hBmeas : ∀ j : ℕ, Measurable (fun ω => B ω (j : ℤ)))
    (hB : ∀ j : ℕ, IsTwoSidedBrownianReal (fun ω => B ω (j : ℤ)) P)
    (hBind : iIndepFun (fun (j : ℕ) ω => B ω (j : ℤ)) P)
    (hBH : IndepFun (fun ω (j : ℕ) => B ω (j : ℤ)) H P)
    (n k : ℕ) (lam : OrderedDrifts k) (hlam : ∀ i : Fin k, 0 < lam.1 i) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ Z : S → C(ℝ, Fin k → ℝ), Measurable Z ∧
          (∀ (ω : S) (i : Fin k), IsNormalizedSdBoundary β (B ω.1) (n : ℤ)
            (expProfile β ((H ω.1).1 (lam.1 i)))
            (profileCoordinate i (Z ω))) ∧
          IdentDistrib Z (horizonExpProjection β lam.1) PS μ := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.semi_discrete_horizon_invariant P β μ hμ H hH hHlaw B hBmeas hB hBind hBH n k
    lam hlam

/-- Theorem 4.2. Transport the frozen result to the horizon notation. -/
theorem she_horizon_invariant_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (W : SpaceTimeNoise Ω) (hW : IsSpaceTimeWhiteNoise P W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z)
    (hHZ : IndepFun H (fun ω => sheGreen (Z ω) β.1) P)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, IsNormalizedSheBoundary (Z ω.1) β t ht
            (horizonExpProjection β lam.1 (H ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.she_horizon_invariant P β μ hμ H hH hHlaw W hW Z hZ hHZ t ht k lam

end

end KPZHorizon.Horizon.Reading.Transfer
