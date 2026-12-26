module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Horizon.Reading.Equivalence.Invariance
public import KPZHorizon.Horizon.Reading.Equivalence.Signs

/-! # Evolution of the exponential horizon profiles

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§4. Each coordinate of a tuple is divided by its own value at the origin.

| Source | Lean |
| --- | --- |
| Proposition 4.1 | semi_discrete_horizon_invariant |
| Theorem 4.2 | she_horizon_invariant |
| Corollary 4.3 | she_busemann_horizon_law |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Proposition 4.1. For nonnegative levels and positive drifts, polymer evolution with
independent Brownian rows preserves the joint law of the exponential horizon profiles after
normalization at zero (KH-E52). -/
theorem semi_discrete_horizon_invariant {Ω : Type*} [MeasurableSpace Ω]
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
          IdentDistrib Z (horizonExpProjection β lam.1) PS μ :=
  Transfer.semi_discrete_horizon_invariant_reading P β μ hμ H hH hHlaw B hBmeas hB hBind hBH n k
  lam hlam

/-- Theorem 4.2. One independent SHE Green field evolves every profile in the tuple.
Normalization at the origin preserves the joint law of the exponential profiles at every
positive time. -/
theorem she_horizon_invariant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (W : SpaceTimeNoise Ω) (hW : IsSpaceTimeWhiteNoise P W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z)
    (hHZ : IndepFun H (fun ω => Zₛ(Z ω, β.1)) P)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, IsNormalizedSheBoundary (Z ω.1) β t ht
            (horizonExpProjection β lam.1 (H ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ :=
  Transfer.she_horizon_invariant_reading P β μ hμ H hH hHlaw W hW Z hZ hHZ t ht k lam

/-- Corollary 4.3. The plus profiles at directions βλ have a càdlàg realization with the law of
β times the full horizon. The law uses the coordinate σ-field (KH-E34 and KH-E55). -/
theorem she_busemann_horizon_law
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : IsCanonicalEvaluation ι W)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    ∀ B : HDual → SignedCocycle,
      IsOriginalNoiseBusemann P.1 W Z B →
        ∃ U : HDual → HorizonPath,
          Measurable[completedSigma P.1] U ∧
          (∀ᵐ ω ∂completedMeasure P.1,
            (U ω).1 = sheBusemannHorizonProfiles β (B ω)) ∧
          SameLaw inferInstance
            U (horizonHeightScaledPath β) (completedMeasure P.1) μ :=
  Transfer.she_busemann_horizon_law_reading ι P W hW hrecall Z hZ β μ hμ

end

end KPZHorizon.Horizon.Reading
