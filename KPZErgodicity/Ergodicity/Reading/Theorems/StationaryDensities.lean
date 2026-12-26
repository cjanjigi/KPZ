module

public import KPZErgodicity.Ergodicity.Reading.Attraction
public import KPZErgodicity.Ergodicity.Reading.Equivalence.Densities

/-! # Stationary laws of the SHE

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
HDual carries the completed field where NullMeasurableSpace is indicated.
Positive profiles are taken modulo multiplication by positive constants.

| Source | Lean |
| --- | --- |
| thm:unique.i | brownian_scalar_stationary_totally_ergodic |
| thm:unique.ii | ergodic_scalar_classification |
| cor:erg.i | ergodic_scalar_eq_brownian_of_equal_slopes |
| cor:erg.ii | ergodic_scalar_eq_brownian_of_spatial_invariance |
| thm:inv-n.i | busemann_tuple_initial_stationary_totally_ergodic |
| thm:inv-n.i | busemann_tuple_stationary_totally_ergodic |
| thm:inv-n.ii | ergodic_tuple_classification |
| thm:inv-n | ergodic_tuple_brownian_coupling_unique |
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- `thm:unique.i`. The exponential Brownian law at each drift is stationary and its two-sided
realization is ergodic under each nonzero time shift. -/
theorem brownian_scalar_stationary_totally_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) ∧ Q (brownianProfileDomain lam) = 1 ∧
    IsProbabilityMeasure (brownianStateLaw Q lam) ∧
    IsInvariantInitial M (brownianStateLaw Q lam) ∧
    ∃ (S : QuotientEvolution Ω) (hS : IsSols M.green S),
    ∃ R : Measure (ℝ → State), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianStateLaw Q lam ∧
      Measure.map (fun p : ℝ → State =>
        fun t : Set.Ici (0 : ℝ) => p t) R =
          forwardStateLaw M (brownianStateLaw Q lam) ∧
      Measure.map (fun p : ℝ → State =>
        fun t : ℝ≥0 => continuousStateClass (p t)) R =
          quotientPathLaw M.probability (brownianClassLaw Q lam) S hS.2 ∧
      (∀ u : ℝ, MeasurePreserving (stateShift u) R R) ∧
      ∀ u : ℝ, u ≠ 0 → Ergodic (stateShift u) R :=
  Transfer.brownian_scalar_stationary_totally_ergodic M Q hQ lam

/-- `thm:unique.ii`. An ergodic law off the cemetery has finite deterministic slopes am ≤ ap.
It is an exponential Brownian law if the slopes are both zero or am ≠ −ap. Only the case
am = −ap with ap > 0 is left open. -/
theorem ergodic_scalar_classification
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ (S : QuotientEvolution Ω) (hS : IsSols M.green S),
      ∀ ν : Measure RadonQuotient, IsProbabilityMeasure ν →
        IsErgodicTupleInitial M.probability S hS.2 (singletonClassLaw ν) →
        ν = Measure.dirac cemeteryClass ∨
          (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
            (∀ᵐ q ∂ν, HasClassLogSlopes q am ap) ∧
            ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
              am = ap ∧ ν = brownianClassLaw Q am)) :=
  Transfer.ergodic_scalar_classification M Q hQ

/-- `cor:erg.i`. For a noncemetery ergodic class law equal slopes identify the Brownian drift. -/
theorem ergodic_scalar_eq_brownian_of_equal_slopes
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ (S : QuotientEvolution Ω) (hS : IsSols M.green S),
      ∀ ν : Measure RadonQuotient, IsProbabilityMeasure ν →
        IsErgodicTupleInitial M.probability S hS.2 (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass → ∀ lam : ℝ,
        (∀ᵐ q ∂ν, HasClassLogSlopes q lam lam) → ν = brownianClassLaw Q lam :=
  Transfer.ergodic_scalar_eq_brownian_of_equal_slopes M Q hQ

/-- `cor:erg.ii`. Invariance under a single nonzero spatial shift identifies a noncemetery ergodic
class law. -/
theorem ergodic_scalar_eq_brownian_of_spatial_invariance
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ T : ℝ → RadonQuotient → RadonQuotient, IsMeasurableSpatialAction T ∧
    ∃ (S : QuotientEvolution Ω) (hS : IsSols M.green S),
      ∀ ν : Measure RadonQuotient, IsProbabilityMeasure ν →
        IsErgodicTupleInitial M.probability S hS.2 (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (T a) ν ν) →
        ∃ lam : ℝ, (∀ᵐ q ∂ν, HasClassLogSlopes q lam lam) ∧
          ν = brownianClassLaw Q lam :=
  Transfer.ergodic_scalar_eq_brownian_of_spatial_invariance M Q hQ

/-- `thm:inv-n.i`. The time-zero law of a common Busemann tuple gives a stationary totally ergodic
forward process on density classes. -/
theorem busemann_tuple_initial_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B)
    (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (densityClassLaw (densityPathLaw A.probability B lam hm hdom) 0) ∧
      (densityClassLaw (densityPathLaw A.probability B lam hm hdom) 0) (continuousTupleClasses n)
      = 1 ∧
    ∃ (S : QuotientEvolution Ω) (hS : IsSols Z S),
      forwardDensityClassLaw (densityPathLaw A.probability B lam hm hdom) = tuplePathLaw
        A.probability (densityClassLaw (densityPathLaw A.probability B lam hm hdom) 0) S hS.2 ∧
      ForwardStationaryTotallyErgodic (tuplePathLaw A.probability
        (densityClassLaw (densityPathLaw A.probability B lam hm hdom) 0) S hS.2) :=
  Transfer.busemann_tuple_initial_stationary_totally_ergodic A Z hZ B hB n lam

/-- `thm:inv-n.i`. The two-sided Busemann tuple and its normalized density representatives are
stationary and totally ergodic. -/
theorem busemann_tuple_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B)
    (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (tupleSampleMeasure A.probability B lam hdom) ∧
    IsProbabilityMeasure (densityPathLaw A.probability B lam hm hdom) ∧ IsProbabilityMeasure
      (densityProfilePathLaw (densityPathLaw A.probability B lam hm hdom)) ∧
    StationaryTotallyErgodic (densityPathLaw A.probability B lam hm hdom) ∧
    StationaryTotallyErgodic (densityProfilePathLaw
      (densityPathLaw A.probability B lam hm hdom)) :=
  Transfer.busemann_tuple_stationary_totally_ergodic A Z hZ B hB n lam

/-- `thm:inv-n.ii`. An ergodic tuple avoiding the cemetery has deterministic slopes. Under the
stated slope criterion its full law is identified by a single common Busemann process. -/
theorem ergodic_tuple_classification {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain
      lam},
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ (S : QuotientEvolution Ω) (hS : IsSols Z S),
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        IsErgodicTupleInitial A.probability S hS.2 ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, HasClassLogSlopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = densityClassLaw ((densityPathLaw A.probability B am hm (hdom
              am))) 0) :=
  Transfer.ergodic_tuple_classification A Z hZ B hB n

/-- Consequence of `thm:inv-n`. For prescribed Brownian class marginals the jointly ergodic
stationary coupling is unique. -/
theorem ergodic_tuple_brownian_coupling_unique {Ω : Type*} [MeasurableSpace Ω] (A :
    AdmissibleRealization Ω)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain
      lam},
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ (S : QuotientEvolution Ω) (hS : IsSols Z S),
    ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
      IsErgodicTupleInitial A.probability S hS.2 ν →
      ∀ lam : Fin n → ℝ, (∀ i, (ν.map fun q => q i) = brownianClassLaw Q (lam i)) →
        ν = densityClassLaw ((densityPathLaw A.probability B lam hm (hdom lam))) 0 :=
  Transfer.ergodic_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ

end KPZErgodicity.Reading

end

end
