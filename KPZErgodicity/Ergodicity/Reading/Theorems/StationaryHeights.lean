module

public import KPZErgodicity.Ergodicity.Reading.Attraction
public import KPZErgodicity.Ergodicity.Reading.Equivalence.Heights

/-! # Stationary height laws

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
HDual carries the completed field where NullMeasurableSpace is indicated.
Heights are taken modulo additive constants. The representatives vanish at zero.

| Source | Lean |
| --- | --- |
| thm:uniqueKPZ.i | brownian_height_stationary_totally_ergodic |
| thm:uniqueKPZ.ii | ergodic_height_classification |
| cor:KPZPerg.i | ergodic_height_eq_brownian_of_equal_slopes |
| cor:KPZerg.ii | ergodic_height_eq_brownian_of_spatial_invariance |
| thm:KPZinv-n.i | busemann_height_tuple_stationary_totally_ergodic |
| thm:KPZinv-n.i | height_representatives_stationary_totally_ergodic |
| thm:KPZinv-n.ii | ergodic_height_tuple_classification |
| thm:KPZinv-n | ergodic_height_tuple_brownian_coupling_unique |
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- `thm:uniqueKPZ.i`. Brownian heights modulo constants have stationary totally ergodic two-sided
dynamics for each real drift. -/
theorem brownian_height_stationary_totally_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    IsProbabilityMeasure (brownianHeightLaw Q lam) ∧
    IsInvariantHeightInitial M (brownianHeightLaw Q lam) ∧
    ∃ R : Measure (ℝ → HeightState), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianHeightLaw Q lam ∧
      Measure.map (fun p : ℝ → HeightState => fun t : Set.Ici (0 : ℝ) => p t) R =
        heightPathLaw M (brownianHeightLaw Q lam) ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) R R) ∧
      ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) R :=
  Transfer.brownian_height_stationary_totally_ergodic M Q hQ lam

/-- `thm:uniqueKPZ.ii`. Ergodic height laws have deterministic finite slopes and are Brownian
under the stated slope criterion. -/
theorem ergodic_height_classification
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hν : IsErgodicHeightInitial M ν) :
    ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ h ∂ν, HasHeightSlopes h am ap) ∧
      ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
        am = ap ∧ ν = brownianHeightLaw Q am) :=
  Transfer.ergodic_height_classification M Q hQ ν hν

/-- `cor:KPZPerg.i`. For a stationary ergodic height law equal slopes give the Brownian law of
that drift. -/
theorem ergodic_height_eq_brownian_of_equal_slopes
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : IsInvariantHeightInitial M ν) (hν : IsErgodicHeightInitial M ν)
    (lam : ℝ) (hslopes : ∀ᵐ h ∂ν, HasHeightSlopes h lam lam) :
    ν = brownianHeightLaw Q lam :=
  Transfer.ergodic_height_eq_brownian_of_equal_slopes M Q hQ ν hstat hν lam hslopes

/-- `cor:KPZerg.ii`. For a stationary ergodic height law invariance under one nonzero spatial
shift gives a Brownian law (KE14). -/
theorem ergodic_height_eq_brownian_of_spatial_invariance
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : IsInvariantHeightInitial M ν) (hν : IsErgodicHeightInitial M ν)
    (hshift : ∃ a : ℝ, a ≠ 0 ∧ IsHeightSpatiallyInvariant ν a) :
    ∃ lam : ℝ, (∀ᵐ h ∂ν, HasHeightSlopes h lam lam) ∧
      ν = brownianHeightLaw Q lam :=
  Transfer.ergodic_height_eq_brownian_of_spatial_invariance M Q hQ ν hstat hν hshift

/-- `thm:KPZinv-n.i`. The joint height law driven by one common noise is stationary and totally
ergodic for every finite drift vector (KE15). -/
theorem busemann_height_tuple_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B)
    (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (heightClassLaw (jointHeightPathLaw (densityPathLaw A.probability B lam
      hm hdom)) 0) ∧ IsProbabilityMeasure
      (jointHeightPathLaw (densityPathLaw A.probability B lam hm hdom)) ∧
    StationaryTotallyErgodic (jointHeightPathLaw (densityPathLaw A.probability B lam hm hdom)) ∧
    IsInvariantHeightTupleInitial
      (A.sheModel Z hZ) (heightClassLaw (jointHeightPathLaw (densityPathLaw A.probability B lam hm
      hdom)) 0) ∧
    forwardHeightClassLaw (jointHeightPathLaw (densityPathLaw A.probability B lam hm hdom)) =
      heightTuplePathLaw (A.sheModel Z hZ) (heightClassLaw (jointHeightPathLaw (densityPathLaw
      A.probability B lam hm hdom)) 0) ∧
    ForwardStationaryTotallyErgodic (heightTuplePathLaw
      (A.sheModel Z hZ) (heightClassLaw (jointHeightPathLaw (densityPathLaw A.probability B lam hm
      hdom)) 0)) :=
  Transfer.busemann_height_tuple_stationary_totally_ergodic A Z hZ B hB n lam

/-- `thm:KPZinv-n.i`. The representatives pinned at zero have the prescribed Busemann increments
and are stationary and totally ergodic (KE15). -/
theorem height_representatives_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B)
    (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    (∀ (ω : TupleSample B lam) (t : ℝ) (i : Fin n) (x : ℝ),
      (heightRepresentatives (fun t i => logDensityState (densityTuple B lam ω t i)) t i).1 x =
        B ω.1 (lam i) .minus ((t,0),(t,x))) ∧
    StationaryTotallyErgodic (Measure.map heightRepresentatives
      (jointHeightPathLaw (densityPathLaw A.probability B lam hm hdom))) :=
  Transfer.height_representatives_stationary_totally_ergodic A Z hZ B hB n lam

/-- `thm:KPZinv-n.ii`. In the product quotient (KE15), the slope criterion identifies the full
ergodic height law with the joint Busemann law, including repeated and unordered slopes. -/
theorem ergodic_height_tuple_classification {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain
      lam},
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      IsErgodicHeightTupleInitial (A.sheModel Z hZ) ν →
      ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
        (∀ᵐ h ∂ν, ∀ i, HasHeightSlopes (h i) (am i) (ap i)) ∧
        ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
          (∀ i, am i = ap i) ∧ ν = heightClassLaw ((jointHeightPathLaw
            (densityPathLaw A.probability B am hm (hdom am)))) 0) :=
  Transfer.ergodic_height_tuple_classification A Z hZ B hB n

/-- Consequence of `thm:KPZinv-n`. For prescribed Brownian height marginals the jointly ergodic
stationary coupling is unique. -/
theorem ergodic_height_tuple_brownian_coupling_unique {Ω : Type*} [MeasurableSpace Ω] (A :
    AdmissibleRealization Ω)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain
      lam},
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      IsErgodicHeightTupleInitial (A.sheModel Z hZ) ν →
      ∀ lam : Fin n → ℝ, (∀ i, (ν.map fun h => h i) = brownianHeightLaw Q (lam i)) →
        ν = heightClassLaw (jointHeightPathLaw ((densityPathLaw A.probability B lam hm (hdom
          lam)))) 0 :=
  Transfer.ergodic_height_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ

end KPZErgodicity.Reading

end

end
