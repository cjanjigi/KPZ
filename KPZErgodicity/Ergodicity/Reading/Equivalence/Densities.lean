module

public import KPZErgodicity.Ergodicity.Reading.Equivalence.Physical

/-! # Identification with the proved statements

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
The formulas below identify events, coordinates and laws by their defining maps.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported
open scoped RealizationTransferSignedCocycle

namespace KPZErgodicity.Reading.Transfer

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
  by
    -- Transfer both the marginal and the forward restriction of the extension.
    rw [invariant_iff, forward_law]
    obtain ⟨hd, hfull, hp, hi, S, hg, hm, h⟩ :=
      KPZErgodicity.brownian_scalar_stationary_totally_ergodic (model M) Q hQ lam
    exact ⟨hd, hfull, hp, hi, S, ⟨hg, hm⟩, h⟩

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
  by
    -- The same solution supplies measurability for every singleton path law.
    obtain ⟨S, hg, hm, h⟩ := KPZErgodicity.ergodic_scalar_classification
      (model M) Q hQ
    exact ⟨S, ⟨hg, hm⟩, h⟩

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
  by
    -- The same solution supplies measurability for every singleton path law.
    obtain ⟨S, hg, hm, h⟩ := KPZErgodicity.ergodic_scalar_eq_brownian_of_equal_slopes
      (model M) Q hQ
    exact ⟨S, ⟨hg, hm⟩, h⟩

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
  by
    -- The translation graph and the evolution each come with their own measurability.
    obtain ⟨T, ht, htm, S, hg, hm, h⟩ :=
      KPZErgodicity.ergodic_scalar_eq_brownian_of_spatial_invariance
        (model M) Q hQ
    exact ⟨T, ⟨ht, htm⟩, S, ⟨hg, hm⟩, h⟩

/-- `thm:inv-n.i`. The time-zero law of a common Busemann tuple gives a stationary totally ergodic
forward process on density classes. -/
theorem busemann_tuple_initial_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ)
      :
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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.busemann_tuple_initial_stationary_totally_ergodic
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n lam
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    -- Keep the same flow and use its joint measurability for the guarded path law.
    obtain ⟨hfull, hp, hc, S, hS, hlaw⟩ := h
    exact ⟨hread, hd, hfull, hp, hc, S, hS, hlaw⟩

/-- `thm:inv-n.i`. The two-sided Busemann tuple and its normalized density representatives are
stationary and totally ergodic. -/
theorem busemann_tuple_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ)
      :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (tupleSampleMeasure A.probability B lam hdom) ∧
    IsProbabilityMeasure (densityPathLaw A.probability B lam hm hdom) ∧ IsProbabilityMeasure
      (densityProfilePathLaw (densityPathLaw A.probability B lam hm hdom)) ∧
    StationaryTotallyErgodic (densityPathLaw A.probability B lam hm hdom) ∧
    StationaryTotallyErgodic (densityProfilePathLaw
      (densityPathLaw A.probability B lam hm hdom)) :=
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.busemann_tuple_stationary_totally_ergodic
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n lam
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    exact ⟨hread, hd, h⟩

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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ := KPZErgodicity.RealizationTransfer.ergodic_tuple_classification
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    -- Keep the same flow and use its joint measurability for the guarded path law.
    obtain ⟨hfull, S, hS, hlaw⟩ := h
    exact ⟨hread, hd, hfull, S, hS, hlaw⟩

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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ := KPZErgodicity.RealizationTransfer.ergodic_tuple_brownian_coupling_unique
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n Q hQ
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    -- Keep the same flow and use its joint measurability for the guarded path law.
    obtain ⟨hfull, S, hS, hlaw⟩ := h
    exact ⟨hread, hd, hfull, S, hS, hlaw⟩

end KPZErgodicity.Reading.Transfer

end

end
