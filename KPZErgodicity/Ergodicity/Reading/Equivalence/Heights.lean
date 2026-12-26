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
  by
    -- The Hopf–Cole substitution reduces invariance to the density event.
    unfold IsInvariantHeightInitial
    rw [invariant_iff, height_law]
    exact KPZErgodicity.brownian_height_stationary_totally_ergodic (model M) Q hQ lam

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
  by
    -- Transport the stationary extension used to test ergodicity.
    have he := (ergodic_iff M (Measure.map expHeightState ν)).mp hν
    exact @KPZErgodicity.ergodic_height_classification Ω _ (model M)
      Q _ hQ ν (inferInstanceAs (IsProbabilityMeasure (ν : Measure HeightState))) he

/-- `cor:KPZPerg.i`. For a stationary ergodic height law equal slopes give the Brownian law of that
drift. -/
theorem ergodic_height_eq_brownian_of_equal_slopes
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : IsInvariantHeightInitial M ν) (hν : IsErgodicHeightInitial M ν)
    (lam : ℝ) (hslopes : ∀ᵐ h ∂ν, HasHeightSlopes h lam lam) :
    ν = brownianHeightLaw Q lam :=
  by
    -- Transport the stationary extension used to test ergodicity.
    have he := (ergodic_iff M (Measure.map expHeightState ν)).mp hν
    have hi := (invariant_iff M (Measure.map expHeightState ν)).mp hstat
    exact @KPZErgodicity.ergodic_height_eq_brownian_of_equal_slopes Ω _ (model M)
      Q _ hQ ν (inferInstanceAs (IsProbabilityMeasure (ν : Measure HeightState))) hi he lam hslopes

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
  by
    -- Transport the stationary extension used to test ergodicity.
    have he := (ergodic_iff M (Measure.map expHeightState ν)).mp hν
    have hi := (invariant_iff M (Measure.map expHeightState ν)).mp hstat
    exact @KPZErgodicity.ergodic_height_eq_brownian_of_spatial_invariance Ω _ (model M)
      Q _ hQ ν (inferInstanceAs (IsProbabilityMeasure (ν : Measure HeightState))) hi he hshift

/-- `thm:KPZinv-n.i`. The joint height law driven by one common noise is stationary and totally
ergodic for every finite drift vector (KE15). -/
theorem busemann_height_tuple_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ)
      :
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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.busemann_height_tuple_stationary_totally_ergodic
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n lam
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    refine ⟨hread, hd, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    -- The path law over the same realization is evaluated on the same sample event.
    unfold IsInvariantHeightTupleInitial
    simp only [height_tuple_law]
    exact h.2.2.2.2

/-- `thm:KPZinv-n.i`. The representatives pinned at zero have the prescribed Busemann increments
and are stationary and totally ergodic (KE15). -/
theorem height_representatives_stationary_totally_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ)
      :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    (∀ (ω : TupleSample B lam) (t : ℝ) (i : Fin n) (x : ℝ),
      (heightRepresentatives (fun t i => logDensityState (densityTuple B lam ω t i)) t i).1 x =
        B ω.1 (lam i) .minus ((t,0),(t,x))) ∧
    StationaryTotallyErgodic (Measure.map heightRepresentatives
      (jointHeightPathLaw (densityPathLaw A.probability B lam hm hdom))) :=
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.height_representatives_stationary_totally_ergodic
      (realization A) Z hZ (field ∘ B) (exists_reconstruction hB) n lam
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    exact ⟨hread, hd, h⟩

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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.ergodic_height_tuple_classification (realization
      A) Z hZ (field ∘ B) (exists_reconstruction hB) n
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    refine ⟨hread, hd, h.1, ?_⟩
    intro ν hp he
    exact h.2 ν hp ((joint_ergodic_iff (A.sheModel Z hZ) ν).mp he)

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
  by
    -- Only the coordinate σ-field changes. The tuple domain tests the same two profiles.
    obtain ⟨hm, hd, h⟩ :=
      KPZErgodicity.RealizationTransfer.ergodic_height_tuple_brownian_coupling_unique (realization
      A) Z hZ (field ∘ B) (exists_reconstruction hB) n Q hQ
    have hread : Measurable B := by
      have he : readField ∘ (field ∘ B) = B := by
        funext ω l s
        exact congrArg (B ω l) (sign.apply_symm_apply s)
      exact he ▸ readField_measurable.comp hm
    -- The sample restriction and all joint laws use exactly the minus profiles.
    refine ⟨hread, hd, h.1, ?_⟩
    intro ν hp he
    exact h.2 ν hp ((joint_ergodic_iff (A.sheModel Z hZ) ν).mp he)

end KPZErgodicity.Reading.Transfer

end

end
