module

public import KPZErgodicity.Ergodicity.Reading.Attraction
public import KPZErgodicity.Ergodicity.Reading.Equivalence.Synchronization

/-! # Synchronization and signed pullback attractors

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
HDual carries the completed field where NullMeasurableSpace is indicated.
The sampling set is countable and unbounded. The profiles are normalized at zero.

| Source | Lean |
| --- | --- |
| cor:1f1s | exists_synchronizing_cocycle |
| cor:1f1s | exists_fixed_slope_attractor_of_cocycle |
| cor:1f1s | exists_canonical_fixed_slope_attractor |
| thm:1f1s | exists_simultaneous_attractor |
| thm:1f1s | exists_simultaneous_attractor_of_cocycle |
| thm:1f1s | exists_canonical_simultaneous_attractor |
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- `cor:1f1s`. On an admissible realization one physical cocycle synchronizes each fixed slope.
At this growth the invariant graph is unique up to almost-sure equality (KE20–21). -/
theorem exists_synchronizing_cocycle {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B) :
    ∃ (N : WhiteNoiseBase R.probability) (D : DensityCocycle N)
      (hD : IsSheCocycle (R.sheModel Z hZ) N D), (∀ r ω, N.theta r ω = R.action (.shift r 0) ω) ∧
      ∀ lam : ℝ,
      ∃ f : Ω → State,
        (∀ᵐ ω ∂R.probability,
          IsAttractorClass (B ω) lam .minus (f ω) ∧
          IsAttractorClass (B ω) lam .plus (f ω)) ∧
        IsSheInvariantGraph D f ∧
        (∀ᵐ ω ∂R.probability, StateHasSlopeGrowth (f ω) lam) ∧
        (∀ g : Ω → State,
          IsSheInvariantGraph D g →
          (∀ᵐ ω ∂R.probability, StateHasSlopeGrowth (g ω) lam) → g =ᵐ[R.probability] f) ∧
        (∀ g ∈ borelSlopeClass lam,
          HasForwardLimit (R.sheModel Z hZ) D hD.1 g f) ∧
        ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
          ∃ E : Set Ω, MeasurableSet E ∧ R.probability E = 1 ∧
            ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
              HasSampledPullbackLimit (R.sheModel Z hZ) T hunbounded ω g (f ω) :=
  Transfer.exists_synchronizing_cocycle R Z hZ B hB

/-- `cor:1f1s`. For a given physical cocycle, synchronization at a deterministic slope includes
forward convergence in probability and sampled pullback convergence (KE20–21). -/
theorem exists_fixed_slope_attractor_of_cocycle {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : WhiteNoiseBase M.probability) (D : DensityCocycle N)
    (hD : IsSheCocycle M N D) (lam : ℝ) :
    ∃ f : Ω → State,
      (∀ᵐ ω ∂M.probability,
        IsAttractorClass (B ω) lam .minus (f ω) ∧
        IsAttractorClass (B ω) lam .plus (f ω)) ∧
      IsSheInvariantGraph D f ∧
      (∀ᵐ ω ∂M.probability, StateHasSlopeGrowth (f ω) lam) ∧
      (∀ g : Ω → State,
        IsSheInvariantGraph D g →
        (∀ᵐ ω ∂M.probability, StateHasSlopeGrowth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam,
        HasForwardLimit M D hD.1 g f) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            HasSampledPullbackLimit M T hunbounded ω g (f ω) :=
  Transfer.exists_fixed_slope_attractor_of_cocycle M B hB N D hD lam

/-- `cor:1f1s`. On the canonical completion the invariant graph for a given cocycle is unique at
the prescribed growth and attracts all eligible Borel profiles (KE20–21). -/
theorem exists_canonical_fixed_slope_attractor
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    ∀ (M : SHEModel (NullMeasurableSpace HDual P.1)),
      M.probability = completedMeasure P.1 →
      (∀ (h : hermiteSpace) (ω : (NullMeasurableSpace HDual P.1)),
        M.noise (ι.1 h) ω = evaluation h ω) →
      ∀ (B : (NullMeasurableSpace HDual P.1) → SignedCocycle),
      IsOriginalNoiseBusemann P.1 M.noise M.green B →
      ∀ (N : WhiteNoiseBase M.probability) (D : DensityCocycle N),
      ∀ hD : IsSheCocycle M N D, ∀ lam : ℝ,
    ∃ f : (NullMeasurableSpace HDual P.1) → State,
      (∀ᵐ ω ∂M.probability,
        IsAttractorState (B ω) lam .minus (f ω) ∧
        IsAttractorState (B ω) lam .plus (f ω)) ∧
      IsSheInvariantGraph D f ∧
      (∀ᵐ ω ∂M.probability, StateHasSlopeGrowth (f ω) lam) ∧
      (∀ g : (NullMeasurableSpace HDual P.1) → State,
        IsSheInvariantGraph D g →
        (∀ᵐ ω ∂M.probability, StateHasSlopeGrowth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam, HasForwardLimit M D hD.1 g f) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set (NullMeasurableSpace HDual P.1), MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            HasSampledPullbackLimit M T hunbounded ω g (f ω) :=
  Transfer.exists_canonical_fixed_slope_attractor ι P

/-- `thm:1f1s`. On an admissible realization the family measurable from the raw Green past
precedes sampling and separates the two exceptional profiles (KE1, KE7, KE22–23). -/
theorem exists_simultaneous_attractor {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B) :
    ∃ (N : WhiteNoiseBase R.probability) (D : DensityCocycle N),
      IsSheCocycle (R.sheModel Z hZ) N D ∧ (∀ r ω, N.theta r ω = R.action (.shift r 0) ω) ∧
      ∃ A : Ω → AttractorFamily,
        Measurable[pastGreenField Z] A ∧
        ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
          ∃ E : Set Ω,
            MeasurableSet E ∧
            R.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
            IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
            A ω lam sig ∈ samplewiseAttractorBasin
              (fun r ω => (R.sheModel Z hZ).noiseShift r ω) lam T ω ∧
            IsNormalizedSignedProfile (B ω) lam sig ∧
            IsSampledProfileInvariant (R.sheModel Z hZ) D T ω (fun ω' => A ω' lam sig) ∧
            (lam ∉ exceptionalSlopes (B ω) →
              HasBasinPullbackLimit (R.sheModel Z hZ) D T hunbounded ω lam (A ω lam sig)) ∧
            (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) :=
  Transfer.exists_simultaneous_attractor R Z hZ B hB

/-- `thm:1f1s`. For a supplied physical cocycle, one family attracts the slope basins
simultaneously along each prescribed countable unbounded set (KE22–23). -/
theorem exists_simultaneous_attractor_of_cocycle {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : WhiteNoiseBase M.probability) (D : DensityCocycle N)
    (hD : IsSheCocycle M N D) :
    ∃ A : Ω → AttractorFamily,
      Measurable[pastGreenField M.green] A ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set Ω,
          MeasurableSet E ∧
          M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
          IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
          A ω lam sig ∈ samplewiseAttractorBasin
            (fun r ω => M.noiseShift r ω) lam T ω ∧
          IsNormalizedSignedProfile (B ω) lam sig ∧
          IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
          (lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
          (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) :=
  Transfer.exists_simultaneous_attractor_of_cocycle M B hB N D hD

/-- `thm:1f1s`. On the canonical completion the signed pullback attractor is past-measurable and
valid simultaneously in the slope and sign (KE22–23). -/
theorem exists_canonical_simultaneous_attractor
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    ∀ (M : SHEModel (NullMeasurableSpace HDual P.1)),
      M.probability = completedMeasure P.1 →
      (∀ (f : hermiteSpace) (ω : (NullMeasurableSpace HDual P.1)),
        M.noise (ι.1 f) ω = evaluation f ω) →
      ∀ (B : (NullMeasurableSpace HDual P.1) → SignedCocycle),
      IsOriginalNoiseBusemann P.1 M.noise M.green B →
      ∀ (N : WhiteNoiseBase M.probability) (D : DensityCocycle N),
      IsSheCocycle M N D →
    ∃ A : (NullMeasurableSpace HDual P.1) → AttractorFamily,
      Measurable[pastGreenField M.green] A ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set (NullMeasurableSpace HDual P.1),
          MeasurableSet[completedSigma P.1] E ∧
          M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
          IsAttractorState (B ω) lam sig (A ω lam sig) ∧
          A ω lam sig ∈ samplewiseAttractorBasin
            (fun r ω => M.noiseShift r ω) lam T ω ∧
          IsNormalizedSignedProfile (B ω) lam sig ∧
          IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
          (lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
          (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) :=
  Transfer.exists_canonical_simultaneous_attractor ι P

end KPZErgodicity.Reading

end

end
