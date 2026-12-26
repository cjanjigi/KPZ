module

public import ExtremeDecomposition.Dynkin.Reading.Definitions
public import ExtremeDecomposition.Dynkin.Reading.Equivalence

/-! # Dynkin’s extreme decompositions

E. B. Dynkin, *Sufficient statistics and extreme points* (1978).
The probability classes have the trace of the evaluation σ-field. ℕ starts at zero.
Mₑ(M) displays the class M in Dynkin’s subscript notation. G(Π) denotes the Gibbs states.
DY references use campaigns/dynkin-extremes/ERRATA.md and Q2 uses the scope ruling.

| Dynkin | Lean |
| --- | --- |
| §1.1.A, Theorem 3.1 | invariantMeasures_isSimplex |
| §1.1.A, Lemma 6.1 | isExtremePoint_iff_ergodic |
| §1.1.A, Theorem 3.1 (3.3) | exists_ergodic_decomposition_kernel |
| §1.1.B, consequence of Theorems 5.1 and 3.1 | Specification.gibbsStates_isSimplex |
| §1.1.B, Theorem 5.1 and proof of Theorem 3.1 | Specification.isExtremePoint_iff_tail_trivial |
| §1.1.B, Theorem 3.1 | Specification.exists_unique_extreme_gibbs_mixture |
| §1.1.B, Theorem 3.1 (3.3) | Specification.exists_gibbs_decomposition_kernel |
| §9.1 (9.3)–(9.4), countable time | exists_specification_of_markov_transitions |
| Theorem 9.1, countable time | least_time_coordinate_isHSufficient |
| Theorem 9.1, countable time | past_tail_isHSufficient_of_no_least_time |
| Theorem 12.1 | integer_invariant_tail_isHSufficient |
| §12.2, Theorem 12.1 | exists_integer_path_isomorphism |
| §12.2, Theorem 12.1 | stationaryDistributions_isSimplex |
| Consequence of Theorem 12.1 and §12.2 | isExtremePoint_iff_integer_shift_ergodic |
| §12.2, Theorem 3.1 | exists_unique_extreme_stationary_mixture |
| Theorem 3.1 | exists_unique_extreme_mixture_of_hsufficient |
| Theorem 3.1 (3.3)–(3.4) | exists_extreme_mixture_by_kernel |
| Theorem 3.1 | isExtremePoint_iff_trivial_on_sufficient_field |
| Theorem 5.1 | Specification.tailField_and_limit_areHSufficient |
| Lemma 6.1 (6.1) | exists_cesaro_limit_on_invariantField |
| Theorem 12.1 | real_invariant_tail_isHSufficient |
| §12.1, Q2 representative | exists_common_tail_event_of_ae_invariant |
| §12.2, Q2 rational restriction | exists_rational_skeleton_isomorphism |
| §12.2, Theorem 12.1 | exists_real_path_isomorphism |
| §12.2, Theorem 12.1 | realTimeStationaryDistributions_isSimplex |
| Consequence of Theorem 12.1 and §12.2 | realTimeStationaryMarkovLaws_isSimplex |
| Consequence of Theorem 12.1 under Q2 | isExtremePoint_iff_real_shift_ergodic |
| Consequence of Theorem 12.1 and §12.2 under Q2 | isExtremePoint_iff_stationary_flow_ergodic |
| §12.2, Theorem 3.1 | exists_unique_extreme_real_time_mixture |
| §12.2, Theorem 12.1 | continuousStationaryMarkovLaws_isSimplex |
| §12.2, Theorem 12.1 | isExtremePoint_iff_continuous_shift_ergodic |
| §12.2, Theorem 12.1 | isExtremePoint_iff_continuous_realization_ergodic |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory NNReal

namespace ExtremeDecomposition.Dynkin.Reading

/-! ## §1. Invariant laws and Gibbs states -/

/-- §1.1.A, Theorem 3.1. The invariant probabilities of a measurable shift form a simplex. -/
theorem invariantMeasures_isSimplex {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsSimplex (invariantMeasures (shiftKernel T hT)) :=
  Transfer.invariantMeasures_isSimplex hΩ T hT

/-- §1.1.A, Lemma 6.1. An invariant extreme point is exactly an ergodic law. -/
theorem isExtremePoint_iff_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      Ergodic T (P : Measure Ω) :=
  Transfer.isExtremePoint_iff_ergodic hΩ T hT P

/-- §1.1.A, Theorem 3.1 (3.3). The row law gives the unique ergodic decomposition
of each invariant law. The same kernel works for all of them. -/
theorem exists_ergodic_decomposition_kernel {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q ∧
      ∀ P : invariantMeasures (shiftKernel T hT),
        ∃ μ : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
          IsBarycentre (invariantMeasures (shiftKernel T hT)) μ P.val ∧
          IsConcentratedOn μ
            {R : invariantMeasures (shiftKernel T hT) |
              R.val ∈ Mₑ(invariantMeasures (shiftKernel T hT))} ∧
          IsKernelLaw (invariantMeasures (shiftKernel T hT)) Q P.val μ ∧
          ∀ ν : ProbabilityMeasure (invariantMeasures (shiftKernel T hT)),
            IsBarycentre (invariantMeasures (shiftKernel T hT)) ν P.val →
            IsConcentratedOn ν
              {R : invariantMeasures (shiftKernel T hT) |
                R.val ∈ Mₑ(invariantMeasures (shiftKernel T hT))} →
            ν = μ :=
  Transfer.exists_ergodic_decomposition_kernel hΩ T hT

/-- The Gibbs states G(Π) form a simplex. This follows from tail H-sufficiency
in Theorem 5.1 and the simplex criterion in Theorem 3.1 (§1.1.B). -/
theorem Specification.gibbsStates_isSimplex {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsSimplex G(spec) :=
  Transfer.Specification.gibbsStates_isSimplex spec hΩ hcountablyCofinal

/-- A Gibbs state is extreme exactly when its tail is trivial. This follows from
Theorem 5.1 and the triviality criterion in the proof of Theorem 3.1 (§1.1.B). -/
theorem Specification.isExtremePoint_iff_tail_trivial {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    IsExtremePoint G(spec) P ↔ IsTrivialOn P spec.tailField :=
  Transfer.Specification.isExtremePoint_iff_tail_trivial spec hΩ hcountablyCofinal P hP

/-- §1.1.B, Theorem 3.1. Each Gibbs state has a unique mixture on extreme Gibbs states. -/
theorem Specification.exists_unique_extreme_gibbs_mixture {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    ∃! μ : ProbabilityMeasure G(spec),
      IsBarycentre G(spec) μ P ∧
      IsConcentratedOn μ {R : G(spec) | R.val ∈ Mₑ(G(spec))} :=
  Transfer.Specification.exists_unique_extreme_gibbs_mixture spec hΩ hcountablyCofinal P hP

/-- §1.1.B, Theorem 3.1 (3.3). One conditional kernel on the tail represents all Gibbs states.
Its rows are extreme almost surely under each such state. -/
theorem Specification.exists_gibbs_decomposition_kernel {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    ∃ Q : MarkovKernel Ω,
      IsCommonConditionalKernel G(spec) spec.tailField Q ∧
      HasRowsInClass G(spec) Q ∧
      (∀ P ∈ G(spec),
        ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ Mₑ(G(spec))) ∧
      ∀ P : G(spec), ∃ μ : ProbabilityMeasure G(spec),
        IsBarycentre G(spec) μ P.val ∧
        IsConcentratedOn μ {R : G(spec) | R.val ∈ Mₑ(G(spec))} ∧
        IsKernelLaw G(spec) Q P.val μ ∧
        ∀ ν : ProbabilityMeasure G(spec),
          IsBarycentre G(spec) ν P.val →
          IsConcentratedOn ν {R : G(spec) | R.val ∈ Mₑ(G(spec))} →
          ν = μ :=
  Transfer.Specification.exists_gibbs_decomposition_kernel spec hΩ hcountablyCofinal

/-! ## §1. Markov processes -/

/-- For a countable linear order S with standard Borel state spaces, the past fields
and splicing kernels give a specification whose Gibbs states are precisely the Markov
laws M(p) (§9.1, (9.3)–(9.4), DY-E29, DY-E34). -/
theorem exists_specification_of_markov_transitions {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    ∃ spec : Specification (OrderDual S) (ProcessPath E),
      (∀ s : S, spec.field s = pastLE E s ∧ IsSplicingKernel p s (spec.kernel s)) ∧
      markovLaws p = G(spec) :=
  Transfer.exists_specification_of_markov_transitions p hp

/-- For a countable linear order S with standard Borel state spaces and least time r,
Xᵣ generates an H-sufficient field for M(p). The splicing kernel at r is the
corresponding H-sufficient statistic (Theorem 9.1, countable-time case). -/
theorem least_time_coordinate_isHSufficient {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (r : S) (hr : IsLeast Set.univ r) :
    ∃ piR : MarkovKernel (ProcessPath E), IsSplicingKernel p r piR ∧
      IsHSufficientStatistic (markovLaws p) piR ∧
      IsSufficientStatisticFor (markovLaws p)
        (MeasurableSpace.comap (processCoordinate r) inferInstance) piR ∧
      IsHSufficient (markovLaws p) (MeasurableSpace.comap (processCoordinate r) inferInstance) :=
  Transfer.least_time_coordinate_isHSufficient p hp r hr

/-- For a nonempty countable linear order S with no least time and standard Borel
state spaces, the intersection of the strict past fields is H-sufficient for M(p).
Each nonincreasing coinitial sequence admits asymptotically H-sufficient splicing
kernels (Theorem 9.1, countable-time case). Coinitiality means cofinality in the
dual order on S. -/
theorem past_tail_isHSufficient_of_no_least_time {S : Type*} [LinearOrder S] [Countable S]
    [Nonempty S] [NoMinOrder S] {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    IsHSufficient (markovLaws p) (markovTailField E) ∧
      ∀ sn : ℕ → S, Antitone sn → IsCofinalSequence (L := OrderDual S) sn →
        ∃ piN : ℕ → MarkovKernel (ProcessPath E),
          (∀ n, IsSplicingKernel p (sn n) (piN n)) ∧
          IsAsymptoticallyHSufficient (markovLaws p) piN :=
  Transfer.past_tail_isHSufficient_of_no_least_time p hp

/-- Theorem 12.1. The invariant past tail is H-sufficient in integer time. -/
theorem integer_invariant_tail_isHSufficient {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsHSufficient (stationaryMarkovLaws p) (stationaryInvariantTailField E) :=
  Transfer.integer_invariant_tail_isHSufficient p

/-- §12.2, Theorem 12.1. Stationary distributions correspond to two-sided stationary
Markov laws by a measurable isomorphism preserving all barycentres in both directions. -/
theorem exists_integer_path_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    ∃ T : stationaryDistributions p ≃ stationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (stationaryDistributions p) (stationaryMarkovLaws p) T ∧
        ∀ ν : stationaryDistributions p, IsStationaryMarkovLaw p ν.val (T ν).val :=
  Transfer.exists_integer_path_isomorphism p

/-- §12.2, Theorem 12.1. Stationary distributions in discrete time form a simplex. -/
theorem stationaryDistributions_isSimplex {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsSimplex (stationaryDistributions p) :=
  Transfer.stationaryDistributions_isSimplex p

/-- A stationary distribution ν is extreme exactly when its stationary Markov law
is ergodic under the unit shift. This is a consequence of Theorem 12.1 and §12.2. -/
theorem isExtremePoint_iff_integer_shift_ergodic {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (ν : stationaryDistributions p)
    (P : ProbabilityMeasure (ℤ → E)) (hP : IsStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (stationaryDistributions p) ν.val ↔
      Ergodic (integerShift 1) (P : Measure (ℤ → E)) :=
  Transfer.isExtremePoint_iff_integer_shift_ergodic p ν P hP

/-- §12.2, Theorem 3.1. Each stationary distribution has a unique representing
probability on the measurable set of extreme stationary distributions in discrete time. -/
theorem exists_unique_extreme_stationary_mixture {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    MeasurableSet {ν : stationaryDistributions p | ν.val ∈ Mₑ(stationaryDistributions p)} ∧
      ∀ ν : stationaryDistributions p,
        ∃! μ : ProbabilityMeasure (Mₑ(stationaryDistributions p)),
          IsBarycentre (Mₑ(stationaryDistributions p)) μ ν.val :=
  Transfer.exists_unique_extreme_stationary_mixture p

/-! ## §3. Extreme decomposition -/

/-- Theorem 3.1. For a separable class with an H-sufficient field, the extremes
are measurable and each law has a unique representation on them. Convexity gives a simplex. -/
theorem exists_unique_extreme_mixture_of_hsufficient {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (hsep : IsSeparableClass (m := m) M) (hsuff : IsHSufficient (m := m) M m₀) :
    MeasurableSet {P : M | P.val ∈ extremePoints (m := m) M} ∧
      (∀ P : M, ∃! μ : ProbabilityMeasure M,
        IsBarycentre (m := m) M μ P.val ∧
        IsConcentratedOn μ {R : M | R.val ∈ extremePoints (m := m) M}) ∧
      (IsConvexClass (m := m) M → IsSimplex (m := m) M) :=
  Transfer.exists_unique_extreme_mixture_of_hsufficient (m := m) M m₀ hsep hsuff

/-- Theorem 3.1 (3.3)–(3.4). Each extreme law occurs as a row of Q. The law of the row
gives the unique representation, and P is extreme exactly when the row equals P a.s. -/
theorem exists_extreme_mixture_by_kernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω) (Q : MarkovKernel (m := m) Ω)
    (hsep : IsSeparableClass (m := m) M) (hcond : IsCommonConditionalKernel (m := m) M m₀ Q)
    (hrows : HasRowsInClass (m := m) M Q) :
    MeasurableSet {P : M | P.val ∈ extremePoints (m := m) M} ∧
      (extremePoints (m := m) M ⊆ Set.range (kernelRow (m := m) Q)) ∧
      (∀ P : M, ∃ μ : ProbabilityMeasure M,
        IsBarycentre (m := m) M μ P.val ∧
        IsConcentratedOn μ {R : M | R.val ∈ extremePoints (m := m) M} ∧
        IsKernelLaw (m := m) M Q P.val μ ∧
        ∀ ν : ProbabilityMeasure M,
          IsBarycentre (m := m) M ν P.val →
          IsConcentratedOn ν {R : M | R.val ∈ extremePoints (m := m) M} → ν = μ) ∧
      (∀ P ∈ M, IsExtremePoint (m := m) M P ↔
        ∀ᵐ ω ∂(P : Measure[m] Ω), kernelRow (m := m) Q ω = P) :=
  Transfer.exists_extreme_mixture_by_kernel (m := m) M m₀ Q hsep hcond hrows

/-- Theorem 3.1. A member is extreme exactly when it is trivial on the
H-sufficient field (criterion from the proof). -/
theorem isExtremePoint_iff_trivial_on_sufficient_field {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (hsep : IsSeparableClass (m := m) M) (hsuff : IsHSufficient (m := m) M m₀) :
    ∀ P ∈ M, IsExtremePoint (m := m) M P ↔ IsTrivialOn (m := m) P m₀ :=
  Transfer.isExtremePoint_iff_trivial_on_sufficient_field (m := m) M m₀ hsep hsuff

/-! ## §5. The tail of a specification -/

/-- Theorem 5.1. The tail is H-sufficient given countable cofinality. Along each
increasing cofinal sequence the kernels are asymptotically H-sufficient (DY-E09, DY-E34). -/
theorem Specification.tailField_and_limit_areHSufficient
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsHSufficient G(spec) spec.tailField ∧
      ∀ Λn : ℕ → L, Monotone Λn → IsCofinalSequence Λn →
        IsAsymptoticallyHSufficient G(spec) (fun n => spec.kernel (Λn n)) :=
  Transfer.Specification.tailField_and_limit_areHSufficient spec hΩ hcountablyCofinal

/-! ## §6. Cesàro averages -/

/-- Lemma 6.1 (6.1). One common H-sufficient kernel on the invariant field is the almost sure
limit of the Cesàro kernels for every invariant probability. -/
theorem exists_cesaro_limit_on_invariantField {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsSufficientStatisticFor (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q :=
  Transfer.exists_cesaro_limit_on_invariantField hΩ T hT

/-! ## §12. The real flow -/

/-- Theorem 12.1. On the real-time product space the common a.s. invariant past
tail for stationary Markov laws is H-sufficient (DY-A2, Q2). -/
theorem real_invariant_tail_isHSufficient {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsHSufficient (realTimeStationaryMarkovLaws p) (realTimeInvariantTailField p) :=
  Transfer.real_invariant_tail_isHSufficient p hp

/-- For each stationary Markov law P, every measurable event invariant P-a.s. under
each real shift agrees P-a.s. with an event in the common invariant past tail.
This is the Q2 representative result for the field in §12.1, Theorem 12.1 (DY-A2). -/
theorem exists_common_tail_event_of_ae_invariant {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P A) :
    ∃ B : Set (ProcessPath (fun _ : ℝ => E)),
      MeasurableSet[realTimeInvariantTailField p] B ∧
        ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ ω ∈ B :=
  Transfer.exists_common_tail_event_of_ae_invariant p hp P hP A hA

/-- Restriction to rational times gives a convex measurable isomorphism from the
real-time stationary Markov class to the rational-time class. This Q2 result
supports the real-time case of Theorem 12.1 and the correspondence in §12.2. -/
theorem exists_rational_skeleton_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryMarkovLaws p ≃ rationalTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryMarkovLaws p)
        (rationalTimeStationaryMarkovLaws p) T ∧
      ∀ P : realTimeStationaryMarkovLaws p, (T P).val = P.val.map rationalSkeleton :=
  Transfer.exists_rational_skeleton_isomorphism p hp

/-- §12.2, Theorem 12.1. A stationary distribution determines its full stationary
Markov law by a convex measurable isomorphism. -/
theorem exists_real_path_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryDistributions p ≃ realTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryDistributions p)
        (realTimeStationaryMarkovLaws p) T ∧
      ∀ ν : realTimeStationaryDistributions p,
        IsRealTimeStationaryMarkovLaw p ν.val (T ν).val :=
  Transfer.exists_real_path_isomorphism p hp

/-- §12.2, Theorem 12.1. The stationary distributions of the semigroup form a
simplex (DY-E30, DY-E32). -/
theorem realTimeStationaryDistributions_isSimplex {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (realTimeStationaryDistributions p) :=
  Transfer.realTimeStationaryDistributions_isSimplex p hp

/-- Stationary Markov laws on the full real-time product form a simplex.
This is a consequence of Theorem 12.1 and §12.2 under Q2. -/
theorem realTimeStationaryMarkovLaws_isSimplex {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (realTimeStationaryMarkovLaws p) :=
  Transfer.realTimeStationaryMarkovLaws_isSimplex p hp

/-- A stationary Markov law P is extreme exactly when the full real shift flow
is ergodic under P. This is a consequence of Theorem 12.1 under Q2 (DY-A2). -/
theorem isExtremePoint_iff_real_shift_ergodic {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : realTimeStationaryMarkovLaws p) :
    IsExtremePoint (realTimeStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow realTimeShift P.val :=
  Transfer.isExtremePoint_iff_real_shift_ergodic p hp P

/-- A stationary distribution ν is extreme exactly when its stationary Markov law
is ergodic under the full real flow. This is a consequence of Theorem 12.1 and
the correspondence in §12.2 under Q2 (DY-A2). -/
theorem isExtremePoint_iff_stationary_flow_ergodic {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (ν : realTimeStationaryDistributions p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : IsRealTimeStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow realTimeShift P :=
  Transfer.isExtremePoint_iff_stationary_flow_ergodic p hp ν P hP

/-- §12.2, Theorem 3.1. Each stationary distribution has a unique representing
probability on the measurable set of extreme stationary distributions in real time. -/
theorem exists_unique_extreme_real_time_mixture {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    MeasurableSet {ν : realTimeStationaryDistributions p |
      ν.val ∈ Mₑ(realTimeStationaryDistributions p)} ∧
    ∀ ν : realTimeStationaryDistributions p,
      ∃! μ : ProbabilityMeasure (Mₑ(realTimeStationaryDistributions p)),
        IsBarycentre (Mₑ(realTimeStationaryDistributions p)) μ ν.val :=
  Transfer.exists_unique_extreme_real_time_mixture p hp

/-! ## §12. Continuous realizations -/

/-- §12.2, Theorem 12.1. On continuous paths the stationary Markov laws form
a simplex (Q2 corollary). -/
theorem continuousStationaryMarkovLaws_isSimplex {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (continuousStationaryMarkovLaws p) :=
  Transfer.continuousStationaryMarkovLaws_isSimplex p hp

/-- §12.2, Theorem 12.1. A stationary continuous Markov law is extreme exactly when
the time translations act ergodically (Q2 corollary). -/
theorem isExtremePoint_iff_continuous_shift_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : continuousStationaryMarkovLaws p) :
    IsExtremePoint (continuousStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow continuousPathShift P.val :=
  Transfer.isExtremePoint_iff_continuous_shift_ergodic p hp P

/-- §12.2, Theorem 12.1. Given a continuous realization, extremality of its stationary
distribution is equivalent to ergodicity of the continuous flow (Q2 corollary). -/
theorem isExtremePoint_iff_continuous_realization_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : realTimeStationaryDistributions p) (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow continuousPathShift P :=
  Transfer.isExtremePoint_iff_continuous_realization_ergodic p hp ν P hP

end ExtremeDecomposition.Dynkin.Reading

end
