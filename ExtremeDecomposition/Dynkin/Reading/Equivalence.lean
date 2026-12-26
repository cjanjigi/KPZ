module

public import ExtremeDecomposition.Dynkin.Reading.Definitions
public import ExtremeDecomposition.Frozen.Shift.Shift.ExistsShiftCesaroHsufficientLimit
public import ExtremeDecomposition.Frozen.Shift.ShiftDecomposition.InvariantMeasuresShiftKernelIsSimplex
public import ExtremeDecomposition.Frozen.Shift.ShiftDecomposition.IsExtremePointInvariantMeasuresIffErgodic
public import ExtremeDecomposition.Frozen.Shift.ShiftDecomposition.ExistsShiftDecompositionKernel
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailIsHSufficientAndAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Gibbs.GibbsDecomposition.SpecificationGibbsStatesIsSimplex
public import ExtremeDecomposition.Frozen.Gibbs.GibbsDecomposition.SpecificationIsExtremePointIffIsTrivialOnTailField
public import ExtremeDecomposition.Frozen.Gibbs.GibbsDecomposition.SpecificationGibbsStateExistsUniqueExtremeRepresentation
public import ExtremeDecomposition.Frozen.Gibbs.GibbsDecomposition.SpecificationExistsTailDecompositionKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.ExistsMarkovSpecification
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovIncludedEndpointHsufficient
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovOpenEndpointHsufficient
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovInvariantTailIsHSufficient
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.ExistsStationaryMarkovIsomorphism
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributionsIsSimplex
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributionIsExtremePointIffErgodic
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributionUniqueExtremeRepresentation
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeInvariantTailIsHSufficient
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeAeInvariantHasCommonTailRepresentative
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.ExistsRealTimeRationalSkeletonIsomorphism
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.ExistsRealTimeStationaryMarkovIsomorphism
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributionsIsSimplex
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawsIsSimplex
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawIsExtremePointIffErgodic
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributionIsExtremePointIffErgodic
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributionUniqueExtremeRepresentation
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawsIsSimplex
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawIsExtremePointIffErgodic
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.StationaryDistributionIsExtremePointIffContinuousFlowErgodic
public import ExtremeDecomposition.Frozen.Core.Decomposition.DecompositionOfHsufficient
public import ExtremeDecomposition.Frozen.Core.Decomposition.DecompositionWithCommonKernel
public import ExtremeDecomposition.Frozen.Core.Decomposition.IsExtremePointIffIsTrivialOn

/-! # Dynkin’s definitions and the sealed statements

The anonymous equalities check definitional agreement, including all implicit inputs.
Specifications correspond field by field. The cylinder kernels agree by induction, which
transports the Markov laws, the invariant fields and the path statements in §§9 and 12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory NNReal

namespace ExtremeDecomposition.Dynkin.Reading.Transfer

example : @IsBarycentre = @ExtremeDecomposition.IsBarycentre := rfl
example : @IsExtremePoint = @ExtremeDecomposition.IsExtremePoint := rfl
example : @extremePoints = @ExtremeDecomposition.extremePoints := rfl
example : @IsConcentratedOn = @ExtremeDecomposition.IsConcentratedOn := rfl
example : @IsConvexClass = @ExtremeDecomposition.IsConvexClass := rfl
example : @IsSimplex = @ExtremeDecomposition.IsSimplex := rfl
example : @PreservesConvexStructure = @ExtremeDecomposition.PreservesConvexStructure := rfl
example : @IsConvexMeasurableIsomorphism = @ExtremeDecomposition.IsConvexMeasurableIsomorphism :=
    rfl
example : @IsSeparableClass = @ExtremeDecomposition.IsSeparableClass := rfl
example : @MarkovKernel = @ExtremeDecomposition.MarkovKernel := rfl
example : @kernelRow = @ExtremeDecomposition.kernelRow := rfl
example : @IsCommonConditionalKernel = @ExtremeDecomposition.IsCommonConditionalKernel := rfl
example : @HasRowsInClass = @ExtremeDecomposition.HasRowsInClass := rfl
example : @IsHSufficient = @ExtremeDecomposition.IsHSufficient := rfl
example : @IsKernelLaw = @ExtremeDecomposition.IsKernelLaw := rfl
example : @IsTrivialOn = @ExtremeDecomposition.IsTrivialOn := rfl
example : @IsBoundedMeasurable = @ExtremeDecomposition.IsBoundedMeasurable := rfl
example : @KernelActsOnFunction = @ExtremeDecomposition.KernelActsOnFunction := rfl
example : @KernelActsOnMeasure = @ExtremeDecomposition.KernelActsOnMeasure := rfl
example : @IsInvariantMeasure = @ExtremeDecomposition.IsInvariantMeasure := rfl
example : @invariantMeasures = @ExtremeDecomposition.invariantMeasures := rfl
example : @IsSufficientStatisticFor = @ExtremeDecomposition.IsSufficientStatisticFor := rfl
example : @IsSufficientStatistic = @ExtremeDecomposition.IsSufficientStatistic := rfl
example : @IsHSufficientStatistic = @ExtremeDecomposition.IsHSufficientStatistic := rfl
example : @TendstoBoundedly = @ExtremeDecomposition.TendstoBoundedly := rfl
example : @HasSupportLimitProperty = @ExtremeDecomposition.HasSupportLimitProperty := rfl
example : @HasSupportClosureProperty = @ExtremeDecomposition.HasSupportClosureProperty := rfl
example : @IsSupportSystem = @ExtremeDecomposition.IsSupportSystem := rfl
example : @IsBSpace = @ExtremeDecomposition.IsBSpace := rfl
example : @TendstoKernelMAE = @ExtremeDecomposition.TendstoKernelMAE := rfl
example : @IsAsymptoticallyHSufficient = @ExtremeDecomposition.IsAsymptoticallyHSufficient := rfl
example : @IsCofinalSequence = @ExtremeDecomposition.IsCofinalSequence := rfl
/-- §5.1. The specifications have the same fields, kernels and four consistency laws. -/
def specificationEquiv {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] :
    Specification L Ω ≃ ExtremeDecomposition.Specification L Ω where
  toFun spec := ⟨spec.directed, spec.field, spec.field_le, spec.kernel, spec.decreasing,
    spec.absorption, spec.output_measurable, spec.identity_on_field⟩
  invFun spec := ⟨spec.directed, spec.field, spec.field_le, spec.kernel, spec.decreasing,
    spec.absorption, spec.output_measurable, spec.identity_on_field⟩
  left_inv _ := rfl
  right_inv _ := rfl

example {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) :
    IsGibbsState spec =
      ExtremeDecomposition.IsGibbsState (specificationEquiv spec) := rfl
example {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) :
    Specification.gibbsStates spec =
      ExtremeDecomposition.Specification.gibbsStates (specificationEquiv spec) := rfl
example {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) :
    Specification.tailField spec =
      ExtremeDecomposition.Specification.tailField (specificationEquiv spec) := rfl
example : @shiftKernel = @ExtremeDecomposition.shiftKernel := rfl
example : @shiftCesaroKernel = @ExtremeDecomposition.shiftCesaroKernel := rfl
example : @shiftCesaroKernels = @ExtremeDecomposition.shiftCesaroKernels := rfl
example : @ProcessPath = @ExtremeDecomposition.ProcessPath := rfl
/-- §9.1. Both presentations use the same `processCoordinate`. -/
private theorem processCoordinate_eq : @processCoordinate = @ExtremeDecomposition.processCoordinate
    := rfl
example : @coordinateField = @ExtremeDecomposition.coordinateField := rfl
/-- §9.1. Both presentations use the same `pastLE`. -/
private theorem pastLE_eq : @pastLE = @ExtremeDecomposition.pastLE := rfl
example : @pastLT = @ExtremeDecomposition.pastLT := rfl
example : @markovTailField = @ExtremeDecomposition.markovTailField := rfl
example : @TransitionKernels = @ExtremeDecomposition.TransitionKernels := rfl
example : @IsMarkovTransitionFunction = @ExtremeDecomposition.IsMarkovTransitionFunction := rfl
example : @FuturePath = @ExtremeDecomposition.FuturePath := rfl
/-- §9.1 (9.2). Both cylinder products discard the empty list and prepend the same step. -/
private theorem cylinderKernel_eq : @cylinderKernel = @ExtremeDecomposition.cylinderKernel := by
  funext S order E fields p A hA s ts h
  -- Compare the chronological products by removing the first observation time.
  induction ts generalizing s with
  | nil => rw [cylinderKernel, ExtremeDecomposition.cylinderKernel]
  | cons t ts ih =>
    rw [cylinderKernel, ExtremeDecomposition.cylinderKernel]
    exact congrArg (fun K => K ∘ₖ (p s t h.rel).restrict (hA t)) (ih t h.tail)

/-- §9.1 (9.2) agrees on `IsFutureLaw`. -/
private theorem IsFutureLaw_eq : @IsFutureLaw = @ExtremeDecomposition.IsFutureLaw := by
  unfold IsFutureLaw ExtremeDecomposition.IsFutureLaw
  rw [cylinderKernel_eq]
/-- §9.1 (9.3). Both presentations use the same `spliceFuture`. -/
private theorem spliceFuture_eq : @spliceFuture = @ExtremeDecomposition.spliceFuture := rfl
/-- §9.1. Both presentations use the same `restrictFuture`. -/
private theorem restrictFuture_eq : @restrictFuture = @ExtremeDecomposition.restrictFuture := rfl
/-- §9.1 (9.3) agrees on `IsSplicingKernel`. -/
private theorem IsSplicingKernel_eq : @IsSplicingKernel =
    @ExtremeDecomposition.IsSplicingKernel := by
  unfold IsSplicingKernel ExtremeDecomposition.IsSplicingKernel
  rw [IsFutureLaw_eq, spliceFuture_eq]
/-- §9.1 (9.4) agrees on `markovLaws`. -/
private theorem markovLaws_eq : @markovLaws = @ExtremeDecomposition.markovLaws := by
  unfold markovLaws ExtremeDecomposition.markovLaws
  rw [IsFutureLaw_eq, restrictFuture_eq, pastLE_eq]
/-- §12.1. Both presentations use the same `discreteTransitions`. -/
private theorem discreteTransitions_eq : @discreteTransitions =
    @ExtremeDecomposition.discreteTransitions := rfl
/-- §12.1. Both presentations use the same `integerShift`. -/
private theorem integerShift_eq : @integerShift = @ExtremeDecomposition.integerShift := rfl
example : @stationaryTailField = @ExtremeDecomposition.stationaryTailField := rfl
example : @stationaryInvariantTailField = @ExtremeDecomposition.stationaryInvariantTailField := rfl
/-- §12.1 agrees on `stationaryMarkovLaws`. -/
private theorem stationaryMarkovLaws_eq : @stationaryMarkovLaws =
    @ExtremeDecomposition.stationaryMarkovLaws := by
  unfold stationaryMarkovLaws ExtremeDecomposition.stationaryMarkovLaws
  rw [markovLaws_eq, discreteTransitions_eq, integerShift_eq]
example : @stationaryDistributions = @ExtremeDecomposition.stationaryDistributions := rfl
/-- §12.2 agrees on `IsStationaryMarkovLaw`. -/
private theorem IsStationaryMarkovLaw_eq : @IsStationaryMarkovLaw =
    @ExtremeDecomposition.IsStationaryMarkovLaw := by
  unfold IsStationaryMarkovLaw ExtremeDecomposition.IsStationaryMarkovLaw
  rw [stationaryMarkovLaws_eq, processCoordinate_eq]
example : @IsMeasurableMarkovSemigroup = @ExtremeDecomposition.IsMeasurableMarkovSemigroup := rfl
example : @familyInvariantMeasures = @ExtremeDecomposition.familyInvariantMeasures := rfl
example : @realTimeStationaryDistributions = @ExtremeDecomposition.realTimeStationaryDistributions
    := rfl
/-- §12.1. Both presentations use the same `realTimeTransitions`. -/
private theorem realTimeTransitions_eq : @realTimeTransitions =
    @ExtremeDecomposition.realTimeTransitions := rfl
/-- §12.1. Both presentations use the same `realTimeShift`. -/
private theorem realTimeShift_eq : @realTimeShift = @ExtremeDecomposition.realTimeShift := rfl
/-- §12.1 agrees on `realTimeMarkovLaws`. -/
private theorem realTimeMarkovLaws_eq : @realTimeMarkovLaws =
    @ExtremeDecomposition.realTimeMarkovLaws := by
  unfold realTimeMarkovLaws ExtremeDecomposition.realTimeMarkovLaws
  rw [markovLaws_eq, realTimeTransitions_eq]
/-- §12.1 agrees on `realTimeStationaryMarkovLaws`. -/
private theorem realTimeStationaryMarkovLaws_eq : @realTimeStationaryMarkovLaws =
    @ExtremeDecomposition.realTimeStationaryMarkovLaws := by
  unfold realTimeStationaryMarkovLaws ExtremeDecomposition.realTimeStationaryMarkovLaws
  rw [realTimeMarkovLaws_eq, realTimeShift_eq]
/-- §12.2 agrees on `IsRealTimeStationaryMarkovLaw`. -/
private theorem IsRealTimeStationaryMarkovLaw_eq : @IsRealTimeStationaryMarkovLaw =
    @ExtremeDecomposition.IsRealTimeStationaryMarkovLaw := by
  unfold IsRealTimeStationaryMarkovLaw ExtremeDecomposition.IsRealTimeStationaryMarkovLaw
  rw [realTimeStationaryMarkovLaws_eq, processCoordinate_eq]
/-- §12.1. Both presentations use the same `realTimeTailField`. -/
private theorem realTimeTailField_eq : @realTimeTailField = @ExtremeDecomposition.realTimeTailField
    := rfl
/-- §12.1 (DY-A2). Both presentations use the same `realTimeAEInvariantField`. -/
private theorem realTimeAEInvariantField_eq : @realTimeAEInvariantField =
    @ExtremeDecomposition.realTimeAEInvariantField := by
  -- Only the event predicate matters. The remaining fields are closure proofs.
  funext E m p
  apply MeasurableSpace.ext
  intro A
  change (MeasurableSet A ∧ ∀ P ∈ realTimeStationaryMarkovLaws p, ∀ t : ℝ,
    ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ realTimeShift t ω ∈ A) ↔
      (MeasurableSet A ∧ ∀ P ∈ ExtremeDecomposition.realTimeStationaryMarkovLaws p, ∀ t : ℝ,
        ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ ExtremeDecomposition.realTimeShift t ω ∈ A)
  rw [realTimeStationaryMarkovLaws_eq, realTimeShift_eq]
/-- §12.1 (DY-A2) agrees on `realTimeInvariantTailField`. -/
private theorem realTimeInvariantTailField_eq : @realTimeInvariantTailField =
    @ExtremeDecomposition.realTimeInvariantTailField := by
  unfold realTimeInvariantTailField ExtremeDecomposition.realTimeInvariantTailField
  rw [realTimeAEInvariantField_eq, realTimeTailField_eq]
example : @IsAEInvariantRealFlowEvent = @ExtremeDecomposition.IsAEInvariantRealFlowEvent := rfl
example : @IsErgodicRealFlow = @ExtremeDecomposition.IsErgodicRealFlow := rfl
/-- §12.2 (Q2). Both presentations use the same `rationalTimeTransitions`. -/
private theorem rationalTimeTransitions_eq : @rationalTimeTransitions =
    @ExtremeDecomposition.rationalTimeTransitions := rfl
/-- §12.2 (Q2). Both presentations use the same `rationalTimeShift`. -/
private theorem rationalTimeShift_eq : @rationalTimeShift = @ExtremeDecomposition.rationalTimeShift
    := rfl
/-- §12.2 (Q2) agrees on `rationalTimeStationaryMarkovLaws`. -/
private theorem rationalTimeStationaryMarkovLaws_eq : @rationalTimeStationaryMarkovLaws =
    @ExtremeDecomposition.rationalTimeStationaryMarkovLaws := by
  unfold rationalTimeStationaryMarkovLaws ExtremeDecomposition.rationalTimeStationaryMarkovLaws
  rw [markovLaws_eq, rationalTimeTransitions_eq, rationalTimeShift_eq]
example : @rationalSkeleton = @ExtremeDecomposition.rationalSkeleton := rfl
example : @ContinuousMarkovPath = @ExtremeDecomposition.ContinuousMarkovPath := rfl
/-- §12.2 (Q2). Both presentations use the same `continuousPathToProduct`. -/
private theorem continuousPathToProduct_eq : @continuousPathToProduct =
    @ExtremeDecomposition.continuousPathToProduct := rfl
/-- §12.2 (Q2). Both presentations use the same `continuousPathShift`. -/
private theorem continuousPathShift_eq : @continuousPathShift =
    @ExtremeDecomposition.continuousPathShift := rfl
/-- §12.2 (Q2) agrees on `continuousStationaryMarkovLaws`. -/
private theorem continuousStationaryMarkovLaws_eq : @continuousStationaryMarkovLaws =
    @ExtremeDecomposition.continuousStationaryMarkovLaws := by
  unfold continuousStationaryMarkovLaws ExtremeDecomposition.continuousStationaryMarkovLaws
  rw [realTimeMarkovLaws_eq, continuousPathToProduct_eq, continuousPathShift_eq]
/-- §12.2 (Q2) agrees on `IsContinuousStationaryMarkovLaw`. -/
private theorem IsContinuousStationaryMarkovLaw_eq : @IsContinuousStationaryMarkovLaw =
    @ExtremeDecomposition.IsContinuousStationaryMarkovLaw := by
  unfold IsContinuousStationaryMarkovLaw ExtremeDecomposition.IsContinuousStationaryMarkovLaw
  rw [continuousStationaryMarkovLaws_eq]
/-! ## Transfer of the results -/

/-- §1.1.A, Theorem 3.1. Transfer of `invariantMeasures_shiftKernel_isSimplex`. -/
theorem invariantMeasures_isSimplex {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    IsSimplex (invariantMeasures (shiftKernel T hT)) :=
  ExtremeDecomposition.invariantMeasures_shiftKernel_isSimplex hΩ T hT

/-- §1.1.A, Lemma 6.1. Transfer of `isExtremePoint_invariantMeasures_iff_ergodic`. -/
theorem isExtremePoint_iff_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) (P : ProbabilityMeasure Ω) :
    IsExtremePoint (invariantMeasures (shiftKernel T hT)) P ↔
      Ergodic T (P : Measure Ω) :=
  ExtremeDecomposition.isExtremePoint_invariantMeasures_iff_ergodic hΩ T hT P

/-- §1.1.A, Theorem 3.1 (3.3). Transfer of `exists_shift_decomposition_kernel`. -/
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
  ExtremeDecomposition.exists_shift_decomposition_kernel hΩ T hT

/-- §1.1.B, Theorem 5.1. Transfer of `Specification.gibbsStates_isSimplex`. -/
theorem Specification.gibbsStates_isSimplex {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsSimplex G(spec) :=
  ExtremeDecomposition.Specification.gibbsStates_isSimplex (specificationEquiv spec) hΩ
    hcountablyCofinal

/-- §1.1.B, Theorem 5.1. Transfer of `Specification.isExtremePoint_iff_isTrivialOn_tailField`. -/
theorem Specification.isExtremePoint_iff_tail_trivial {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    IsExtremePoint G(spec) P ↔ IsTrivialOn P spec.tailField :=
  ExtremeDecomposition.Specification.isExtremePoint_iff_isTrivialOn_tailField
    (specificationEquiv spec) hΩ hcountablyCofinal P hP

/-- §1.1.B, Theorem 3.1. Transfer of
`Specification.gibbsState_exists_unique_extreme_representation`. -/
theorem Specification.exists_unique_extreme_gibbs_mixture {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (hP : IsGibbsState spec P) :
    ∃! μ : ProbabilityMeasure G(spec),
      IsBarycentre G(spec) μ P ∧
      IsConcentratedOn μ {R : G(spec) | R.val ∈ Mₑ(G(spec))} :=
  ExtremeDecomposition.Specification.gibbsState_exists_unique_extreme_representation
    (specificationEquiv spec) hΩ hcountablyCofinal P hP

/-- §1.1.B, Theorem 3.1 (3.3). Transfer of `Specification.exists_tail_decomposition_kernel`. -/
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
  ExtremeDecomposition.Specification.exists_tail_decomposition_kernel (specificationEquiv spec) hΩ
    hcountablyCofinal

/-- §9.1 (9.3)–(9.4). Transfer of `exists_markovSpecification`. -/
theorem exists_specification_of_markov_transitions {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    ∃ spec : Specification (OrderDual S) (ProcessPath E),
      (∀ s : S, spec.field s = pastLE E s ∧ IsSplicingKernel p s (spec.kernel s)) ∧
      markovLaws p = G(spec) := by
  have h := ExtremeDecomposition.exists_markovSpecification p hp
  rw [← IsSplicingKernel_eq, ← markovLaws_eq] at h
  obtain ⟨spec, hs, hl⟩ := h
  exact ⟨specificationEquiv.symm spec, hs, hl⟩

/-- Theorem 9.1. Transfer of `markov_includedEndpoint_hsufficient`. -/
theorem least_time_coordinate_isHSufficient {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (r : S) (hr : IsLeast Set.univ r) :
    ∃ piR : MarkovKernel (ProcessPath E), IsSplicingKernel p r piR ∧
      IsHSufficientStatistic (markovLaws p) piR ∧
      IsSufficientStatisticFor (markovLaws p)
        (MeasurableSpace.comap (processCoordinate r) inferInstance) piR ∧
      IsHSufficient (markovLaws p) (MeasurableSpace.comap (processCoordinate r) inferInstance) := by
  have h := ExtremeDecomposition.markov_includedEndpoint_hsufficient p hp r hr
  rw [← IsSplicingKernel_eq, ← markovLaws_eq] at h
  exact h

/-- Theorem 9.1. Transfer of `markov_openEndpoint_hsufficient`. -/
theorem past_tail_isHSufficient_of_no_least_time {S : Type*} [LinearOrder S] [Countable S]
    [Nonempty S] [NoMinOrder S] {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, StandardBorelSpace (E s)] (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) :
    IsHSufficient (markovLaws p) (markovTailField E) ∧
      ∀ sn : ℕ → S, Antitone sn → IsCofinalSequence (L := OrderDual S) sn →
        ∃ piN : ℕ → MarkovKernel (ProcessPath E),
          (∀ n, IsSplicingKernel p (sn n) (piN n)) ∧
          IsAsymptoticallyHSufficient (markovLaws p) piN := by
  have h := ExtremeDecomposition.markov_openEndpoint_hsufficient p hp
  rw [← IsSplicingKernel_eq, ← markovLaws_eq] at h
  exact h

section

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] (p : MarkovKernel E)

/-- Theorem 12.1. Transfer of `stationaryMarkov_invariantTail_isHSufficient`. -/
theorem integer_invariant_tail_isHSufficient :
    IsHSufficient (stationaryMarkovLaws p) (stationaryInvariantTailField E) := by
  have h := ExtremeDecomposition.stationaryMarkov_invariantTail_isHSufficient p
  rw [← stationaryMarkovLaws_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `exists_stationaryMarkov_isomorphism`. -/
theorem exists_integer_path_isomorphism :
    ∃ T : stationaryDistributions p ≃ stationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (stationaryDistributions p) (stationaryMarkovLaws p) T ∧
        ∀ ν : stationaryDistributions p, IsStationaryMarkovLaw p ν.val (T ν).val := by
  have h := ExtremeDecomposition.exists_stationaryMarkov_isomorphism p
  rw [← stationaryMarkovLaws_eq, ← IsStationaryMarkovLaw_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `stationaryDistributions_isSimplex`. -/
theorem stationaryDistributions_isSimplex :
    IsSimplex (stationaryDistributions p) :=
  ExtremeDecomposition.stationaryDistributions_isSimplex p

/-- §1.1.E, Theorem 12.1. Transfer of `stationaryDistribution_isExtremePoint_iff_ergodic`. -/
theorem isExtremePoint_iff_integer_shift_ergodic (ν : stationaryDistributions p)
    (P : ProbabilityMeasure (ℤ → E)) (hP : IsStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (stationaryDistributions p) ν.val ↔
      Ergodic (integerShift 1) (P : Measure (ℤ → E)) := by
  have h := ExtremeDecomposition.stationaryDistribution_isExtremePoint_iff_ergodic p ν P
  rw [← IsStationaryMarkovLaw_eq] at h
  exact h hP

/-- §12.2, Theorem 3.1. Transfer of `stationaryDistribution_unique_extreme_representation`. -/
theorem exists_unique_extreme_stationary_mixture :
    MeasurableSet {ν : stationaryDistributions p | ν.val ∈ Mₑ(stationaryDistributions p)} ∧
      ∀ ν : stationaryDistributions p,
        ∃! μ : ProbabilityMeasure (Mₑ(stationaryDistributions p)),
          IsBarycentre (Mₑ(stationaryDistributions p)) μ ν.val :=
  ExtremeDecomposition.stationaryDistribution_unique_extreme_representation p

/-- Theorem 3.1. Transfer of `decomposition_of_hsufficient`. -/
theorem exists_unique_extreme_mixture_of_hsufficient {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (hsep : IsSeparableClass (m := m) M) (hsuff : IsHSufficient (m := m) M m₀) :
    MeasurableSet {P : M | P.val ∈ extremePoints (m := m) M} ∧
      (∀ P : M, ∃! μ : ProbabilityMeasure M,
        IsBarycentre (m := m) M μ P.val ∧
        IsConcentratedOn μ {R : M | R.val ∈ extremePoints (m := m) M}) ∧
      (IsConvexClass (m := m) M → IsSimplex (m := m) M) :=
  ExtremeDecomposition.decomposition_of_hsufficient (m := m) M m₀ hsep hsuff

/-- Theorem 3.1 (3.3)–(3.4). Transfer of `decomposition_with_common_kernel`. -/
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
  ExtremeDecomposition.decomposition_with_common_kernel (m := m) M m₀ Q hsep hcond hrows

/-- Theorem 3.1. Transfer of `isExtremePoint_iff_isTrivialOn`. -/
theorem isExtremePoint_iff_trivial_on_sufficient_field {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (hsep : IsSeparableClass (m := m) M) (hsuff : IsHSufficient (m := m) M m₀) :
    ∀ P ∈ M, IsExtremePoint (m := m) M P ↔ IsTrivialOn (m := m) P m₀ :=
  ExtremeDecomposition.isExtremePoint_iff_isTrivialOn (m := m) M m₀ hsep hsuff

/-- Theorem 5.1. Transfer of `Specification.tail_isHSufficient_and_asymptoticallyHSufficient`. -/
theorem Specification.tailField_and_limit_areHSufficient
    {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (hΩ : IsBSpace Ω) (hcountablyCofinal : ∃ Λn : ℕ → L, IsCofinalSequence Λn) :
    IsHSufficient G(spec) spec.tailField ∧
      ∀ Λn : ℕ → L, Monotone Λn → IsCofinalSequence Λn →
        IsAsymptoticallyHSufficient G(spec) (fun n => spec.kernel (Λn n)) :=
  ExtremeDecomposition.Specification.tail_isHSufficient_and_asymptoticallyHSufficient
    (specificationEquiv spec) hΩ hcountablyCofinal

/-- Lemma 6.1 (6.1). Transfer of `exists_shift_cesaro_hsufficient_limit`. -/
theorem exists_cesaro_limit_on_invariantField {Ω : Type*} [MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T) :
    ∃ Q : MarkovKernel Ω,
      IsSufficientStatisticFor (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      IsCommonConditionalKernel (invariantMeasures (shiftKernel T hT))
        (MeasurableSpace.invariants T) Q ∧
      HasRowsInClass (invariantMeasures (shiftKernel T hT)) Q ∧
      TendstoKernelMAE (invariantMeasures (shiftKernel T hT)) (shiftCesaroKernels T hT) Q :=
  ExtremeDecomposition.exists_shift_cesaro_hsufficient_limit hΩ T hT

end

section

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
include hp

/-- Theorem 12.1. Transfer of `realTime_invariantTail_isHSufficient`. -/
theorem real_invariant_tail_isHSufficient :
    IsHSufficient (realTimeStationaryMarkovLaws p) (realTimeInvariantTailField p) := by
  have h := ExtremeDecomposition.realTime_invariantTail_isHSufficient p hp
  rw [← realTimeStationaryMarkovLaws_eq, ← realTimeInvariantTailField_eq] at h
  exact h

/-- Theorem 12.1. Transfer of `realTime_aeInvariant_has_commonTail_representative`. -/
theorem exists_common_tail_event_of_ae_invariant
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P A) :
    ∃ B : Set (ProcessPath (fun _ : ℝ => E)),
      MeasurableSet[realTimeInvariantTailField p] B ∧
        ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ ω ∈ B := by
  have h := ExtremeDecomposition.realTime_aeInvariant_has_commonTail_representative p hp
  rw [← realTimeStationaryMarkovLaws_eq, ← realTimeInvariantTailField_eq] at h
  exact h P hP A hA

/-- §12.2, Theorem 12.1. Transfer of `exists_realTime_rationalSkeleton_isomorphism`. -/
theorem exists_rational_skeleton_isomorphism :
    ∃ T : realTimeStationaryMarkovLaws p ≃ rationalTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryMarkovLaws p)
        (rationalTimeStationaryMarkovLaws p) T ∧
      ∀ P : realTimeStationaryMarkovLaws p, (T P).val = P.val.map rationalSkeleton := by
  have h := ExtremeDecomposition.exists_realTime_rationalSkeleton_isomorphism p hp
  rw [← realTimeStationaryMarkovLaws_eq, ← rationalTimeStationaryMarkovLaws_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `exists_realTimeStationaryMarkov_isomorphism`. -/
theorem exists_real_path_isomorphism :
    ∃ T : realTimeStationaryDistributions p ≃ realTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryDistributions p)
        (realTimeStationaryMarkovLaws p) T ∧
      ∀ ν : realTimeStationaryDistributions p,
        IsRealTimeStationaryMarkovLaw p ν.val (T ν).val := by
  have h := ExtremeDecomposition.exists_realTimeStationaryMarkov_isomorphism p hp
  rw [← realTimeStationaryMarkovLaws_eq, ← IsRealTimeStationaryMarkovLaw_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `realTimeStationaryDistributions_isSimplex`. -/
theorem realTimeStationaryDistributions_isSimplex :
    IsSimplex (realTimeStationaryDistributions p) :=
  ExtremeDecomposition.realTimeStationaryDistributions_isSimplex p hp

/-- §12.2, Theorem 12.1. Transfer of `realTimeStationaryMarkovLaws_isSimplex`. -/
theorem realTimeStationaryMarkovLaws_isSimplex :
    IsSimplex (realTimeStationaryMarkovLaws p) := by
  have h := ExtremeDecomposition.realTimeStationaryMarkovLaws_isSimplex p hp
  rw [← realTimeStationaryMarkovLaws_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `realTimeStationaryMarkovLaw_isExtremePoint_iff_ergodic`. -/
theorem isExtremePoint_iff_real_shift_ergodic (P : realTimeStationaryMarkovLaws p) :
    IsExtremePoint (realTimeStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow realTimeShift P.val := by
  have h := ExtremeDecomposition.realTimeStationaryMarkovLaw_isExtremePoint_iff_ergodic p hp
  rw [← realTimeStationaryMarkovLaws_eq] at h
  exact h P

/-- §12.2, Theorem 12.1. Transfer of `realTimeStationaryDistribution_isExtremePoint_iff_ergodic`. -/
theorem isExtremePoint_iff_stationary_flow_ergodic (ν : realTimeStationaryDistributions p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : IsRealTimeStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow realTimeShift P := by
  have h := ExtremeDecomposition.realTimeStationaryDistribution_isExtremePoint_iff_ergodic p hp ν
  rw [← IsRealTimeStationaryMarkovLaw_eq] at h
  exact h P hP

/-- §12.2, Theorem 3.1. Transfer of `realTimeStationaryDistribution_unique_extreme_representation`.
-/
theorem exists_unique_extreme_real_time_mixture :
    MeasurableSet {ν : realTimeStationaryDistributions p |
      ν.val ∈ Mₑ(realTimeStationaryDistributions p)} ∧
    ∀ ν : realTimeStationaryDistributions p,
      ∃! μ : ProbabilityMeasure (Mₑ(realTimeStationaryDistributions p)),
        IsBarycentre (Mₑ(realTimeStationaryDistributions p)) μ ν.val :=
  ExtremeDecomposition.realTimeStationaryDistribution_unique_extreme_representation p hp

end

/-- §12.2, Theorem 12.1. Transfer of `continuousStationaryMarkovLaws_isSimplex`. -/
theorem continuousStationaryMarkovLaws_isSimplex {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (continuousStationaryMarkovLaws p) := by
  have h := ExtremeDecomposition.continuousStationaryMarkovLaws_isSimplex p hp
  rw [← continuousStationaryMarkovLaws_eq] at h
  exact h

/-- §12.2, Theorem 12.1. Transfer of `continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic`. -/
theorem isExtremePoint_iff_continuous_shift_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : continuousStationaryMarkovLaws p) :
    IsExtremePoint (continuousStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow continuousPathShift P.val := by
  have h := ExtremeDecomposition.continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic p hp
  rw [← continuousStationaryMarkovLaws_eq] at h
  exact h P

/-- §12.2, Theorem 12.1. Transfer of
`stationaryDistribution_isExtremePoint_iff_continuousFlow_ergodic`. -/
theorem isExtremePoint_iff_continuous_realization_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : realTimeStationaryDistributions p) (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow continuousPathShift P := by
  have h :=
    ExtremeDecomposition.stationaryDistribution_isExtremePoint_iff_continuousFlow_ergodic p hp ν
  rw [← IsContinuousStationaryMarkovLaw_eq] at h
  exact h P hP

end ExtremeDecomposition.Dynkin.Reading.Transfer

end
