module

public import KPZErgodicity.Ergodicity.Reading.Equivalence

/-! # Identification with the proved statements

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
The path laws agree on measurable evolutions. Other checks compare the complete functions.
Equivalence transports signs, actions and models explicitly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading.Transfer

example : @KPZErgodicity.Reading.hermiteSpace = @HermiteSobolev.H := rfl

example : @KPZErgodicity.Reading.planeTests = @HermiteSobolev.L2 := rfl

example : @KPZErgodicity.Reading.Plane = @HermiteSobolev.Plane := rfl

example : @KPZErgodicity.Reading.groundHermite = @HermiteSobolev.groundHermite := rfl

example : @KPZErgodicity.Reading.hermite = @HermiteSobolev.hermite := rfl

example : @KPZErgodicity.Reading.planeHermite = @HermiteSobolev.planeHermite := rfl

example : @KPZErgodicity.Reading.hermiteWeight = @HermiteSobolev.hermiteWeight := rfl

example : @KPZErgodicity.Reading.IsInclusion = @HermiteSobolev.IsInclusion := rfl

example : @KPZErgodicity.Reading.Inclusion = @HermiteSobolev.Inclusion := rfl

example : @KPZErgodicity.Reading.HDual = @HermiteSobolev.HDual := rfl

example : @KPZErgodicity.Reading.instMeasurableSpaceHDual =
  @HermiteSobolev.instMeasurableSpaceHDual := rfl

example : @KPZErgodicity.Reading.evaluation = @HermiteSobolev.evaluation := rfl

example : @KPZErgodicity.Reading.IsCanonicalLaw = @HermiteSobolev.IsCanonicalLaw := rfl

example : @KPZErgodicity.Reading.CanonicalMeasure = @HermiteSobolev.CanonicalMeasure := rfl

example : @KPZErgodicity.Reading.SpaceTimeNoise = @GreensCDRP.SpaceTimeNoise := rfl

example : @KPZErgodicity.Reading.IsWhiteNoise = @GreensCDRP.IsWhiteNoise := rfl

example : @KPZErgodicity.Reading.timeOrderedQuadruples = @GreensCDRP.timeOrderedQuadruples := rfl

example : @KPZErgodicity.Reading.NormalizedGreenFunction = @GreensCDRP.NormalizedGreenFunction :=
  rfl

example : @KPZErgodicity.Reading.NormalizedGreenField = @GreensCDRP.NormalizedGreenField := rfl

example : @KPZErgodicity.Reading.IsMultipleWienerIntegral = @GreensCDRP.IsMultipleWienerIntegral
  := rfl

example : @KPZErgodicity.Reading.HasChaosSeriesSum = @GreensCDRP.HasChaosSeriesSum := rfl

example : @KPZErgodicity.Reading.heat = @GreensCDRP.heat := rfl

example : @KPZErgodicity.Reading.rhoK = @GreensCDRP.rhoK := rfl

example : @KPZErgodicity.Reading.IsNormalizedGreenField = @GreensCDRP.IsNormalizedGreenField := rfl

example : @KPZErgodicity.Reading.ContinuousCocycle = @KPZErgodicity.ContinuousCocycle := rfl

example : @KPZErgodicity.Reading.completedSigma = @HermiteSobolev.completedSigma := rfl

example : @KPZErgodicity.Reading.timeBandTests = @GreensCDRP.timeBandL2 := rfl

example : @KPZErgodicity.Reading.nullSigma = @GreensCDRP.nullSigmaAlgebra := rfl

example : @KPZErgodicity.Reading.noiseSigma = @GreensCDRP.noiseSigma := rfl

example : @KPZErgodicity.Reading.completedMeasure = @HermiteSobolev.completedMeasure := rfl

example : @KPZErgodicity.Reading.originalNoiseSigma = @KPZErgodicity.originalNoiseSigma := rfl

example : @KPZErgodicity.Reading.RationalGreenEndpoint = @KPZErgodicity.RationalGreenEndpoint :=
  rfl

example : @KPZErgodicity.Reading.CountableGreenReadout = @KPZErgodicity.CountableGreenReadout :=
  rfl

example : @KPZErgodicity.Reading.strictTimeOrderedQuadruples =
  @GreensCDRP.strictTimeOrderedQuadruples := rfl

example : @KPZErgodicity.Reading.normalizedGreen = @GreensCDRP.normalizedGreen := rfl

example : @KPZErgodicity.Reading.greenFunction = @GreensCDRP.greenFunction := rfl

example : @KPZErgodicity.Reading.sheGreen = @GreensCDRP.sheGreen := rfl

example : @KPZErgodicity.Reading.countableGreenReadout = @KPZErgodicity.countableGreenReadout :=
  rfl

example : @KPZErgodicity.Reading.green = @KPZErgodicity.AppendixC.green := rfl

example : @KPZErgodicity.Reading.IsPointSourceRatio = @KPZErgodicity.is_point_source_ratio := rfl

example : @KPZErgodicity.Reading.rationalCocycleEndpoint = @KPZErgodicity.rationalCocycleEndpoint
  := rfl

example : @KPZErgodicity.Reading.IsDenseGreenRatioLimit =
  @KPZErgodicity.is_dense_green_ratio_limit := rfl

example : @KPZErgodicity.Reading.DenseSlopeIndex = @KPZErgodicity.DenseSlopeIndex := rfl

example : @KPZErgodicity.Reading.rationalBusemannSlopes = @KPZErgodicity.rationalBusemannSlopes :=
  rfl

example : @KPZErgodicity.Reading.IsWhiteNoise = @HermiteSobolev.IsWhiteNoise := rfl

example : @KPZErgodicity.Reading.nullSigma = @HermiteSobolev.nullSigma := rfl

example : @KPZErgodicity.Reading.fullNoiseSigma = @HermiteSobolev.noiseSigma := rfl

example : @KPZErgodicity.Reading.IsStronglyMixing = @HermiteSobolev.IsStronglyMixing := rfl

example : @KPZErgodicity.Reading.HasDenseRayLimit = @KPZErgodicity.is_dense_green_ratio_limit_v2
  := rfl

example : @KPZErgodicity.Reading.IsTwoSidedBrownianReal = @PathLaws.IsTwoSidedBrownianReal := rfl

example : @KPZErgodicity.Reading.cicm = @GreensCDRP.cicm := rfl

example : @KPZErgodicity.Reading.Profile = @KPZErgodicity.AppendixCExtension.Profile := rfl

example : @KPZErgodicity.Reading.State = @KPZErgodicity.AppendixCExtension.State := rfl

example : @KPZErgodicity.Reading.cicmTopology = @GreensCDRP.cicmTopology := rfl

example : @KPZErgodicity.Reading.instTopologicalSpaceProfile =
  @KPZErgodicity.AppendixCExtension.instTopologicalSpaceProfile := rfl

example : @KPZErgodicity.Reading.instMeasurableSpaceState =
  @KPZErgodicity.AppendixCExtension.instMeasurableSpaceState := rfl

example : @KPZErgodicity.Reading.ForwardTimes = @KPZErgodicity.ForwardTimes := rfl

example : @KPZErgodicity.Reading.PositiveRadonMeasure =
  @KPZErgodicity.AppendixD.PositiveRadonMeasure := rfl

example : @KPZErgodicity.Reading.FullSupportMeasure = @KPZErgodicity.AppendixD.FullSupportMeasure
  := rfl

example : @KPZErgodicity.Reading.Radon = @KPZErgodicity.AppendixD.Radon := rfl

example : @KPZErgodicity.Reading.measureScalingSetoid =
  @KPZErgodicity.AppendixD.measureScalingSetoid := rfl

example : @KPZErgodicity.Reading.RadonScaling = @KPZErgodicity.AppendixD.radonScaling := rfl

example : @KPZErgodicity.Reading.radonScalingSetoid = @KPZErgodicity.AppendixD.radonScalingSetoid
  := rfl

example : @KPZErgodicity.Reading.RadonQuotient = @KPZErgodicity.AppendixD.RadonQuotient := rfl

example : @KPZErgodicity.Reading.QuotientEvolution = @KPZErgodicity.QuotientEvolution := rfl

example : @KPZErgodicity.Reading.quotientProjection = @KPZErgodicity.AppendixD.quotientProjection
  := rfl

example : @KPZErgodicity.Reading.cemetery = @KPZErgodicity.AppendixD.cemetery := rfl

example : @KPZErgodicity.Reading.radonState = @KPZErgodicity.radonState := rfl

example : @KPZErgodicity.Reading.superposition = @GreensCDRP.superposition := rfl

example : @KPZErgodicity.Reading.initialMeasureEvolution = @GreensCDRP.initialMeasureEvolution :=
  rfl

example : @KPZErgodicity.Reading.sheEvolution = @KPZErgodicity.sheEvolution := rfl

example : @KPZErgodicity.Reading.radonEvolution = @KPZErgodicity.radonEvolution := rfl

example : @KPZErgodicity.Reading.IsQuotientEvolution = @KPZErgodicity.is_quotient_evolution := rfl

example : @KPZErgodicity.Reading.testIntegral = @KPZErgodicity.AppendixD.testIntegral := rfl

example : @KPZErgodicity.Reading.vagueTopology = @KPZErgodicity.AppendixD.vagueTopology := rfl

example : @KPZErgodicity.Reading.fullSupportTopology =
  @KPZErgodicity.AppendixD.fullSupportTopology := rfl

example : @KPZErgodicity.Reading.radonTopology = @KPZErgodicity.AppendixD.radonTopology := rfl

example : @KPZErgodicity.Reading.radonQuotientTopology =
  @KPZErgodicity.AppendixD.radonQuotientTopology := rfl

example : @KPZErgodicity.Reading.instTopologicalSpaceRadonQuotient =
  @KPZErgodicity.instTopologicalSpaceRadonQuotient := rfl

example : @KPZErgodicity.Reading.instMeasurableSpaceRadonQuotient =
  @KPZErgodicity.instMeasurableSpaceRadonQuotient := rfl

example {Ω : Type*} [MeasurableSpace Ω] (S : QuotientEvolution Ω) :
    Reading.IsMeasurableEvolution S ↔
      ∀ st, Measurable (fun p : Ω × RadonQuotient => S p.1 st p.2) := Iff.rfl

example : @KPZErgodicity.Reading.IsSols = @KPZErgodicity.RealizationTransfer.IsSols := rfl

example : @KPZErgodicity.Reading.RadonTuple = @KPZErgodicity.RadonTuple := rfl

example : @KPZErgodicity.Reading.tupleTimeShift = @KPZErgodicity.tupleTimeShift := rfl

example : @KPZErgodicity.Reading.tupleEvolution = @KPZErgodicity.tupleEvolution := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (ν : Measure (RadonTuple n)) (S : QuotientEvolution Ω) (hS : IsMeasurableEvolution S) :
    Reading.tuplePathLaw P ν S hS = KPZErgodicity.tuplePathLaw P ν S := rfl

example : @KPZErgodicity.Reading.IsTupleShiftErgodic = @KPZErgodicity.is_tuple_shift_ergodic := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (ν : Measure (RadonTuple n)) (S : QuotientEvolution Ω) (hS : IsMeasurableEvolution S) :
    Reading.IsErgodicTupleInitial P S hS ν ↔ KPZErgodicity.is_ergodic_tuple_initial P S ν := Iff.rfl

example : @KPZErgodicity.Reading.density = @KPZErgodicity.AppendixCExtension.density := rfl

example : @KPZErgodicity.Reading.continuousStateClass = @KPZErgodicity.continuousStateClass := rfl

example : @KPZErgodicity.Reading.initialProfile = @KPZInvariance.initialProfile := rfl

example : @KPZErgodicity.Reading.brownianProfileDomain = @KPZErgodicity.brownianProfileDomain :=
  rfl

example : @KPZErgodicity.Reading.normalize = @KPZErgodicity.AppendixCExtension.normalize := rfl

example : @KPZErgodicity.Reading.brownianStateLaw = @KPZErgodicity.brownianStateLaw := rfl

example : @KPZErgodicity.Reading.brownianClassLaw = @KPZErgodicity.brownianClassLaw := rfl

example : @KPZErgodicity.Reading.continuousTupleClass = @KPZErgodicity.continuousTupleClass := rfl

example : @KPZErgodicity.Reading.densityClassLaw =
  @KPZErgodicity.RealizationTransfer.densityClassLaw := rfl

example : @KPZErgodicity.Reading.shiftFun = @GreensCDRP.shiftFun := rfl

example : @KPZErgodicity.Reading.ckpz = @GreensCDRP.ckpz := rfl

example : @KPZErgodicity.Reading.HeightProfile = @KPZErgodicity.HeightProfile := rfl

example : @KPZErgodicity.Reading.HeightState = @KPZErgodicity.HeightState := rfl

example : @KPZErgodicity.Reading.HeightTuple = @KPZErgodicity.HeightTuple := rfl

example : @KPZErgodicity.Reading.ckpzTopology = @GreensCDRP.ckpzTopology := rfl

example : @KPZErgodicity.Reading.instTopologicalSpaceHeightProfile =
  @KPZErgodicity.instTopologicalSpaceHeightProfile := rfl

example : @KPZErgodicity.Reading.instMeasurableSpaceHeightProfile =
  @KPZErgodicity.instMeasurableSpaceHeightProfile := rfl

example : @KPZErgodicity.Reading.logCICM = @GreensCDRP.logCICM := rfl

example : @KPZErgodicity.Reading.logDensityProfile = @KPZErgodicity.logDensityProfile := rfl

example : @KPZErgodicity.Reading.logDensityState = @KPZErgodicity.logDensityState := rfl

example : @KPZErgodicity.Reading.expCKPZ = @GreensCDRP.expCKPZ := rfl

example : @KPZErgodicity.Reading.expHeightProfile = @KPZErgodicity.expHeightProfile := rfl

example : @KPZErgodicity.Reading.expHeightState = @KPZErgodicity.expHeightState := rfl

example : @KPZErgodicity.Reading.heightStateClass = @KPZErgodicity.heightStateClass := rfl

example : @KPZErgodicity.Reading.brownianHeightLaw = @KPZErgodicity.brownianHeightLaw := rfl

example : @KPZErgodicity.Reading.heightClassLaw =
  @KPZErgodicity.RealizationTransfer.heightClassLaw := rfl

example : @KPZErgodicity.Reading.jointHeightPathLaw =
  @KPZErgodicity.RealizationTransfer.heightPathLaw := rfl

example : @KPZErgodicity.Reading.positiveReal = @KPZErgodicity.AppendixC.PositiveReal := rfl

example : @KPZErgodicity.Reading.LocallyBoundedAboveLog = @KPZErgodicity.locally_bounded_above_log
  := rfl

example : @KPZErgodicity.Reading.negativeReal = @KPZErgodicity.AppendixC.NegativeReal := rfl

example : @KPZErgodicity.Reading.negativeInfinity = @KPZErgodicity.AppendixC.negativeInfinity :=
  rfl

example : @KPZErgodicity.Reading.positiveInfinity = @KPZErgodicity.AppendixC.positiveInfinity :=
  rfl

example : @KPZErgodicity.Reading.HasRightGrowth = @KPZErgodicity.AppendixC.g1 := rfl

example : @KPZErgodicity.Reading.HasLeftGrowth = @KPZErgodicity.AppendixC.g2 := rfl

example : @KPZErgodicity.Reading.HasZeroGrowth = @KPZErgodicity.AppendixC.g3 := rfl

example : @KPZErgodicity.Reading.staticInitialDataClass = @KPZErgodicity.staticInitialDataClass :=
  rfl

example : @KPZErgodicity.Reading.nonpositiveTime = @KPZErgodicity.AppendixC.NonpositiveTime := rfl

example : @KPZErgodicity.Reading.InitialDatum = @KPZErgodicity.AppendixC.InitialDatum := rfl

example : @KPZErgodicity.Reading.ratioEndpointBox = @KPZErgodicity.ratioEndpointBox := rfl

example : @KPZErgodicity.Reading.PositiveFiniteIntegral =
  @KPZErgodicity.AppendixC.positive_finite_integral := rfl

example : @KPZErgodicity.Reading.IsLineSourceRatio = @KPZErgodicity.is_line_source_ratio := rfl

example : @KPZErgodicity.Reading.stationaryDatum = @KPZErgodicity.AppendixC.stationaryDatum := rfl

example : @KPZErgodicity.Reading.noiseFiltration = @GreensCDRP.noiseFiltration := rfl

example : @KPZErgodicity.Reading.greenSlab = @KPZErgodicity.greenSlab := rfl

example : @KPZErgodicity.Reading.icm = @GreensCDRP.icm := rfl

example : @KPZErgodicity.Reading.walshElementaryIntegrands = @GreensCDRP.walshElementaryIntegrands
  := rfl

example : @KPZErgodicity.Reading.walshDomain = @GreensCDRP.walshDomain := rfl

example : @KPZErgodicity.Reading.IsWalshIntegral = @GreensCDRP.IsWalshIntegral := rfl

example : @KPZErgodicity.Reading.IsMildSolution = @GreensCDRP.IsMildSolution := rfl

example : @KPZErgodicity.Reading.HasContinuousPathOn = @GreensCDRP.HasContinuousPathOn := rfl

example : @KPZErgodicity.Reading.IsIndistinguishableOn = @GreensCDRP.IsIndistinguishableOn := rfl

example : @KPZErgodicity.Reading.IsGreenFactor = @KPZErgodicity.RealizationTransfer.IsGreenFactor
  := rfl

example : @KPZErgodicity.Reading.BusemannPastPoint = @KPZErgodicity.BusemannPastPoint := rfl

example : @KPZErgodicity.Reading.pastNoise = @KPZErgodicity.RealizationTransfer.pastNoise := rfl

example : @KPZErgodicity.Reading.futureNoise = @KPZErgodicity.RealizationTransfer.futureNoise :=
  rfl

example : @KPZErgodicity.Reading.linearDriftPath = @PathLaws.linearDriftPath := rfl

example : @KPZErgodicity.Reading.IsTwoSidedBrownianWithDrift =
  @PathLaws.is_two_sided_brownian_with_drift := rfl

example : @KPZErgodicity.Reading.brownianSpatialIncrements =
  @KPZErgodicity.brownianSpatialIncrements := rfl

example : @KPZErgodicity.Reading.signedRecoveryIntegrand = @KPZErgodicity.signedRecoveryIntegrand
  := rfl

example : @KPZErgodicity.Reading.dualPullback = @HermiteSobolev.dualPullback := rfl

example : @KPZErgodicity.Reading.GreenPositive = @KPZErgodicity.green_positive := rfl

example : @KPZErgodicity.Reading.PositiveGreenFunction = @KPZErgodicity.PositiveGreenFunction :=
  rfl

example : @KPZErgodicity.Reading.timeSpaceBox = @GreensCDRP.timeSpaceBox := rfl

example : @KPZErgodicity.Reading.greenExpandingBox = @KPZErgodicity.greenExpandingBox := rfl

example : @KPZErgodicity.Reading.greenShapeLogError = @KPZErgodicity.greenShapeLogError := rfl

example : @KPZErgodicity.Reading.greenExpandingBoxError = @KPZErgodicity.greenExpandingBoxError :=
  rfl

example : @KPZErgodicity.Reading.HomogenizationPotential = @KPZErgodicity.HomogenizationPotential
  := rfl

example : @KPZErgodicity.Reading.BorelHeight = @KPZErgodicity.BorelHeight := rfl

example : @KPZErgodicity.Reading.heightInitialMeasure = @KPZErgodicity.heightInitialMeasure := rfl

example : @KPZErgodicity.Reading.IsHeightEvolutionAt = @KPZErgodicity.is_height_evolution_at := rfl

example : @KPZErgodicity.Reading.IsHeightEvolution = @KPZErgodicity.is_height_evolution := rfl

example : @KPZErgodicity.Reading.scaledPotential = @KPZErgodicity.scaledPotential := rfl

example : @KPZErgodicity.Reading.homogenizationInitialHeight =
  @KPZErgodicity.homogenizationInitialHeight := rfl

example : @KPZErgodicity.Reading.hopfLaxReadout = @KPZErgodicity.hopfLaxReadout := rfl

example : @KPZErgodicity.Reading.homogenizationCompactError =
  @KPZErgodicity.homogenizationCompactError := rfl

example : @KPZErgodicity.Reading.cocycleExpandingBox = @KPZErgodicity.cocycleExpandingBox := rfl

example : @KPZErgodicity.Reading.cocycleTimeSlope = @KPZErgodicity.cocycleTimeSlope := rfl

example : @KPZErgodicity.Reading.cocycleShapeError = @KPZErgodicity.cocycleShapeError := rfl

example : @KPZErgodicity.Reading.cocycleExpandingBoxError =
  @KPZErgodicity.cocycleExpandingBoxError := rfl

example : @KPZErgodicity.Reading.busemannAnchoredSpatialGrowthError =
  @KPZErgodicity.busemannAnchoredSpatialGrowthError := rfl

example : @KPZErgodicity.Reading.IsInitialDensity = @GreensCDRP.she_initial_data := rfl

example : @KPZErgodicity.Reading.IsSolutionValue = @GreensCDRP.she_solution_value := rfl

example : @KPZErgodicity.Reading.IsHopfColeCorrector = @KPZErgodicity.is_hopf_cole_corrector := rfl

example : @KPZErgodicity.Reading.correctorCompactError = @KPZErgodicity.correctorCompactError :=
  rfl

example : @KPZErgodicity.Reading.IsLocallyHolderCocycle = @KPZErgodicity.is_locally_holder_cocycle
  := rfl

example : @KPZErgodicity.Reading.RecoveryEndpoint = @KPZErgodicity.RecoveryEndpoint := rfl

example : @KPZErgodicity.Reading.recoveryEndpointCompact = @KPZErgodicity.recoveryEndpointCompact
  := rfl

example : @KPZErgodicity.Reading.RecoveryCutoff = @KPZErgodicity.RecoveryCutoff := rfl

example : @KPZErgodicity.Reading.IsRightRecoveryIntegral =
  @KPZErgodicity.is_right_recovery_integral := rfl

example : @KPZErgodicity.Reading.IsLeftRecoveryIntegral = @KPZErgodicity.is_left_recovery_integral
  := rfl

example : @KPZErgodicity.Reading.IsFlankRecoverySum = @KPZErgodicity.is_flank_recovery_sum := rfl

example : @KPZErgodicity.Reading.EventuallyLocallyIntegrable =
  @KPZErgodicity.AppendixC.eventually_locally_integrable := rfl

example : @KPZErgodicity.Reading.HasConeLowerBound = @KPZErgodicity.AppendixC.w1 := rfl

example : @KPZErgodicity.Reading.HasRightTailBound = @KPZErgodicity.AppendixC.w2 := rfl

example : @KPZErgodicity.Reading.HasLeftTailBound = @KPZErgodicity.AppendixC.w3 := rfl

example : @KPZErgodicity.Reading.HasOuterBound = @KPZErgodicity.AppendixC.w_zero_tail := rfl

example : @KPZErgodicity.Reading.HasCentralBound = @KPZErgodicity.AppendixC.w_zero_core := rfl

example : @KPZErgodicity.Reading.initialDataClass = @KPZErgodicity.AppendixC.initialDataClass :=
  rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure RadonQuotient) (S : QuotientEvolution Ω) (hS : IsMeasurableEvolution S) :
    Reading.quotientPathLaw P ν S hS = KPZErgodicity.quotientPathLaw P ν S := rfl

example : @KPZErgodicity.Reading.stateShift = @KPZErgodicity.AppendixCExtension.stateShift := rfl

example : @KPZErgodicity.Reading.singletonClassLaw = @KPZErgodicity.singletonClassLaw := rfl

example : @KPZErgodicity.Reading.cemeteryClass = @KPZErgodicity.cemeteryClass := rfl

example : @KPZErgodicity.Reading.continuousClasses = @KPZErgodicity.continuousClasses := rfl

example : @KPZErgodicity.Reading.HasClassLogSlopes = @KPZErgodicity.has_class_log_slopes := rfl

example : @KPZErgodicity.Reading.radonSpatialShift = @KPZErgodicity.radonSpatialShift := rfl

example : @KPZErgodicity.Reading.IsClassSpatialShift = @KPZErgodicity.is_class_spatial_shift := rfl

example (T : ℝ → RadonQuotient → RadonQuotient) :
    Reading.IsMeasurableSpatialAction T ↔
      (∀ a q q', KPZErgodicity.is_class_spatial_shift a q q' ↔ T a q = q') ∧
      ∀ a, Measurable (T a) := Iff.rfl

example : @KPZErgodicity.Reading.continuousTupleClasses = @KPZErgodicity.continuousTupleClasses :=
  rfl

example : @KPZErgodicity.Reading.forwardDensityClassLaw =
  @KPZErgodicity.RealizationTransfer.forwardDensityClassLaw := rfl

example : @KPZErgodicity.Reading.tupleFutureShift = @KPZErgodicity.tupleFutureShift := rfl

example : @KPZErgodicity.Reading.ForwardStationaryTotallyErgodic =
  @KPZErgodicity.RealizationTransfer.ForwardStationaryTotallyErgodic := rfl

example : @KPZErgodicity.Reading.instMeasurableSpaceProfile =
  @KPZErgodicity.AppendixCExtension.instMeasurableSpaceProfile := rfl

example : @KPZErgodicity.Reading.densityProfilePathLaw =
  @KPZErgodicity.RealizationTransfer.densityProfilePathLaw := rfl

example : @KPZErgodicity.Reading.StationaryTotallyErgodic =
  @KPZErgodicity.RealizationTransfer.StationaryTotallyErgodic := rfl

example : @KPZErgodicity.Reading.IsStateShiftErgodic =
  @KPZErgodicity.AppendixCExtension.is_state_shift_ergodic := rfl

example : @KPZErgodicity.Reading.normalizeHeight = @KPZErgodicity.normalizeHeight := rfl

example : @KPZErgodicity.Reading.HasHeightSlopes = @KPZErgodicity.has_height_slopes := rfl

example : @KPZErgodicity.Reading.IsHeightSpatiallyInvariant =
  @KPZErgodicity.is_height_spatially_invariant := rfl

example : @KPZErgodicity.Reading.forwardHeightClassLaw =
  @KPZErgodicity.RealizationTransfer.forwardHeightClassLaw := rfl

example : @KPZErgodicity.Reading.heightRepresentatives =
  @KPZErgodicity.RealizationTransfer.heightRepresentatives := rfl

example : @KPZErgodicity.Reading.HasSlopeGrowth = @KPZErgodicity.has_slope_growth := rfl

example : @KPZErgodicity.Reading.positiveProfile = @KPZErgodicity.positiveProfile := rfl

example : @KPZErgodicity.Reading.StateHasSlopeGrowth = @KPZErgodicity.state_has_slope_growth := rfl

example : @KPZErgodicity.Reading.LocallyBoundedLog = @KPZErgodicity.AppendixC.locally_bounded_log
  := rfl

example : @KPZErgodicity.Reading.borelSlopeClass = @KPZErgodicity.borelSlopeClass := rfl

example : @KPZErgodicity.Reading.IsPositiveTimeBorelSheState =
  @KPZErgodicity.is_positive_time_borel_she_state := rfl

example : @KPZErgodicity.Reading.PositiveSampledTime = @KPZErgodicity.PositiveSampledTime := rfl

example : @KPZErgodicity.Reading.positiveSampledInfinity = @KPZErgodicity.positiveSampledInfinity
  := rfl

example : @KPZErgodicity.Reading.PastGreenEndpoint = @KPZErgodicity.PastGreenEndpoint := rfl

example : @KPZErgodicity.Reading.pastGreenField =
  @KPZErgodicity.RealizationTransfer.pastGreenField := rfl

example : @KPZErgodicity.Reading.stateContinuousProfile = @KPZErgodicity.stateContinuousProfile :=
  rfl

example : @KPZErgodicity.Reading.SampledInitialDatum = @KPZErgodicity.SampledInitialDatum := rfl

example : @KPZErgodicity.Reading.sampledInitialDatum = @KPZErgodicity.sampledInitialDatum := rfl

example : @KPZErgodicity.Reading.sampledInitialDataClass = @KPZErgodicity.sampledInitialDataClass
  := rfl

example : @KPZErgodicity.Reading.sampledOrbitDatum = @KPZErgodicity.sampledOrbitDatum := rfl

example : @KPZErgodicity.Reading.globalAttractorBasin = @KPZErgodicity.globalAttractorBasin := rfl

example : @KPZErgodicity.Reading.samplewiseAttractorBasin =
  @KPZErgodicity.samplewiseAttractorBasin := rfl

example : @KPZErgodicity.Reading.sampledPositiveInfinity = @KPZErgodicity.sampledPositiveInfinity
  := rfl

example : @KPZErgodicity.Reading.pastGreenField KPZErgodicity.Reading.HDual =
  KPZErgodicity.pastGreenSigma := rfl

end KPZErgodicity.Reading.Transfer

end

end
