module

public import KPZInvariance.BrownianInvariance.Reading.Definitions
public import KPZInvariance.Frozen.BI.K16aSlope.SlopePairingFinFamilyGaussian
public import KPZInvariance.Frozen.BI.K16bPinnedHeight.ExistsBrownianPinnedHeightProfileLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.ContinuousDriftReanchor
public import KPZInvariance.Frozen.BI.K18MainTheorem.ExistsBrownianDriftShearLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianNormalizedSuperpositionIdentDistrib
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianNormalizedSuperpositionCicmSliceIdentDistrib
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.BrownianNormalizedSuperpositionMeasurableIndepFutureNoise
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.BrownianNormalizedSuperpositionCicmSliceMeasurableIndepFutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianNormalizedSuperpositionJointLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianNormalizedSuperpositionCicmSliceJointLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.ExistsBrownianInvariantJointVersions
public import KPZInvariance.Frozen.BI.K18MainTheorem.ExistsBrownianInitialJointVersions
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianNormalizedSuperpositionRestart
public import KPZInvariance.Frozen.BI.K18MainTheorem.FutureNoiseTimeTranslateLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianInvariantJointTimeTranslateLaw
public import KPZInvariance.Frozen.BI.K18MainTheorem.BrownianInvariantCicmSliceJointTimeTranslateLaw

/-! # Equivalence with the approved Brownian invariance statements

Gu–Quastel, *Integration by parts and invariant measure for KPZ* (arXiv:2409.08465v2).
The examples check the defining formulas. The two presentations of the noise and input
bundle have identical fields. Packing them into the approved structure preserves W and B.
The band parameters occur through their endpoints, so the order proofs may be restored
directly. Each BI statement below applies the corresponding sealed result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance.BrownianInvariance.Reading.Transfer

example : @IsWhiteNoise = @GreensCDRP.IsWhiteNoise := rfl
example : @SpaceTimeNoise = @GreensCDRP.SpaceTimeNoise := rfl
example : @IsTwoSidedBrownianReal = @PathLaws.IsTwoSidedBrownianReal := rfl
example : @cicm = @GreensCDRP.cicm := rfl
example : @CicmSlice = @KPZInvariance.CicmSlice := rfl
example : @sliceProfile = @KPZInvariance.cicmSliceInclusion := rfl
example : @heat = @GreensCDRP.heat := rfl
example : @timeOrderedQuadruples = @GreensCDRP.timeOrderedQuadruples := rfl
example : @NormalizedGreenFunction = @GreensCDRP.NormalizedGreenFunction := rfl
example : @NormalizedGreenField = @GreensCDRP.NormalizedGreenField := rfl
example : @normalizedGreen = @GreensCDRP.normalizedGreen := rfl
example : @greenFunction = @GreensCDRP.greenFunction := rfl
example : @initialProfile = @KPZInvariance.initialProfile := rfl
example : @IsNormalizedOutput = @KPZInvariance.IsNormalizedBrownianSuperpositionProfile := rfl
example : @futureNoise = @KPZInvariance.futureNoise := rfl
example : @timeTranslateNoiseTest = @KPZInvariance.timeTranslateNoiseTest := rfl
example : @cicmTopology = @GreensCDRP.cicmTopology := rfl
example : @instTopologicalSpaceCicmSlice = @KPZInvariance.instTopologicalSpaceCicmSlice := rfl
example : @instMeasurableSpaceCicmSlice = @KPZInvariance.instMeasurableSpaceCicmSlice := rfl
example : @instBorelSpaceCicmSlice = @KPZInvariance.instBorelSpaceCicmSlice := rfl
example : @HasChaosSeriesSum = @GreensCDRP.HasChaosSeriesSum := rfl
example : @IsMultipleWienerIntegral = @GreensCDRP.IsMultipleWienerIntegral := rfl
example : @rhoK = @GreensCDRP.rhoK := rfl
example : @IsNormalizedGreenField = @GreensCDRP.IsNormalizedGreenField := rfl
example : @IsBrownianOutput = @KPZInvariance.IsBrownianSuperpositionProfile := rfl
example : @IsRestart = @KPZInvariance.IsSliceSuperpositionProfile := rfl
example : @IsNormalizedRestart = @KPZInvariance.IsNormalizedSliceSuperpositionProfile := rfl
example : @PositiveProfile = @KPZInvariance.PositiveProfile := rfl
example : @driftReanchor = @KPZInvariance.driftReanchor := rfl
example : @SpatialTestFunction = @KPZInvariance.SpatialTestFunction := rfl
example (f : SpatialTestFunction) (z : PositiveProfile) :
    Y(f, z) = KPZInvariance.slopePairing f z := rfl
example : @pinnedHeight = @KPZInvariance.pinnedHeight := rfl
example : @pinnedProfile = @KPZInvariance.pinnedProfile := rfl
example : @nullSigmaAlgebra = @GreensCDRP.nullSigmaAlgebra := rfl

example (a b : EReal) (hab : a < b) : timeBandL2 a b = GreensCDRP.timeBandL2 a b hab := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (a b : EReal) (hab : a < b) : noiseSigma P W a b = GreensCDRP.noiseSigma P W a b hab := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (B : Ω → C(ℝ, ℝ)) (s t : ℝ) (hst : s < t) :
    initialPastSigma P W B s t = KPZInvariance.initialPastSigma P W B s t hst := rfl

/-- Definition BI-2.1. Pack B, W and their laws into KPZInvariance.Setting. -/
def toSetting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setting P) : KPZInvariance.Setting P :=
  ⟨S.W, S.B, S.white_noise, S.brownian, S.independent⟩

/-- Centered slope law of Theorem 2.1 (BI-2.3 and BI-6.2) from
`KPZInvariance.slopePairing_fin_family_gaussian`. -/
theorem slope_pairings_gaussian
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianOutput (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (n : ℕ) (f : Fin n → SpatialTestFunction) :
    (∀ i, (∀ ω, Integrable (fun x => deriv (f i).1 x * Real.log ((U ω).1 x))) ∧
      Integrable (fun ω => Y(f i, U ω)) P) ∧
    HasGaussianLaw (fun ω i => Y(f i, U ω)) P ∧
    (∀ i, (∫ ω, Y(f i, U ω) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun x => (f i).1 x * (f j).1 x) (volume : Measure ℝ) ∧
      Integrable (fun ω => Y(f i, U ω) * Y(f j, U ω)) P ∧
      (∫ ω, Y(f i, U ω) * Y(f j, U ω) ∂P) =
        ∫ x, (f i).1 x * (f j).1 x :=
  KPZInvariance.slopePairing_fin_family_gaussian
    P (toSetting S) Z hZ s t hst U hU n f

/-- Reading form of Claim BI-7.1 from
`KPZInvariance.exists_brownian_pinnedHeight_profile_law`. -/
theorem exists_pinned_height_and_profile
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧
      (∀ᵐ ω ∂P,
        IsBrownianOutput (Z ω) (S.B ω) 0 s t hst (U ω).1 ∧
        IsNormalizedOutput (Z ω) (S.B ω) 0 s t hst
          (pinnedProfile (U ω)).1) ∧
      IdentDistrib (fun ω => pinnedHeight (U ω)) S.B P P ∧
      Measurable (fun ω => pinnedProfile (U ω)) ∧
      IdentDistrib (fun ω => (pinnedProfile (U ω)).1)
        (fun ω => fλ(S.B ω, 0)) P P :=
  KPZInvariance.exists_brownian_pinnedHeight_profile_law
    P (toSetting S) Z hZ s t hst

/-- Reading form of Claim BI-7.2 from
`KPZInvariance.continuous_driftReanchor`. -/
theorem continuous_and_measurable_driftReanchor (lam T : ℝ) :
    Continuous (Rλ(lam, T)) ∧ Measurable (Rλ(lam, T)) :=
  KPZInvariance.continuous_driftReanchor
    lam T

/-- Reading form of Claim BI-7.2 from
`KPZInvariance.exists_brownian_drift_shear_law`. -/
theorem exists_drift_shear_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U₀ U : Ω → PositiveProfile, Measurable U₀ ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        IsNormalizedOutput (Z ω) (S.B ω) 0 s t hst (U₀ ω).1 ∧
        IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω).1) ∧
      IdentDistrib (fun ω => (U ω).1)
        (fun ω => Rλ(lam, t - s) (U₀ ω)) P P ∧
      IdentDistrib (fun ω => Rλ(lam, t - s) (U₀ ω))
        (fun ω => fλ(S.B ω, lam)) P P :=
  KPZInvariance.exists_brownian_drift_shear_law
    P (toSetting S) Z hZ lam s t hst

/-- Reading form of Claim BI-7.2 from
`KPZInvariance.brownian_normalized_superposition_identDistrib`. -/
theorem output_identDistrib_input
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    IdentDistrib U (fun ω => fλ(S.B ω, lam)) P P :=
  KPZInvariance.brownian_normalized_superposition_identDistrib
    P (toSetting S) Z hZ lam s t hst U hU hOutput

/-- Reading form of Claim BI-7.3 from
`KPZInvariance.brownian_normalized_superposition_cicmSlice_identDistrib`. -/
theorem slice_output_identDistrib_input
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (F U : Ω → CicmSlice)
    (hF : Measurable F) (hU : Measurable U)
    (hInput : ∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam))
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    IdentDistrib U F P P :=
  KPZInvariance.brownian_normalized_superposition_cicmSlice_identDistrib
    P (toSetting S) Z hZ lam s t hst F U hF hU hInput hOutput

/-- Reading form of Claim BI-7.4 from
`KPZInvariance.brownian_normalized_superposition_measurable_indep_futureNoise`. -/
theorem output_measurable_indep_future
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measurable[initialPastSigma P S.W S.B s t] U ∧
      IndepFun U (W₊(S.W, t)) P :=
  KPZInvariance.brownian_normalized_superposition_measurable_indep_futureNoise
    P (toSetting S) Z hZ lam s t hst U hU hOutput

/-- Reading form of Claim BI-7.4 from
`KPZInvariance.brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise`. -/
theorem slice_output_measurable_indep_future
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    Measurable[initialPastSigma P S.W S.B s t] U ∧
      IndepFun U (W₊(S.W, t)) P :=
  KPZInvariance.brownian_normalized_superposition_cicmSlice_measurable_indep_futureNoise
    P (toSetting S) Z hZ lam s t hst U hU hOutput

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.brownian_normalized_superposition_joint_law`. -/
theorem output_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
      (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
        (Measure.map (W₊(S.W, t)) P) :=
  KPZInvariance.brownian_normalized_superposition_joint_law
    P (toSetting S) Z hZ lam s t hst U hU hOutput

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.brownian_normalized_superposition_cicmSlice_joint_law`. -/
theorem slice_output_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (F U : Ω → CicmSlice)
    (hF : Measurable F) (hU : Measurable U)
    (hInput : ∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam))
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
      (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) :=
  KPZInvariance.brownian_normalized_superposition_cicmSlice_joint_law
    P (toSetting S) Z hZ lam s t hst F U hF hU hInput hOutput

/-- Reading form of Claim BI-7.3 and BI-7.5 from
`KPZInvariance.exists_brownian_invariant_joint_versions`. -/
theorem exists_invariant_joint_laws
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ F U : Ω → CicmSlice, Measurable F ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        sliceProfile (F ω) = fλ(S.B ω, lam) ∧
        IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
          (sliceProfile (U ω))) ∧
      IdentDistrib U F P P ∧
      Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
        (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) ∧
      Measure.map (fun ω => (sliceProfile (U ω), W₊(S.W, t) ω)) P =
        (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
          (Measure.map (W₊(S.W, t)) P) :=
  KPZInvariance.exists_brownian_invariant_joint_versions
    P (toSetting S) Z hZ lam s t hst

/-- Initial endpoint of Claim BI-7.5 under Q1 from
`KPZInvariance.exists_brownian_initial_joint_versions`. -/
theorem exists_initial_joint_laws
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam t : ℝ) :
    ∃ F : Ω → CicmSlice, Measurable F ∧
      (∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam)) ∧
      Measure.map (fun ω => (F ω, W₊(S.W, t) ω)) P =
        (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) ∧
      Measure.map (fun ω => (fλ(S.B ω, lam), W₊(S.W, t) ω)) P =
        (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
          (Measure.map (W₊(S.W, t)) P) :=
  KPZInvariance.exists_brownian_initial_joint_versions
    P (toSetting S) lam t

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.brownian_normalized_superposition_restart`. -/
theorem restart_normalized_profile
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    ∀ᵐ ω ∂P, ∃ Vt : C(ℝ, ℝ),
      IsBrownianOutput (Z ω) (S.B ω) lam s t hst Vt ∧
      ∀ (r : ℝ) (htr : t < r), ∃ V R : C(ℝ, ℝ),
        IsBrownianOutput (Z ω) (S.B ω) lam s r (hst.trans htr) V ∧
        IsRestart (Z ω) (U ω) t r htr R ∧
        (∀ x : ℝ, R x = V x / Vt 0) ∧
        IsNormalizedRestart (Z ω) (U ω) t r htr
          (fun x => V x / V 0) :=
  KPZInvariance.brownian_normalized_superposition_restart
    P (toSetting S) Z hZ lam s t hst U hOutput

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.futureNoise_timeTranslate_law`. -/
theorem future_noise_time_translation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (t u : ℝ) :
    ∃ e : ↥(timeBandL2 (t : EReal) ⊤) ≃
        ↥(timeBandL2 ((t + u : ℝ) : EReal) ⊤),
      (∀ h, (e h).1 = timeTranslateNoiseTest u h.1) ∧
      IdentDistrib (fun ω h => W₊(S.W, t + u) ω (e h))
        (W₊(S.W, t)) P P :=
  KPZInvariance.futureNoise_timeTranslate_law
    P (toSetting S) t u

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.brownian_invariant_joint_timeTranslate_law`. -/
theorem joint_law_time_translation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → C(ℝ, ℝ))
    (hU : Measurable U) (hU' : Measurable U')
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω))
    (hShift : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam
        (s + u) (t + u) (add_lt_add_left hst u) (U' ω)) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(timeBandL2 (t : EReal) ⊤) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, W₊(S.W, t) ω)) P P :=
  KPZInvariance.brownian_invariant_joint_timeTranslate_law
    P (toSetting S) Z hZ lam s t u hst U U' hU hU' hOutput hShift

/-- Reading form of Claim BI-7.5 from
`KPZInvariance.brownian_invariant_cicmSlice_joint_timeTranslate_law`. -/
theorem slice_joint_law_time_translation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → CicmSlice)
    (hU : Measurable U) (hU' : Measurable U')
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω)))
    (hShift : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam
        (s + u) (t + u) (add_lt_add_left hst u) (sliceProfile (U' ω))) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(timeBandL2 (t : EReal) ⊤) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, W₊(S.W, t) ω)) P P :=
  KPZInvariance.brownian_invariant_cicmSlice_joint_timeTranslate_law
    P (toSetting S) Z hZ lam s t u hst U U' hU hU' hOutput hShift

end KPZInvariance.BrownianInvariance.Reading.Transfer

end
