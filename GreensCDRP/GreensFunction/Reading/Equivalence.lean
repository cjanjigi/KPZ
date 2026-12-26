module

public import GreensCDRP.GreensFunction.Reading.Definitions
public import GreensCDRP.Frozen.Topology.ICMTopologyPolish
public import GreensCDRP.Frozen.Topology.CICMTopologyPolish
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Field.NormalizedGreenFieldSubpolynomialBoundsAe
public import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
public import GreensCDRP.Frozen.Setting.GreenFunctionMildCharacterization
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShiftCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenReflectionCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShearCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenScalingCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenNegationCovariance
public import GreensCDRP.Frozen.Symmetry.NormalizedGreenFieldTerminalShiftOfShear
public import GreensCDRP.Frozen.Symmetry.NormalizedGreenFieldTerminalPathStationaryOfShears
public import GreensCDRP.Frozen.InitialConditions.Combined
public import GreensCDRP.Frozen.Convergence.JointContinuity
public import GreensCDRP.Frozen.KPZ.HeightContinuity
public import GreensCDRP.Frozen.KPZ.KpzHeightPreservesAsymptoticSlopesAe
public import GreensCDRP.Frozen.Polymer.P2PExistsUnique
public import GreensCDRP.Frozen.Polymer.P2PHolderEndpoints
public import GreensCDRP.Frozen.Polymer.P2PMarkov
public import GreensCDRP.Frozen.Polymer.P2PContinuity
public import GreensCDRP.Frozen.Polymer.M2MExistsUniqueWithFiniteDimLaw
public import GreensCDRP.Frozen.Polymer.M2MHolder
public import GreensCDRP.Frozen.Polymer.M2MDiracEndpoints
public import GreensCDRP.Frozen.Polymer.M2MMarkov
public import GreensCDRP.Frozen.Polymer.M2mPolymerTotalVariationDivTwoLeAe
public import GreensCDRP.Frozen.Polymer.M2MDiracContinuity
public import
  GreensCDRP.Frozen.Polymer.M2mPolymerTotalVariationTendstoOfIcmTendstoOfFormalTVTendstoVaguelyAe
public import GreensCDRP.Frozen.Polymer.M2MInteriorContinuity
public import GreensCDRP.Frozen.Polymer.M2MBoundaryContinuity
public import GreensCDRP.Frozen.KMG.StrictTotalPositivity
public import GreensCDRP.Frozen.KMG.StochasticMonotonicity
public import
  GreensCDRP.Frozen.SharpEstimates.NormalizedGreenFieldHolderMomentLeFixedInverseTemperatureV2
public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenFieldHolderMomentLeFixedInverseTemperatureOfPosTimeGapV2
public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenFieldSupAndReciprocalSupMomentsLeV2
public import GreensCDRP.Frozen.Continuity.NormalizedGreenFieldGrowthAndHolderAe
public import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevNullSigmaEq
public import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevNoiseSigmaEq
public import GreensCDRP.Frozen.CanonicalNoise.ExistsCompletedCdrpModel
public import GreensCDRP.Frozen.CanonicalNoise.CanonicalCdrpCovariances
public import GreensCDRP.Frozen.CanonicalNoise.CanonicalProductCdrpCovariances

/-! # Definitional identifications and transfer from the sealed results

Alberts, Janjigian, Rassoul-Agha and Seppäläinen, arXiv:2208.11255v3.
The initial data and mixture statements intersect their events with simultaneous positivity.
The mass estimates for the logarithms are taken from the corresponding sealed conclusions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Measure
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading.Transfer

/-! ## Application to an environment

Each proof cites the sealed name directly. The source and reading definitions reduce to the same
terms after projecting E. Topology, existence and the two σ-fields use the imports directly.
-/
open GreensCDRP
variable {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω)
/-- §1, growth. Transfer by unpacking the same law, noise and field. -/
theorem normalizedGreen_subpolynomial_ae :
    ∀ᵐ ω ∂E.P, ∀ T B ε : ℝ, 0 < T → 0 < B → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
    β ∈ Icc (-B) B → C⁻¹ * (1 + |x| ^ ε + |y| ^ ε)⁻¹ ≤ normalizedGreen (E.Z ω) β s y t x h ∧
    normalizedGreen (E.Z ω) β s y t x h ≤ C * (1 + |x| ^ ε + |y| ^ ε) :=
  normalizedGreenField_subpolynomial_bounds_ae Ω E.P E.W E.white E.Z E.chaos
/-- thm:rnreg (vi). Transfer the given field and noise. -/
theorem greenFunction_mild_unique : ∀ s y β : ℝ, β ≠ 0 →
    (∀ U : ℝ → ℝ → Ω → ℝ, (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
    U t x ω = greenFunction (E.Z ω) β s y t x h) →
    IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
      (fun t x _ => heatKernel (t - s) (x - y)) U) ∧ (∀ U : ℝ → ℝ → Ω → ℝ,
    IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
      (fun t x _ => heatKernel (t - s) (x - y)) U → ∀ (t : ℝ) (h : s < t) (x : ℝ),
    U t x =ᵐ[E.P] fun ω => greenFunction (E.Z ω) β s y t x h) ∧ (∀ U : ℝ → ℝ → Ω → ℝ,
    IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
      (fun t x _ => heatKernel (t - s) (x - y)) U →
    (∀ᵐ ω ∂E.P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Ioi s ×ˢ univ)) →
    ∀ᵐ ω ∂E.P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
    U t x ω = greenFunction (E.Z ω) β s y t x h) :=
  greenFunction_mild_characterization Ω E.P E.W E.white E.Z E.chaos
/-- prop:cov (i). Transfer the given field and noise. -/
theorem shift_covariance : ∀ (u z : ℝ) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
    ActsOnNoise E.P E.W θ (shiftFun u z) →
  ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
    normalizedGreen (E.Z (θ ω)) β (s + u) (y + z) (t + u) (x + z)
      ((add_le_add_iff_right u).mpr h) =
      normalizedGreen (E.Z ω) β s y t x h) ∧ (∀ (s y t x β : ℝ) (h : s < t),
      greenFunction (E.Z (θ ω)) β (s + u) (y + z) (t + u) (x + z)
      ((add_lt_add_iff_right u).mpr h) =
      greenFunction (E.Z ω) β s y t x h) :=
  greenFunction_and_normalizedGreen_shift_covariance Ω E.P E.W E.white E.Z E.chaos
/-- prop:cov (ii). Transfer the given field and noise. -/
theorem reflection_covariance :
    ∀ θ₁ θ₂ : Ω → Ω, MeasurePreserving θ₁ E.P E.P → MeasurePreserving θ₂ E.P E.P →
    ActsOnNoise E.P E.W θ₁ timeReflectionFun →
    ActsOnNoise E.P E.W θ₂ spaceReflectionFun →
  ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
    normalizedGreen (E.Z (θ₁ ω)) β (-t) x (-s) y (neg_le_neg h) =
      normalizedGreen (E.Z ω) β s y t x h ∧
    normalizedGreen (E.Z (θ₂ ω)) β s (-y) t (-x) h = normalizedGreen (E.Z ω) β s y t x h) ∧
    (∀ (s y t x β : ℝ) (h : s < t),
      greenFunction (E.Z (θ₁ ω)) β (-t) x (-s) y (neg_lt_neg h) =
        greenFunction (E.Z ω) β s y t x h ∧
      greenFunction (E.Z (θ₂ ω)) β s (-y) t (-x) h =
        greenFunction (E.Z ω) β s y t x h) :=
  greenFunction_and_normalizedGreen_reflection_covariance Ω E.P E.W E.white E.Z E.chaos
/-- prop:cov (iii). Transfer the given field and noise. -/
theorem shear_covariance : ∀ (r ν : ℝ) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
    ActsOnNoise E.P E.W θ (shearFun r ν) →
  ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
    normalizedGreen (E.Z (θ ω)) β s (y + ν * (s - r)) t (x + ν * (t - r)) h =
      normalizedGreen (E.Z ω) β s y t x h) ∧ (∀ (s y t x β : ℝ) (h : s < t),
    Real.exp (ν * (x - y) + ν ^ 2 * (t - s) / 2) *
      greenFunction (E.Z (θ ω)) β s (y + ν * (s - r)) t (x + ν * (t - r)) h =
      greenFunction (E.Z ω) β s y t x h) :=
  greenFunction_and_normalizedGreen_shear_covariance Ω E.P E.W E.white E.Z E.chaos
/-- prop:cov (iv). Transfer the given field and noise. -/
theorem scaling_covariance : ∀ (l : ℝ) (θ : Ω → Ω) (hl : 0 < l), MeasurePreserving θ E.P E.P →
    ActsOnNoise E.P E.W θ (dilationFun ⟨l ^ 2, pow_pos hl 2⟩ ⟨l, hl⟩) →
  ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
    normalizedGreen (E.Z (θ ω)) (β / Real.sqrt l) (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
      (mul_le_mul_of_nonneg_left h (sq_nonneg l)) =
      normalizedGreen (E.Z ω) β s y t x h) ∧ (∀ (s y t x β : ℝ) (h : s < t),
    l * greenFunction (E.Z (θ ω)) (β / Real.sqrt l) (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
      (mul_lt_mul_of_pos_left h (pow_pos hl 2)) =
      greenFunction (E.Z ω) β s y t x h) :=
  greenFunction_and_normalizedGreen_scaling_covariance Ω E.P E.W E.white E.Z E.chaos
/-- prop:cov (v). Transfer the given field and noise. -/
theorem negation_covariance : ∀ θ : Ω → Ω, MeasurePreserving θ E.P E.P →
    ActsOnNoise E.P E.W θ negationFun →
  ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
    normalizedGreen (E.Z (θ ω)) β s y t x h = normalizedGreen (E.Z ω) (-β) s y t x h) ∧
    (∀ (s y t x β : ℝ) (h : s < t),
      greenFunction (E.Z (θ ω)) β s y t x h = greenFunction (E.Z ω) (-β) s y t x h) :=
  greenFunction_and_normalizedGreen_negation_covariance Ω E.P E.W E.white E.Z E.chaos
/-- cor:stat. Transfer the given field and noise. -/
theorem terminal_shift_of_shear :
    ∀ (s t z : ℝ) (h : s < t) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
    ActsOnNoise E.P E.W θ (shearFun s (z / (t - s))) → ∀ᵐ ω ∂E.P, ∀ x y β : ℝ,
    normalizedGreen (E.Z (θ ω)) β s y t (x + z) h.le = normalizedGreen (E.Z ω) β s y t x h.le :=
  normalizedGreenField_terminal_shift_of_shear Ω E.P E.W E.white E.Z E.chaos
/-- cor:stat. Transfer the given field and noise. -/
theorem terminal_path_stationary : ∀ (s y t β : ℝ) (h : s < t) (Θ : ℝ → Ω → Ω),
    (∀ ν : ℝ, MeasurePreserving (Θ ν) E.P E.P) →
    (∀ ν : ℝ, ActsOnNoise E.P E.W (Θ ν) (shearFun s ν)) → IsStationaryPath E.P
    (fun ω => (⟨fun x => normalizedGreen (E.Z ω) β s y t x h.le,
      by unfold normalizedGreen; fun_prop⟩ : C(ℝ, ℝ))) :=
  normalizedGreenField_terminal_path_stationary_of_shears Ω E.P E.W E.white E.Z E.chaos
/-- thm:rnreg (iv). The common lower bound of D3 gives a positive ratio at every endpoint. -/
private theorem positive_ae :
    ∀ᵐ ω ∂E.P, ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < normalizedGreen (E.Z ω) β s y t x h := by
  -- A single realization has lower bounds for all time and temperature windows.
  filter_upwards [normalizedGreen_subpolynomial_ae E] with ω hω
  intro s y t x β h
  obtain ⟨T, hT⟩ := exists_gt (max |s| |t|)
  obtain ⟨B, hB⟩ := exists_gt |β|
  obtain ⟨C, hC, hb⟩ := hω T B 1 ((abs_nonneg s).trans_lt (max_lt_iff.mp hT).1)
    ((abs_nonneg β).trans_lt hB) one_pos
  -- The lower estimate on this box has strictly positive left side.
  have hl := (hb s y t x β h (abs_le.mp (max_lt_iff.mp hT).1.le)
    (abs_le.mp (max_lt_iff.mp hT).2.le) (abs_le.mp hB.le)).1
  exact lt_of_lt_of_le (by positivity) hl
/-- prop:IC. Intersect the initial-data event with simultaneous positivity. -/
theorem superposition_initial_conditions_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    (∀ μ ζ : Measure ℝ, (μ, ζ) ∈ admissiblePairs 4 → ∀ (s t β : ℝ) (h : s < t),
      0 < partition z β s t h μ ζ ∧ partition z β s t h μ ζ < ∞) ∧
    (∀ μ ζ : Measure ℝ, μ ∈ initialMeasures → ζ ∈ initialMeasures → ∀ (s t β : ℝ) (h : s < t),
      volume.withDensity (fun x => superposition z β s t x h μ) ∈ initialMeasures ∧
      volume.withDensity (fun y => terminalSuperposition z β s t y h ζ) ∈ initialMeasures) ∧
    (∀ (μ ζ : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ],
    μ ≠ 0 → ζ ≠ 0 → ∀ (s t : ℝ) (h : s < t), ENNReal.ofReal (1 / (2 * (t - s))) <
      explosionThreshold μ ζ →
      ∀ β : ℝ, partition z β s t h μ ζ = ∞) ∧
    (∀ μ ζ : Measure ℝ, μ ∈ initialMeasures → ζ ∈ initialMeasures →
    (∀ (s t x β : ℝ) (h : s < t), superposition z β s t x h μ < ∞ ∧
      terminalSuperposition z β s t x h ζ < ∞) ∧
    ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
    ∀ (α γ η : ℝ) (hα : α ∈ Ioo 0 (1 / 4)) (hγ : γ ∈ Ioo 0 (1 / 2)) (hη : η ∈ Ioo 0 1),
      solutionSeminorm (holderOrder hα (by norm_num)) (holderOrder hγ (by norm_num))
        (holderOrder hη le_rfl) (solutionBox T K δ B) (fun p => (forwardMass z μ p).toReal) < ∞ ∧
      solutionSeminorm (holderOrder hα (by norm_num)) (holderOrder hγ (by norm_num))
        (holderOrder hη le_rfl) (solutionBox T K δ B) (fun p => (backwardMass z ζ p).toReal) < ∞) ∧
    HasSemigroupLaw z ∧ HasFunctionTrace z ∧ HasMeasureTrace z := by
  have ha := GreensCDRP.superposition_initial_conditions_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- thm:jcont. Transfer by unpacking the same law, noise and field. -/
theorem superposition_continuous_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    (∀ (μ : InitialMeasure) (s t x β : ℝ) (h : s < t),
    0 < superposition z β s t x h μ.1 ∧ superposition z β s t x h μ.1 < ∞ ∧
    0 < terminalSuperposition z β s t x h μ.1 ∧ terminalSuperposition z β s t x h μ.1 < ∞) ∧
    (∀ (f : InitialFunction) (s t x β : ℝ) (h : s < t),
    0 < superposition z β s t x h (initialDensity f) ∧
    superposition z β s t x h (initialDensity f) < ∞ ∧
    0 < terminalSuperposition z β s t x h (initialDensity f) ∧
    terminalSuperposition z β s t x h (initialDensity f) < ∞) ∧ (∃ F G, IsMeasureFlow z F G ∧
      JointlyContinuous initialTopology initialTopology F ∧
      JointlyContinuous initialTopology initialTopology G) ∧ (∃ F G, IsDensityFlow z F G ∧
      JointlyContinuous initialTopology functionTopology F ∧
      JointlyContinuous initialTopology functionTopology G) ∧ (∃ F G, IsFunctionFlow z F G ∧
      JointlyContinuous functionTopology functionTopology F ∧
      JointlyContinuous functionTopology functionTopology G) := by
  simp only [IsMeasureFlow, IsDensityFlow, IsFunctionFlow, and_assoc]
  have ha := superposition_joint_continuous_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- cor:KPZ. Transfer by unpacking the same law, noise and field. -/
theorem height_continuous_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    (∀ (f : Height) (s t x β : ℝ) (h : s < t),
    0 < superposition z β s t x h (exponentialMeasure f.1 f.2.1.measurable) ∧
    superposition z β s t x h (exponentialMeasure f.1 f.2.1.measurable) < ∞) ∧
    ∃ F, IsHeightFlow z F ∧ JointlyContinuous heightTopology heightTopology F := by
  -- Reuse the positive finite masses on the continuity event at every spatial point.
  filter_upwards [positive_ae E,
    kpz_height_continuous_ae Ω E.P E.W E.white E.Z E.chaos] with ω hz hω
  obtain ⟨hm, F, heq, hdiag, hc⟩ := hω
  refine ⟨⟨_, hz⟩, rfl, hm, F, ⟨?_, hdiag⟩, hc⟩
  exact fun β f s t h => ⟨fun x => hm f s t x β h, heq β f s t h⟩
/-- prop:cons. Transfer by unpacking the same law, noise and field. -/
theorem height_preserves_slopes_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ lp lm β : ℝ, ∀ (f : ℝ → ℝ) (hf : f ∈ asymptoticSlopeClass lm lp),
    ∀ (s t : ℝ) (h : s < t),
    ∃ hforward hbackward,
      forwardHeight z β s t h f hf.1 hforward ∈ asymptoticSlopeClass lm lp ∧
      backwardHeight z β s t h f hf.1 hbackward ∈ asymptoticSlopeClass lm lp := by
  -- The two logarithms use the simultaneous two-sided mass estimates.
  filter_upwards [positive_ae E,
    kpz_height_preserves_asymptotic_slopes_ae Ω E.P E.W E.white E.Z E.chaos] with ω hz hω
  refine ⟨⟨_, hz⟩, rfl, fun lp lm β f hf s t h => ?_⟩
  obtain ⟨hm, hfwd, hbwd⟩ := hω lp lm β f hf s t h
  exact ⟨fun x => ⟨(hm x).1, (hm x).2.1⟩, fun x => (hm x).2.2, hfwd, hbwd⟩
/-- prop:polyexist (i). Transfer by unpacking the same law, noise and field. -/
theorem exists_unique_point_polymer_ae :
    ∀ᵐ ω ∂E.P, ∀ (s y t x β : ℝ) (h : s < t), ∃! Q : PathLaw s t,
    IsPointPolymer (E.Z ω) β s y t x h Q :=
  existsUnique_p2pPolymer_ae Ω E.P E.W E.white E.Z E.chaos
/-- prop:polyexist (ii). Transfer by unpacking the same law, noise and field. -/
theorem point_polymer_holder_endpoints_ae :
    ∀ᵐ ω ∂E.P, ∀ (β s y t x η : ℝ) (h : s < t), ∀ hη : η ∈ Ioo 0 (1 / 2), ∀ Q : PathLaw s t,
    IsPointPolymer (E.Z ω) β s y t x h Q → Q.toMeasure
      {X | pathHolderSeminorm (holderOrder hη (by norm_num)) X < ∞} = 1 ∧
    Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧ Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1
      := isP2PPolymer_holder_endpoints_ae Ω E.P E.W E.white E.Z E.chaos
/-- prop:polyexist (iii). Transfer by unpacking the same law, noise and field. -/
theorem point_polymer_conditional_segment_ae : ∀ᵐ ω ∂E.P, ∀ (β s y u₀ v₀ t x : ℝ)
    (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t) (Q : PathLaw s t),
    IsPointPolymer (E.Z ω) β s y t x (hsu.trans (huv.trans hvt)) Q → ∀ (Qseg : ℝ → ℝ
      → PathLaw u₀ v₀), (∀ a b : ℝ, IsPointPolymer (E.Z ω) β u₀ a v₀ b huv (Qseg a b)) →
    HasSegmentConditionalLaw hsu huv hvt Q Qseg := by
  -- Supply the measurability and bound of the segment test separately.
  filter_upwards [p2pPolymer_condExp_segment_ae Ω E.P E.W E.white E.Z E.chaos] with ω hω
  exact fun β s y u v t x h k l Q hQ L hL F hf => hω β s y u v t x h k l Q hQ L hL F hf.1 hf.2
/-- prop:polyexist (iv). Transfer by unpacking the same law, noise and field. -/
theorem continuous_point_polymer_ae : ∀ᵐ ω ∂E.P, ∀ (s t : ℝ) (h : s < t)
    (Q : ℝ × ℝ × ℝ → PathLaw s t), (∀ p : ℝ × ℝ × ℝ, IsPointPolymer (E.Z ω) p.2.2 s p.2.1 t p.1
      h (Q p)) → Continuous Q := continuous_p2pPolymer_ae Ω E.P E.W E.white E.Z E.chaos
/-- prop:m2mbasic (i). Transfer by unpacking the same law, noise and field. -/
theorem exists_unique_measure_polymer_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
    (hPair : (μ, ζ) ∈ admissiblePairs 4) (Q : ℝ → ℝ → PathLaw s t),
    (∀ y x : ℝ, IsPointPolymer z.val β s y t x h (Q y x)) → ∃ M : PathLaw s t,
    IsMeasurePolymer z β s t h μ ζ Q M ∧ (∀ M' : PathLaw s t,
    IsMeasurePolymer z β s t h μ ζ Q M' → M' = M) ∧
    ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
      ∃ hdenPos hdenFinite hpartitionField hstep,
      M.toMeasure.map (fun X i => X (τ i)) = mixedMarginal z β s t h μ ζ hPair τ hτ hs ht
          hdenPos hdenFinite hpartitionField hstep := by
  have ha := existsUnique_m2mPolymer_with_finiteDimLaw_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- prop:m2mbasic (ii). Transfer by unpacking the same law, noise and field. -/
theorem measure_polymer_holder_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (β s t η : ℝ) (h : s < t) (μ ζ : Measure ℝ),
    (μ, ζ) ∈ admissiblePairs 4 → ∀ hη : η ∈ Ioo 0 (1 / 2), ∀ M : PathLaw s t,
    IsMeasurePolymerLaw z β s t h μ ζ M → M.toMeasure
      {X | pathHolderSeminorm (holderOrder hη (by norm_num)) X < ∞} = 1 := by
  have ha := m2mPolymer_holder_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- prop:m2mbasic (iii). Transfer by unpacking the same law, noise and field. -/
theorem measure_polymer_dirac_endpoints_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (β s t x y : ℝ) (h : s < t) (μ ζ : InitialMeasure)
    (forward backward : PathLaw s t), IsMeasurePolymerLaw z β s t h (dirac y) ζ.1 forward →
    IsMeasurePolymerLaw z β s t h μ.1 (dirac x) backward →
    forward.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
    backward.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 := by
  have ha := m2mPolymer_dirac_endpoints_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- prop:m2mbasic (iv). Transfer by unpacking the same law, noise and field. -/
theorem measure_polymer_conditional_segment_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (β s u₀ v₀ t : ℝ) (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t)
    (μ ζ : Measure ℝ), (μ, ζ) ∈ admissiblePairs 4 → ∀ M : PathLaw s t,
    IsMeasurePolymerLaw z β s t (hsu.trans (huv.trans hvt)) μ ζ M →
    ∀ (Qseg : ℝ → ℝ → PathLaw u₀ v₀),
    (∀ a b : ℝ, IsPointPolymer z.val β u₀ a v₀ b huv (Qseg a b)) →
    HasSegmentConditionalLaw hsu huv hvt M Qseg := by
  have ha := m2mPolymer_condExp_segment_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω
  -- Apply the same bounded Borel test inside every conditional bridge.
  refine ⟨⟨_, hz⟩, rfl, ?_⟩
  exact fun β s u v t h k l μ ζ hp M hm Q hQ F hf =>
    hω β s u v t h k l μ ζ hp M hm Q hQ F hf.1 hf.2
/-- prop:m2mbasic (v). Transfer by unpacking the same law, noise and field. -/
theorem measure_polymer_variation_le_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (β s t : ℝ) (h : s < t) (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ)
    (h₁ : (μ₁, ζ₁) ∈ admissiblePairs 4) (h₂ : (μ₂, ζ₂) ∈ admissiblePairs 4) (M₁ M₂ : PathLaw s t),
    IsMeasurePolymerLaw z β s t h μ₁ ζ₁ M₁ →
    IsMeasurePolymerLaw z β s t h μ₂ ζ₂ M₂ →
    0 < (partition z β s t h μ₁ ζ₂) ∧ pathVariation M₁ M₂ / 2 ≤
      variationBound z β s t h μ₁ ζ₁ μ₂ ζ₂ h₁ h₂ := by
  have ha := m2mPolymer_totalVariation_div_two_le_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- thm:polyreg (i). Transfer by unpacking the same law, noise and field. -/
theorem continuous_measure_polymer_dirac_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (s t : ℝ) (h : s < t) (backward forward : ℝ × ℝ × InitialMeasure → PathLaw s t),
    (∀ p : ℝ × ℝ × InitialMeasure,
      IsMeasurePolymerLaw z p.1 s t h p.2.2.1 (dirac p.2.1) (backward p)) →
    (∀ p : ℝ × ℝ × InitialMeasure,
      IsMeasurePolymerLaw z p.1 s t h (dirac p.2.1) p.2.2.1 (forward p)) →
    Continuous backward ∧ Continuous forward := by
  have ha := continuous_m2mPolymer_dirac_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- thm:polyreg (ii). Transfer by unpacking the same law, noise and field. -/
theorem tendsto_path_variation_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (μn : ℕ → InitialMeasure) (μ : InitialMeasure), Tendsto μn atTop (𝓝 μ) →
    TendstoVaguely (fun n => endpointVariation (μn n) μ) 0 → ∀ (s t β : ℝ) (h : s < t),
    ∀ (x y : ℝ) (backward_n forward_n : ℕ → PathLaw s t) (backward forward : PathLaw s t),
    (∀ n : ℕ, IsMeasurePolymerLaw z β s t h (μn n).1 (dirac x) (backward_n n)) →
    IsMeasurePolymerLaw z β s t h μ.1 (dirac x) backward →
    (∀ n : ℕ, IsMeasurePolymerLaw z β s t h (dirac y) (μn n).1 (forward_n n)) →
    IsMeasurePolymerLaw z β s t h (dirac y) μ.1 forward →
    Tendsto (fun n => pathVariation (backward_n n) backward) atTop (𝓝 0) ∧
    Tendsto (fun n => pathVariation (forward_n n) forward) atTop (𝓝 0) := by
  have ha := m2mPolymer_totalVariation_tendsto_of_icm_tendsto_of_formalTV_tendstoVaguely_ae
    Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- thm:polyreg (iii). Supply measurability and the uniform bound from B_b(ℝ). -/
theorem continuous_interior_expectation_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (r : ℝ) (μ ζ : InitialMeasure) (f : ℝ → ℝ), IsBoundedBorelTest f →
    ∀ (forward backward : (p : Interior r) → PathLaw p.1.2.1 p.1.2.2.1),
    (∀ p : Interior r, IsMeasurePolymerLaw z p.1.1 p.1.2.1 p.1.2.2.1
      (p.2.1.trans p.2.2) (dirac p.1.2.2.2) ζ.1 (forward p)) →
    (∀ p : Interior r, IsMeasurePolymerLaw z p.1.1 p.1.2.1 p.1.2.2.1
      (p.2.1.trans p.2.2) μ.1 (dirac p.1.2.2.2) (backward p)) →
    (∀ p : Interior r, Integrable (observe f ⟨r, p.2.1.le, p.2.2.le⟩) (forward p).toMeasure ∧
    Integrable (observe f ⟨r, p.2.1.le, p.2.2.le⟩) (backward p).toMeasure) ∧
    Continuous (fun p : Interior r => ∫ X, observe f ⟨r, p.2.1.le, p.2.2.le⟩ X ∂(forward
      p).toMeasure) ∧
    Continuous (fun p : Interior r => ∫ X, observe f ⟨r, p.2.1.le, p.2.2.le⟩ X ∂(backward
      p).toMeasure) := by
  have ha := continuous_m2mPolymer_integral_eval_interior_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using
    ⟨⟨_, hz⟩, rfl, fun r μ ζ f hf => hω r μ ζ f hf.1 hf.2⟩
/-- thm:polyreg (iv). Supply continuity and compact support from C_c(ℝ,ℝ). -/
theorem continuous_boundary_expectation_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (r : ℝ) (μ ζ : InitialMeasure) (f : ℝ → ℝ), IsContinuousCompactlySupportedTest f →
    (∀ (t : ℝ) (hrt : r ≤ t), ∀ (forward : (p : ForwardBoundary r t) → PathLaw p.1.2.1 t),
    (∀ p : ForwardBoundary r t, IsMeasurePolymerLaw z p.1.1 p.1.2.1 t p.2.2
      (dirac p.1.2.2) ζ.1 (forward p)) →
    (∀ p : ForwardBoundary r t, Integrable (observe f ⟨r, p.2.1, hrt⟩) (forward p).toMeasure) ∧
    Continuous (fun p : ForwardBoundary r t => ∫ X, observe f ⟨r, p.2.1, hrt⟩ X ∂(forward
      p).toMeasure)) ∧
    (∀ (s : ℝ) (hsr : s ≤ r), ∀ (backward : (p : BackwardBoundary s r) → PathLaw s p.1.2.1),
    (∀ p : BackwardBoundary s r, IsMeasurePolymerLaw z p.1.1 s p.1.2.1 p.2.2
      μ.1 (dirac p.1.2.2) (backward p)) →
    (∀ p : BackwardBoundary s r, Integrable (observe f ⟨r, hsr, p.2.1⟩) (backward p).toMeasure) ∧
    Continuous (fun p : BackwardBoundary s r => ∫ X, observe f ⟨r, hsr, p.2.1⟩ X ∂(backward
      p).toMeasure)) := by
  have ha := continuous_m2mPolymer_integral_eval_boundary_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using
    ⟨⟨_, hz⟩, rfl, fun r μ ζ f hf => hω r μ ζ f hf.1 hf.2⟩
/-- thm:strpos. Transfer by unpacking the same law, noise and field. -/
theorem greenFunction_strict_total_positivity_ae : ∀ᵐ ω ∂E.P, IsStrictlyTotallyPositive (E.Z ω) :=
  GreensCDRP.greenFunction_strict_total_positivity_ae Ω E.P E.W E.white E.Z E.chaos
/-- prop:stochmon. Transfer by unpacking the same law, noise and field. -/
theorem polymer_stochastic_monotonicity_ae : ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
    ∀ (s t : ℝ) (h : s < t) (β x₁ x₂ : ℝ), x₁ < x₂ →
    ∀ y₁ y₂ : ℝ, y₁ < y₂ → ∀ (μ ζ : InitialMeasure) (F₁ F₂ B₁ B₂ : PathLaw s t),
    IsMeasurePolymerLaw z β s t h (dirac y₁) ζ.1 F₁ →
    IsMeasurePolymerLaw z β s t h (dirac y₂) ζ.1 F₂ →
    IsMeasurePolymerLaw z β s t h μ.1 (dirac x₁) B₁ →
    IsMeasurePolymerLaw z β s t h μ.1 (dirac x₂) B₂ →
    IsStochasticallyDominated F₁.toMeasure F₂.toMeasure ∧ IsStochasticallyDominated B₁.toMeasure
      B₂.toMeasure := by
  have ha := GreensCDRP.polymer_stochastic_monotonicity_ae Ω E.P E.W E.white E.Z E.chaos
  filter_upwards [positive_ae E, ha] with ω hz hω using ⟨⟨_, hz⟩, rfl, hω⟩
/-- eq:rnHolder. Transfer the given field and noise. -/
theorem fixed_holder_moment_le : ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Ioo 0 (1 / 14 - 4 / p))
    (hγ : γ ∈ Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) (β T K : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K),
    (∫⁻ ω, fixedSeminorm (E.Z ω) (temporalExponent hp (b := 1 / 14) (by norm_num) hα)
      (spatialExponent hp hγ) (radius hT) (radius hK) β ^ p ∂E.P) ≤
      ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p) *
        momentEnvelope E.P E.Z (4 * p) (horizon (zero_le_one.trans hT)) β ^ (1 / 4 : ℝ) := by
  intro p α γ hp hα hγ
  obtain ⟨C, hC, h⟩ := normalizedGreenField_holder_moment_le_fixed_inverse_temperature_v2
      p α γ hp hα hγ
  exact ⟨C, hC, fun {_} _ E => h _ E.P E.W E.white E.Z E.chaos⟩
/-- eq:rnHoldergap. Transfer the given field and noise. -/
theorem gap_holder_moment_le : ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Ioo 0 (1 / 4 - 4 / p))
    (hγ : γ ∈ Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω)
    (β T K δ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hδ : δ ∈ Ioo 0 1),
    (∫⁻ ω, gapSeminorm (E.Z ω) (temporalExponent hp (b := 1 / 4) (by norm_num) hα)
      (spatialExponent hp hγ) (radius hT) (radius hK) ⟨δ, hδ.1⟩ β ^ p ∂E.P) ≤
      ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p * δ ^ (-3 * p / 2)) *
        momentEnvelope E.P E.Z (3 * p / 2) (horizon (zero_le_one.trans hT)) β ^ (2 / 3 : ℝ) := by
  intro p α γ hp hα hγ
  obtain ⟨C, hC, h⟩ :=
    normalizedGreenField_holder_moment_le_fixed_inverse_temperature_of_pos_time_gap_v2
      p α γ hp hα hγ
  exact ⟨C, hC, fun {_} _ E => h _ E.P E.W E.white E.Z E.chaos⟩
/-- cor:growth (i)–(ii). Transfer the given field and noise. -/
theorem power_sup_moments_le : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω)
    (T K B : ℝ) (hT : 1 < T) (hK : 1 < K) (hB : 1 < B),
    (∫⁻ ω, windowPowerSup (E.Z ω) p (strictRadius hT) (strictRadius hK) (strictRadius hB) ∂E.P) ≤
    ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) ∧
    (∫⁻ ω, windowPowerSup (E.Z ω) (-p) (strictRadius hT) (strictRadius hK) (strictRadius hB)
      ∂E.P) ≤ ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) * K ^ (3 * p)) *
      momentEnvelope E.P E.Z (-8 * p) (horizon (zero_lt_one.trans hT).le) (2 * B) ^ (1 / 4 : ℝ) ∧
    ∀ β : ℝ,
    (∫⁻ ω, fixedTemperaturePowerSup (E.Z ω) p (strictRadius hT) (strictRadius hK) β ∂E.P) ≤
      ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
        momentEnvelope E.P E.Z p (horizon (zero_lt_one.trans hT).le) β ∧
    (∫⁻ ω, fixedTemperaturePowerSup (E.Z ω) (-p) (strictRadius hT) (strictRadius hK) β ∂E.P) ≤
      ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
        momentEnvelope E.P E.Z (-8 * p) (horizon (zero_lt_one.trans hT).le) β ^ (1 / 4 : ℝ) *
        momentEnvelope E.P E.Z (2 * p) (horizon (zero_lt_one.trans hT).le) β ^ (3 / 2 : ℝ) := by
  obtain ⟨p₀, hp₀, h⟩ := normalizedGreenField_sup_and_reciprocal_sup_moments_le_v2
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  obtain ⟨C, hC, hC'⟩ := h p hp
  exact ⟨C, hC, fun {_} _ E => hC' _ E.P E.W E.white E.Z E.chaos⟩
/-- cor:growth (iii)–(iv). Transfer by unpacking the same law, noise and field. -/
theorem growth_and_holder_ae : ∀ᵐ ω ∂E.P, ∀ T B : ℝ, 0 < T → 0 < B →
    Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      windowSup (E.Z ω) T K B) atTop (𝓝 0) ∧
    Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      windowReciprocalSup (E.Z ω) T K B) atTop (𝓝 0) ∧
    ∀ (α γ η : ℝ) (hα : α ∈ Ioo 0 (1 / 4)) (hγ : γ ∈ Ioo 0 (1 / 2)) (hη : η ∈ Ioo 0 1),
    Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
      windowSeminorm (E.Z ω) T K B (1 / K) (holderOrder hα (by norm_num))
        (holderOrder hγ (by norm_num)) (holderOrder hη le_rfl)) atTop (𝓝 0) :=
  normalizedGreenField_growth_and_holder_ae Ω E.P E.W E.white E.Z E.chaos

end GreensCDRP.GreensFunction.Reading.Transfer
