module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import PathLaws.Frozen.KS.PairAttraction.PinnedPairEvolution
public import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackDensity
public import PathLaws.Frozen.KS.PairAttraction.PullbackPair
public import PathLaws.Frozen.KS.PairAttraction.ForwardPair
public import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianWeight
public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin

import PathLaws.Provider.KS.PairAttraction.PairAttractionAux
import PathLaws.Provider.KS.PairAttraction.JointStationarityAux
import PathLaws.Provider.KS.PairAttraction.PairPullbackLimitAux
import PathLaws.Frozen.KS.PairAttraction.PinnedPairIdentDistribIffExp
import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackRatio
import PathLaws.Frozen.KS.Spaces.YBorel
import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowth
import KPZErgodicity.Frozen.Main.GenericSpeed.SpatialSlopePoint
import KPZErgodicity.Frozen.Main.LineLimit.LineBusemannLimitFixedSlope
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZHorizon.Frozen.SHE.InvariantLaw.SheInvariantLawUnique
import KPZHorizon.Frozen.SHE.BusemannHorizon.SheBusemannHorizonLaw
import KPZHorizon.SemiDiscrete
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.Noise.SigmaBasic
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelSemigroupAux
import KPZInvariance.SettingAux
import KPZErgodicity.Proofs.RealizationTransfer.Dual
import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatumMemInitialDataClassIff
import KPZErgodicity.Frozen.Main.GreenReconstruction.ExistsOriginalNoiseBusemann
import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
import HermiteSobolev.Frozen.Gaussian.ExistsUniqueCanonicalLaw
import HermiteSobolev.Frozen.Gaussian.ExistsWhiteNoiseExtension
import HermiteSobolev.Frozen.Space.ExistsUniqueInclusion
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP HermiteSobolev KPZErgodicity KPZHorizon MeasureTheory PathLaws.Queues
  ProbabilityTheory Set Topology ProjectedFeller
open scoped ENNReal Topology PathLaws.KS.SpaceInstances PathLaws.KS.ProjectedFeller PathLaws.KS.PairAttractionInstances

private noncomputable def affineState (lam : ℝ) : HeightState := by
  let f : C(ℝ, ℝ) := ⟨fun x => lam * x, continuous_const.mul continuous_id⟩
  have hBound (x : ℝ) : f x ≤ 0 + |lam| * |x| := by
    change lam * x ≤ 0 + |lam| * |x|
    rw [zero_add, ← abs_mul]
    exact le_abs_self _
  exact ⟨⟨f, f.continuous, fun a ha =>
    (KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 |lam| hBound a ha).lintegral_lt_top⟩,
    mul_zero _⟩

private theorem affineState_slopes (lam : ℝ) :
    Tendsto (fun x : ℝ => (affineState lam).1.1 x / x) atTop (𝓝 lam) ∧
    Tendsto (fun x : ℝ => (affineState lam).1.1 x / x) atBot (𝓝 lam) := by
  exact ⟨tendsto_const_nhds.congr' ((eventually_ne_atTop (0 : ℝ)).mono
    fun x hx => (mul_div_cancel_right₀ lam hx).symm),
    tendsto_const_nhds.congr' ((eventually_ne_atBot (0 : ℝ)).mono
      fun x hx => (mul_div_cancel_right₀ lam hx).symm)⟩

-- On a spatial ray the anchored absolute error is the distance to the signed slope.
private theorem slope_of_anchored_spatial_growth (b : ContinuousCocycle) (lam : ℝ)
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : SpatialSlopePoint => |x.1|) atTop) (𝓝 0))
    (l : Filter ℝ) (hne : ∀ᶠ x in l, x ≠ 0)
    (habs : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x : ℝ => b ((0, 0), (0, x)) / x) l (𝓝 lam) := by
  let l' : Filter SpatialSlopePoint := comap Subtype.val l
  have hval : Tendsto (fun x : SpatialSlopePoint => x.1) l' l := tendsto_comap
  have herr := hgrowth.mono_left (tendsto_comap_iff.mpr (habs.comp hval))
  have hdist : Tendsto (fun x : SpatialSlopePoint => |b ((0, 0), (0, x.1)) / x.1 - lam|)
      l' (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herr
    rw [ENNReal.toReal_zero] at ht
    refine ht.congr fun x => ?_
    dsimp [busemannAnchoredSpatialGrowthError]
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc
      _ = |(b ((0, 0), (0, x.1)) - lam * x.1) / x.1| := by rw [abs_div, div_eq_inv_mul]
      _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ x.2]
  apply (tendsto_comap'_iff (i := (Subtype.val : SpatialSlopePoint → ℝ))
    (by rw [Subtype.range_coe_subtype]; exact hne)).mp
  exact (tendsto_iff_dist_tendsto_zero).mpr
    (by simpa only [Real.dist_eq, Function.comp_def] using hdist)

private theorem pullback_limit_coordinate_eq
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (lam : ℝ) (b : SignedCocycle) (he : lam ∈ equalSignDomain b) (v : HeightState)
    (hline : is_line_busemann_limit z b ⟨lam, he⟩ (heightStationaryDatum (affineState lam).1))
    (hlim : Tendsto (fun T : Ioi (0 : ℝ) =>
      spatialCenterPinned 0 (H ((affineState lam).1, ⟨(-T.1, 0), neg_nonpos.mpr T.2.le⟩)))
      atTop (𝓝 v)) :
    ∀ x : ℝ, v.1.1 x = b lam .minus ((0, 0), (0, x)) := by
  intro x
  let r (T : Ioi (0 : ℝ)) : AppendixC.NonpositiveTime := ⟨-T.1, neg_nonpos.mpr T.2.le⟩
  have hr : Tendsto (fun T => (r T).1) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_Ioi_atTop.mp tendsto_id)
  let u (T : Ioi (0 : ℝ)) :=
    normalizedPullbackDensity H (affineState lam).1 (r T) (neg_lt_zero.mpr T.2) x
  have hpoint : Tendsto u atTop (𝓝 (Real.exp (v.1.1 x))) :=
    ((Real.continuous_exp.comp ((continuous_height_eval x).comp continuous_subtype_val)).tendsto
      v).comp hlim
  -- The line limit identifies the same density value at each spatial point.
  have hB : Tendsto u atTop (𝓝 (Real.exp (b lam .minus ((0, 0), (0, x))))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := |x| + 1
    obtain ⟨A, _, hA⟩ := hline C ε (by dsimp [C]; positivity) hε
    filter_upwards [hr.eventually (eventually_le_atBot A)] with T hT
    have hbox : ((0, 0), (0, x)) ∈ ratioEndpointBox C := by
      simp only [ratioEndpointBox, mem_ofPred_eq, abs_zero]
      exact ⟨by dsimp [C]; positivity, by dsimp [C]; positivity, by dsimp [C]; positivity,
        le_add_of_nonneg_right zero_le_one⟩
    obtain ⟨w, hw, hnear⟩ := hA (r T) hT _ hbox
    have heq := line_source_ratio_unique z _ (r T) x (u T) w
      (normalized_pullback_ratio z H hH (affineState lam).1 (r T) (neg_lt_zero.mpr T.2) x) hw
    simpa only [heq, Real.dist_eq, unsignedBusemann] using hnear
  exact Real.exp_injective (tendsto_nhds_unique hpoint hB)

private theorem pair_limit_slopes
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (θ : Ioi (0 : ℝ)) (F : Ω → HeightState × HeightState)
    (hlim : ∀ᵐ ω ∂P, ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω)))
    (ι : Inclusion) (Q : CanonicalMeasure ι) (W₀ : SpaceTimeNoise HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise Q.1 W₀) (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : NormalizedGreenField HDual) (hZ₀ : IsNormalizedGreenField Q.1 W₀ Z₀)
    (B : HDual → SignedCocycle) (hB : is_original_noise_busemann Q.1 W₀ Z₀ B) :
    ∀ᵐ ω ∂P, ((F ω).1.1, (F ω).2.1) ∈ Y θ := by
  obtain ⟨π, hπ, hnoise⟩ := KPZErgodicity.RealizationTransfer.Proofs.raw_noise_factor
    P W hW ι Q W₀ hW₀ hrecall
  have hgreen :=
    KPZErgodicity.RealizationTransfer.Proofs.green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  -- Transfer the fixed-direction line event and the signed slopes through the same noise factor.
  have hcanonical (lam : ℝ) :
      ∀ᵐ ω ∂completedMeasure Q.1, (∃ he : lam ∈ equalSignDomain (B ω),
        ∀ f ∈ AppendixC.initialDataClass lam, is_line_busemann_limit (Z₀ ω) (B ω) ⟨lam, he⟩ f) ∧
        Tendsto (fun x : ℝ => B ω lam .minus ((0, 0), (0, x)) / x) atTop (𝓝 lam) ∧
        Tendsto (fun x : ℝ => B ω lam .minus ((0, 0), (0, x)) / x) atBot (𝓝 lam) := by
    let : MeasurableSpace HDual := completedSigma Q.1
    let : IsProbabilityMeasure (completedMeasure Q.1) := ⟨Q.2.1.measure_univ⟩
    obtain ⟨E, hE, hfull, hline⟩ :=
      line_busemann_limit_fixed_slope ι Q W₀ hW₀ hrecall Z₀ hZ₀ B hB lam
    have hEae : ∀ᵐ ω ∂completedMeasure Q.1, ω ∈ E := (mem_ae_iff_prob_eq_one hE).mpr hfull
    -- The anchored Busemann growth at time zero gives the signed slope on each ray.
    have hgrowth := busemann_anchored_spatial_growth ι Q W₀ hW₀ hrecall Z₀ hZ₀ B hB
    filter_upwards [hEae, hgrowth] with ω hω hg
    have hshape := hg 0 lam .minus
    exact ⟨hline ω hω,
      slope_of_anchored_spatial_growth _ lam hshape atTop
        (eventually_ne_atTop 0) tendsto_abs_atTop_atTop,
      slope_of_anchored_spatial_growth _ lam hshape atBot
        (eventually_ne_atBot 0) tendsto_abs_atBot_atTop⟩
  have hs (lam : ℝ) := hπ.quasiMeasurePreserving.ae (hcanonical lam)
  let p := (affineState (-θ.1), affineState θ.1)
  have hp : (p.1.1, p.2.1) ∈ Y θ :=
    ⟨(affineState_slopes _).1, (affineState_slopes _).2,
      (affineState_slopes _).1, (affineState_slopes _).2⟩
  filter_upwards [hlim, hH, hgreen, hs (-θ.1), hs θ.1] with ω hl hphysical hz hm hp'
  obtain ⟨⟨hem, hlm⟩, hmt, hmb⟩ := hm
  obtain ⟨⟨hep, hlp⟩, hpt, hpb⟩ := hp'
  have hdatum (lam : ℝ) (hne : lam ≠ 0) :=
    height_stationary_datum_mem (affineState lam).1 lam hne
      (affineState_slopes lam).1 (affineState_slopes lam).2
  have hml := hlm _ (hdatum (-θ.1) (neg_ne_zero.mpr θ.2.ne'))
  have hpl := hlp _ (hdatum θ.1 θ.2.ne')
  change Z ω = Z₀ (π ω) at hz
  rw [← hz] at hml hpl
  have hconv := hl _ hp
  have hmconv := (continuous_fst.tendsto (F ω)).comp hconv
  have hpconv := (continuous_snd.tendsto (F ω)).comp hconv
  have hminus := pullback_limit_coordinate_eq (Z ω) (H ω) hphysical (-θ.1) _ hem (F ω).1
    hml hmconv
  have hplus := pullback_limit_coordinate_eq (Z ω) (H ω) hphysical θ.1 _ hep (F ω).2
    hpl hpconv
  exact ⟨hmt.congr fun x => by rw [hminus], hmb.congr fun x => by rw [hminus],
    hpt.congr fun x => by rw [hplus], hpb.congr fun x => by rw [hplus]⟩

private theorem coordinateDensity_mem_static
    (p : State (coordinateCenter (N := 2))) (i : Fin 2) (lam : ℝ) (hne : lam ≠ 0)
    (hplus : Tendsto (fun x : ℝ => (p.1 i).1 x / x) atTop (𝓝 lam))
    (hminus : Tendsto (fun x : ℝ => (p.1 i).1 x / x) atBot (𝓝 lam)) :
    coordinateDensity p i ∈ sheStaticInitialDataClass lam := by
  have hm : Measurable (coordinateDensity p i) :=
    (Real.continuous_exp.comp (p.1 i).2.1).measurable.subtype_mk
  have hlog : AppendixC.locally_bounded_log (coordinateDensity p i) := by
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image (p.1 i).2.1.abs).isBounded.bddAbove
    refine ⟨M, fun x hx => ?_⟩
    simpa only [coordinateDensity, Real.log_exp] using hM ⟨x, hx, rfl⟩
  have hd := height_stationary_datum_mem (p.1 i) lam hne hplus hminus
  obtain ⟨hpos, hneg, hzero⟩ :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff lam _ hm hlog).mp hd
  refine ⟨hm, fun K hK => ?_, hpos, hneg, hzero⟩
  obtain ⟨M, hM⟩ := hlog K hK
  exact ⟨M, fun x hx => (le_abs_self _).trans (hM x hx)⟩

private theorem horizon_density_comp_scaled
    (lam : Fin 2 → ℝ) (F : HorizonPath) :
    horizonExpProjection unitTemperature lam (horizonHeightScaledPath unitTemperature F) =
      horizonExpProjection unitTemperature lam F := by
  ext x i
  simp [horizonExpProjection, PathLaws.WholeLine.bundleProfiles, expProfile,
    horizonHeightScaledPath, unitTemperature]

private theorem horizon_density_of_busemann
    (ι : Inclusion) (Q : CanonicalMeasure ι) (W : SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise Q.1 W) (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual) (hZ : IsNormalizedGreenField Q.1 W Z)
    (B : HDual → SignedCocycle) (hB : is_original_noise_busemann Q.1 W Z B)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law unitTemperature μ) (lam : Fin 2 → ℝ) :
    @HasLaw HDual C(ℝ, Fin 2 → ℝ) (completedSigma Q.1) inferInstance
      (fun ω => sheBusemannDensityTuple unitTemperature lam (B ω))
      (μ.map (horizonExpProjection unitTemperature lam)) (completedMeasure Q.1) := by
  let : MeasurableSpace HDual := completedSigma Q.1
  obtain ⟨U, _, heq, hlaw⟩ :=
    she_busemann_horizon_law ι Q W hW hrecall Z hZ unitTemperature μ hμ B hB
  have h := hlaw.comp (measurable_horizonExpProjection unitTemperature lam)
  have hout : (horizonExpProjection unitTemperature lam ∘ U) =ᵐ[completedMeasure Q.1]
      fun ω => sheBusemannDensityTuple unitTemperature lam (B ω) := by
    filter_upwards [heq] with ω hω
    ext x i
    change Real.exp (1 * (U ω).1 (lam i) x) =
      Real.exp (sheScaledBusemann unitTemperature (B ω) (lam i) .plus ((0, 0), (0, x)))
    rw [one_mul, hω]
    simp only [sheBusemannHorizonProfiles, unitTemperature, one_mul]
    rfl
  refine ⟨h.aemeasurable_fst.congr hout, ?_⟩
  rw [← Measure.map_congr hout, h.map_eq]
  exact Measure.map_congr (Eventually.of_forall (horizon_density_comp_scaled lam))

/-- Dunlap–Sørensen Proposition 2.11 (`prop:spatially-homog-convergence`,
`eq:convergetofbar`), with KS-E13–14. The common pullback limit and every forward weak
limit from 𝒴(θ) have law ν_θ. Occupation limits give projected Feller invariance.
Anchored Busemann growth (`bus:exp'`) gives the signed slopes, and KH `thm:SHE_Buse_unique`
identifies the invariant density law with the Brownian queue law. -/
theorem pair_attraction_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ (F : Ω → HeightState × HeightState) (Q : ProbabilityMeasure (HeightState × HeightState)),
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
      HasLaw F Q.1 P ∧ Q.1 = nuTheta θ ∧
      (∀ᵐ ω ∂P, ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω))) ∧
      ∀ p ∈ Y θ, ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
        (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
        Tendsto L atTop (𝓝 Q) := by
  -- One pulled-back pair supplies the forward weak limit for every admissible start.
  obtain ⟨F, Q, mF, hF, hpullback, hforward⟩ := pair_forward_weak_limit θ P W hW Z hZ H hH
  refine ⟨F, Q, mF, hF, ?_, hpullback, hforward⟩
  let p := (affineState (-θ.1), affineState θ.1)
  have hp : (p.1.1, p.2.1) ∈ Y θ :=
    ⟨(affineState_slopes _).1, (affineState_slopes _).2,
      (affineState_slopes _).1, (affineState_slopes _).2⟩
  obtain ⟨L, hL, hlim⟩ := hforward _ hp
  have hInvariant := pair_forward_limit_invariant P W hW Z hZ H hH p L Q hL hlim
  -- The canonical Busemann realization gives both signed slopes, and supplies
  -- the reference joint density law for the KH uniqueness theorem.
  obtain ⟨j, hj, _⟩ := exists_unique_inclusion
  let ι : Inclusion := ⟨j, hj⟩
  obtain ⟨P₀, hP₀, _⟩ := exists_unique_canonical_law ι
  let Q₀ : CanonicalMeasure ι := ⟨P₀, hP₀⟩
  let : IsProbabilityMeasure Q₀.1 := hP₀.1
  obtain ⟨W₀, hW₀', hrecall⟩ := exists_white_noise_extension ι Q₀
  have hW₀ := (hermiteSobolev_isWhiteNoise_iff Q₀.1 W₀).mp hW₀'
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.exists_regular_normalizedGreenField HDual Q₀.1 W₀ hW₀
  obtain ⟨B, hB⟩ := KPZErgodicity.exists_original_noise_busemann ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀
  have hslopes := pair_limit_slopes P W hW Z hZ H hH θ F hpullback
    ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀ B hB
  have hQslopes : ∀ᵐ p ∂Q.toMeasure, (p.1.1, p.2.1) ∈ Y θ := by
    exact (hF.ae_iff (measurableSet_setOfPred.mp ((Y_borel θ).preimage
      (measurable_subtype_coe.prodMap measurable_subtype_coe)))).mp hslopes
  -- Independently sample an invariant initial state and a regular noise realization.
  let Q' := Q.map pairStateHomeomorph.symm
  let S := physicalSamples P Z
  let m := (regularSampleLaw P Z W hW hZ : Measure S)
  let R := Q'.toMeasure.prod m
  let noiseSample (p : State (coordinateCenter (N := 2)) × S) := p.2.1
  have hn : MeasurePreserving noiseSample R P :=
    (show MeasurePreserving (Subtype.val : S → Ω) m P from
      ⟨measurable_subtype_coe, map_regularSampleLaw_subtype P W hW Z hZ⟩).comp
      measurePreserving_snd
  let W' : SpaceTimeNoise _ := fun f => W f ∘ noiseSample
  let Z' := Z ∘ noiseSample
  have hW' : GreensCDRP.IsWhiteNoise R W' := isWhiteNoise_comp_measurePreserving hn hW
  have hZ' : IsNormalizedGreenField R W' Z' := isNormalizedGreenField_comp_measurePreserving hn hZ
  have hpair : HasLaw (pairStateHomeomorph ∘ Prod.fst : _ × S → _) Q.toMeasure R := by
    have hmap : Q'.toMeasure.map pairStateHomeomorph = Q.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_map pairStateHomeomorph.continuous.measurable
          pairStateHomeomorph.symm.continuous.measurable]
      simp only [Homeomorph.self_comp_symm, Measure.map_id]
    exact (show HasLaw pairStateHomeomorph Q.toMeasure Q'.toMeasure from
      ⟨pairStateHomeomorph.continuous.measurable.aemeasurable, hmap⟩).comp
      measurePreserving_fst.hasLaw
  obtain ⟨μ, lam, hlam, hμ, hqueue⟩ := exists_ks_horizon_density_law θ
  let g : (State (coordinateCenter (N := 2)) × S) → Fin 2 → ℝ → AppendixC.PositiveReal :=
    coordinateDensity ∘ Prod.fst
  have hEval (i : Fin 2) :
      Measurable (fun p : (State (coordinateCenter (N := 2)) × S) × ℝ => g p.1 i p.2) := by
    apply Measurable.subtype_mk
    have hm : Measurable (fun p : (State (coordinateCenter (N := 2)) × S) × ℝ =>
        expPinnedPair (pairStateHomeomorph p.1.1) p.2 i) :=
      (measurable_pi_apply i).comp (continuous_eval.measurable.comp
        ((measurable_coordinateDensity_path.comp
        (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    simpa only [g, Function.comp_apply, expPinnedPair_coordinate, coordinateDensity] using hm
  have hclass : ∀ᵐ p ∂ R, ∀ i, g p i ∈ sheStaticInitialDataClass (lam.1 i) := by
    have h := hpair.ae_iff (measurableSet_setOfPred.mp ((Y_borel θ).preimage
      (measurable_subtype_coe.prodMap measurable_subtype_coe)))
    filter_upwards [h.mpr hQslopes] with p hp i
    obtain ⟨hmt, hmb, hpt, hpb⟩ := hp
    rw [hlam]
    fin_cases i
    · exact coordinateDensity_mem_static p.1 0 (-θ.1) (neg_ne_zero.mpr θ.2.ne') hmt hmb
    · exact coordinateDensity_mem_static p.1 1 θ.1 θ.2.ne' hpt hpb
  have hpin : ∀ᵐ p ∂ R, ∀ i, (g p i 0 : ℝ) = 1 := Eventually.of_forall fun p i => by
    change Real.exp ((p.1.1 i).1 0) = 1
    have hzero := congrFun p.1.2 i
    change (p.1.1 i).1 0 = 0 at hzero
    rw [hzero, Real.exp_zero]
  have hindep : Indep
      (MeasurableSpace.comap (fun p x i => (g p i x : ℝ)) (sheTupleFunctionSigma 2))
      (noiseSigma R W' 0 ⊤ (EReal.coe_lt_top 0)) R := by
    have hf : IndepFun (Prod.fst : _ × S → _) Prod.snd R :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    refine indep_of_indep_of_le (indep_sup_nullSigmaAlgebra_right R hf) ?_ ?_
    · let : MeasurableSpace (ℝ → Fin 2 → ℝ) := sheTupleFunctionSigma 2
      exact (measurable_coordinateDensity_readout.comp (comap_measurable Prod.fst)).comap_le
    · unfold GreensCDRP.noiseSigma
      refine sup_le_sup (iSup₂_le fun f _ => ?_) le_rfl
      exact ((hW.1 f).comp (measurable_subtype_coe.comp (comap_measurable Prod.snd))).comap_le
  -- KH uniqueness applies to the two densities at the ordered drifts (−θ, θ).
  obtain ⟨G, mG, heG, hG⟩ := she_invariant_law_unique R W' hW' Z' hZ' unitTemperature
    2 (by decide) lam.1 g hEval hclass hpin hindep
    (coordinate_invariance_to_she P W hW Z hZ Q' hInvariant)
    ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀
  have he : G =ᵐ[R] expPinnedPair ∘ pairStateHomeomorph ∘ Prod.fst := by
    filter_upwards [heG] with p hp
    ext x i
    fin_cases i <;> exact hp x _
  -- The static queue identification gives the horizon density law. Transfer it back to heights.
  have hDlaw : R.map G = μ.map (horizonExpProjection unitTemperature lam.1) := by
    let : MeasurableSpace HDual := completedSigma Q₀.1
    exact (hG B hB).map_eq.trans
      (horizon_density_of_busemann ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀ B hB μ hμ lam.1).map_eq
  have hDensity : IdentDistrib (expPinnedPair ∘ pairStateHomeomorph ∘ Prod.fst)
      (expPinnedPair ∘ id) R (nuTheta θ) := by
    refine ⟨mG.aemeasurable.congr he, ?_, ?_⟩
    · have hmeas := (pinnedPair_identDistrib_iff_exp (nuTheta θ) (nuTheta θ) id id).mp
        (IdentDistrib.refl measurable_id.aemeasurable)
      exact hmeas.aemeasurable_snd
    · exact (Measure.map_congr he).symm.trans (hDlaw.trans hqueue.symm)
  exact hF.map_eq.symm.trans (hF.identDistrib hpair).map_eq |>.trans
    ((pinnedPair_identDistrib_iff_exp R (nuTheta θ) _ id).mpr hDensity).map_eq |>.trans
    Measure.map_id

end PathLaws.KS

end
