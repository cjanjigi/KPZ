module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
import PathLaws.Provider.KS.PairAttraction.ForwardPairIdentDistribPullbackPair
import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackRatio
import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianMajorant
import PathLaws.Frozen.KS.PairAttraction.PinnedPairIdentDistribIffExp
import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib
import PathLaws.Measure.FiniteEvaluationExt
import KPZHorizon.SHE.NormalizedBoundaryReadout
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
import KPZErgodicity.Frozen.Main.LineLimit.LineBusemannLimitFixedSlope
import KPZErgodicity.Frozen.Main.GreenReconstruction.ExistsOriginalNoiseBusemann
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZErgodicity.Proofs.RealizationTransfer.Dual
import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
import GreensCDRP.Topology.CICM.Coordinates
import HermiteSobolev.Frozen.Gaussian.ExistsUniqueCanonicalLaw
import HermiteSobolev.Frozen.Gaussian.ExistsWhiteNoiseExtension
import HermiteSobolev.Frozen.Space.ExistsUniqueInclusion
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import KPZHorizon.FiniteLaw
import KPZHorizon.Frozen.Horizon.KpzHorizonLawExistsUnique
import KPZHorizon.Frozen.StateSpace.ScriptDExistsUnique
import KPZHorizon.Frozen.StateSpace.ScriptDMapMeasurable
import KPZHorizon.HorizonAux
import KPZHorizon.SemiDiscreteInvariantAux
import KPZErgodicity.Main.Green.BrownianStateInvariance
import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianRealAemeasurableAndZero
import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftAffine
import PathLaws.Frozen.KH.Cadlag.MeasurableProfileProjection
import PathLaws.Frozen.KH.WholeLineProducts.ContinuousBundleProfiles
import PathLaws.Frozen.KH.WholeLineProducts.ContinuousUnbundleProfiles
import PathLaws.Frozen.KS.QueueLaw.MeasurableQueueD
import PathLaws.Frozen.KS.QueueLaw.NuThetaPushforward
import PathLaws.Frozen.KS.QueueLaw.QueueDApply
import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowth
import KPZErgodicity.Frozen.Main.GenericSpeed.SpatialSlopePoint

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP HermiteSobolev KPZErgodicity KPZHorizon MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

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

private theorem larger_basin_line_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (lower upper : ℝ) :
    ∀ᵐ ω ∂P, ∀ lam : ℝ, lam = lower ∨ lam = upper →
      ∃ (b : SignedCocycle) (he : lam ∈ equalSignDomain b),
        (∀ f ∈ AppendixC.initialDataClass lam, is_line_busemann_limit (Z ω) b ⟨lam, he⟩ f) ∧
        Tendsto (fun x : ℝ => b lam .minus ((0, 0), (0, x)) / x) atTop (𝓝 lam) ∧
        Tendsto (fun x : ℝ => b lam .minus ((0, 0), (0, x)) / x) atBot (𝓝 lam) := by
  -- Apply the two fixed-direction line limits on one canonical noise space.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨Q₀, hQ, _⟩ := exists_unique_canonical_law ι
  let Q : CanonicalMeasure ι := ⟨Q₀, hQ⟩
  let : IsProbabilityMeasure Q.1 := hQ.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension ι Q
  have hw := (hermiteSobolev_isWhiteNoise_iff Q.1 W₀).mp hW₀
  obtain ⟨Z₀, hZ₀, _⟩ := exists_regular_normalizedGreenField HDual Q.1 W₀ hw
  obtain ⟨B, hB⟩ := exists_original_noise_busemann ι Q W₀ hw hrecall Z₀ hZ₀
  -- Transfer the event for all data through the canonical noise factor and Green equality.
  obtain ⟨π, hπ, hnoise⟩ :=
    RealizationTransfer.Proofs.raw_noise_factor P W hW ι Q W₀ hw hrecall
  have hgreen :=
    RealizationTransfer.Proofs.green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  have hfixed (lam : ℝ) :
      ∀ᵐ ω ∂completedMeasure Q.1, ∃ he : lam ∈ equalSignDomain (B ω),
        (∀ f ∈ AppendixC.initialDataClass lam,
          is_line_busemann_limit (Z₀ ω) (B ω) ⟨lam, he⟩ f) ∧
        Tendsto (fun x : ℝ => B ω lam .minus ((0, 0), (0, x)) / x) atTop (𝓝 lam) ∧
        Tendsto (fun x : ℝ => B ω lam .minus ((0, 0), (0, x)) / x) atBot (𝓝 lam) := by
    let : MeasurableSpace HDual := completedSigma Q.1
    let : IsProbabilityMeasure (completedMeasure Q.1) := ⟨Q.2.1.measure_univ⟩
    obtain ⟨E, hE, hfull, hline⟩ :=
      line_busemann_limit_fixed_slope ι Q W₀ hw hrecall Z₀ hZ₀ B hB lam
    have hEae : ∀ᵐ ω ∂completedMeasure Q.1, ω ∈ E := (mem_ae_iff_prob_eq_one hE).mpr hfull
    -- Anchored growth gives the signed slope on each spatial ray for the same cocycle.
    have hgrowth := busemann_anchored_spatial_growth ι Q W₀ hw hrecall Z₀ hZ₀ B hB
    filter_upwards [hEae, hgrowth] with ω hω hg
    have hshape := hg 0 lam .minus
    obtain ⟨he, hdata⟩ := hline ω hω
    exact ⟨he, hdata,
      slope_of_anchored_spatial_growth _ lam hshape atTop
        (eventually_ne_atTop 0) tendsto_abs_atTop_atTop,
      slope_of_anchored_spatial_growth _ lam hshape atBot
        (eventually_ne_atBot 0) tendsto_abs_atBot_atTop⟩
  have hs (lam : ℝ) := hπ.quasiMeasurePreserving.ae (hfixed lam)
  filter_upwards [hgreen, hs lower, hs upper] with ω hω hl hu
  intro lam hlam
  change Z ω = Z₀ (π ω) at hω
  rw [hω]
  rcases hlam with rfl | rfl
  · exact ⟨B (π ω), hl⟩
  · exact ⟨B (π ω), hu⟩

private theorem pullback_density_uniform (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (b : SignedCocycle) (lam : equalSignDomain b)
    (hline : is_line_busemann_limit z b lam (heightStationaryDatum f)) :
    ∀ J : Set ℝ, IsCompact J →
      TendstoUniformlyOn (fun T : Ioi (0 : ℝ) =>
        normalizedPullbackDensity H f ⟨-T.1, neg_nonpos.mpr T.2.le⟩ (neg_lt_zero.mpr T.2))
        (fun x => Real.exp (unsignedBusemann b lam ((0, 0), (0, x)))) atTop J := by
  -- Restrict the fixed-direction endpoint estimate to the time-zero spatial compact set.
  intro J hJ
  let r (T : Ioi (0 : ℝ)) : AppendixC.NonpositiveTime := ⟨-T.1, neg_nonpos.mpr T.2.le⟩
  have hr : Tendsto (fun T => (r T).1) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_Ioi_atTop.mp tendsto_id)
  obtain ⟨C, hC, hBall⟩ := hJ.isBounded.subset_closedBall_lt (0 : ℝ) 0
  refine Metric.tendstoUniformlyOn_iff.mpr fun eps heps => ?_
  obtain ⟨R, _, hApprox⟩ := hline C eps hC heps
  filter_upwards [hr.eventually (eventually_le_atBot R)] with T hT
  intro x hx
  have hxC : |x| ≤ C := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hBall hx
  have hBox : ((0, 0), (0, x)) ∈ ratioEndpointBox C := by
    simpa only [ratioEndpointBox, mem_ofPred_eq, abs_zero] using
      And.intro hC.le (And.intro hC.le (And.intro hC.le hxC))
  obtain ⟨w, hw, hNear⟩ := hApprox (r T) hT _ hBox
  -- The physical formula gives the same guarded quotient as the line estimate.
  have heq := line_source_ratio_unique z (heightStationaryDatum f) (r T) x _ _
    (normalized_pullback_ratio z H hH f (r T) (neg_lt_zero.mpr T.2) x) hw
  simpa only [Real.dist_eq, ← heq, abs_sub_comm] using hNear

private theorem pullback_density_target (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (b : SignedCocycle) (lam : equalSignDomain b)
    (hline : is_line_busemann_limit z b lam (heightStationaryDatum f))
    (v : HeightState)
    (hlim : Tendsto (fun T : Ioi (0 : ℝ) =>
      spatialCenterPinned 0 (H (f, ⟨(-T.1, 0), neg_nonpos.mpr T.2.le⟩))) atTop (𝓝 v)) :
    ∀ x : ℝ, (expHeightState v).1.1 x =
      Real.exp (unsignedBusemann b lam ((0, 0), (0, x))) := by
  intro x
  obtain ⟨_, _, _, _, _, _, hexp, _⟩ := exp_log_homeomorphisms
  have hprofile : Continuous (fun u : ↥cicm => (⟨u.1, u.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr cicmTopology_le_induced_val
  have heval : Continuous (fun u : AppendixCExtension.State => u.1.1 x) :=
    (continuous_eval_const x).comp (hprofile.comp continuous_subtype_val)
  -- The reference datum has a height limit, whose density agrees with the line limit.
  have hvalue := ((heval.comp hexp).tendsto v).comp hlim
  have hlineValue := TendstoUniformlyOn.tendsto_at
    (pullback_density_uniform z H hH f b lam hline {x} isCompact_singleton) (mem_singleton x)
  exact tendsto_nhds_unique hvalue hlineValue

private theorem pullback_height_of_density (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (b : SignedCocycle) (lam : equalSignDomain b)
    (hline : is_line_busemann_limit z b lam (heightStationaryDatum f))
    (v : HeightState) (hv : ∀ x : ℝ, (expHeightState v).1.1 x =
      Real.exp (unsignedBusemann b lam ((0, 0), (0, x))))
    (K c R : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hBound : ∀ (r : Iio (0 : ℝ)), r.1 ≤ R → ∀ x : ℝ,
      pullbackGaussianWeight ⟨1, zero_lt_one⟩ x *
          normalizedPullbackDensity H f ⟨r.1, r.2.le⟩ r.2 x ≤
        pullbackGaussianWeight ⟨1, zero_lt_one⟩ x * (K * Real.exp (c * |x|))) :
    Tendsto (fun T : Ioi (0 : ℝ) =>
      spatialCenterPinned 0 (H (f, ⟨(-T.1, 0), neg_nonpos.mpr T.2.le⟩))) atTop (𝓝 v) := by
  let r (T : Ioi (0 : ℝ)) : AppendixC.NonpositiveTime := ⟨-T.1, neg_nonpos.mpr T.2.le⟩
  let u (T : Ioi (0 : ℝ)) : AppendixCExtension.State :=
    expHeightState (spatialCenterPinned 0 (H (f, ⟨((r T).1, 0), (r T).2⟩)))
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun T x => (u T).1.1 x) (expHeightState v).1.1 atTop J := by
    rw [show (expHeightState v).1.1 = _ from funext hv]
    exact pullback_density_uniform z H hH f b lam hline J hJ
  have hr : Tendsto (fun T => (r T).1) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_Ioi_atTop.mp tendsto_id)
  -- Cancel the positive Gaussian at a = 1 to obtain the envelope for all weights.
  have hMajorant : ∀ᶠ T in atTop, ∀ x, (u T).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hr.eventually (eventually_le_atBot R)] with T hT
    intro x
    exact le_of_mul_le_mul_left (hBound ⟨-T.1, neg_lt_zero.mpr T.2⟩ hT x)
      (Real.exp_pos _)
  -- Gaussian dominated convergence gives density-state convergence, and log returns to heights.
  have hdensity := tendsto_state_of_guarded_line_ratios z (heightStationaryDatum f) r atTop u
    (expHeightState v)
    (Eventually.of_forall fun T x =>
      normalized_pullback_ratio z H hH f (r T) (neg_lt_zero.mpr T.2) x)
    hUniform ⟨K, c, hK, hc, hMajorant⟩
  obtain ⟨_, _, _, _, hinv, _, _, hlog⟩ := exp_log_homeomorphisms
  have hinv' (w : HeightState) : logDensityState (expHeightState w) = w := hinv w
  simpa only [Function.comp_def, u, r, hinv'] using (hlog.tendsto _).comp hdensity

/-- In S, Remark 2.12 and `eq:convergetofbar`, the limit from one two-sided
slope pair also attracts every signed stationary datum. This uses
`line_busemann_limit_fixed_slope` and `pullback_gaussian_majorant`. -/
theorem larger_basin_pullback_of_reference {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (θ : Ioi (0 : ℝ)) (p₀ : HeightProfile × HeightProfile) (hp₀ : p₀ ∈ pairAttractionBasin θ)
    (F : Ω → HeightState × HeightState)
    (hF : ∀ᵐ ω ∂P, Tendsto (pullbackPair (H ω) p₀) atTop (𝓝 (F ω))) :
    ∀ᵐ ω ∂P, ∀ p ∈ pairAttractionBasin θ,
      Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω)) := by
  -- Fix both directions and the Gaussian estimate before selecting any initial pair.
  filter_upwards [larger_basin_line_event P W hW Z hZ (-θ.1) θ.1,
    pullback_gaussian_majorant P W hW Z hZ H hH, hH, hF] with ω hline hdom hphysical href
  obtain ⟨bm, hm, hminus, _, _⟩ := hline (-θ.1) (Or.inl rfl)
  obtain ⟨bp, hp, hplus, _, _⟩ := hline θ.1 (Or.inr rfl)
  have hvm := pullback_density_target (Z ω) (H ω) hphysical p₀.1 bm ⟨-θ.1, hm⟩
    (hminus _ hp₀.1) (F ω).1 ((continuous_fst.tendsto (F ω)).comp href)
  have hvp := pullback_density_target (Z ω) (H ω) hphysical p₀.2 bp ⟨θ.1, hp⟩
    (hplus _ hp₀.2) (F ω).2 ((continuous_snd.tendsto (F ω)).comp href)
  intro p hbasin
  obtain ⟨Km, cm, Rm, hKm, hcm, _, hBm⟩ := hdom (-θ.1) p.1 hbasin.1
  obtain ⟨Kp, cp, Rp, hKp, hcp, _, hBp⟩ := hdom θ.1 p.2 hbasin.2
  have hmLim := pullback_height_of_density (Z ω) (H ω) hphysical p.1 bm ⟨-θ.1, hm⟩
    (hminus _ hbasin.1) (F ω).1 hvm Km cm Rm hKm hcm (hBm 1 zero_lt_one).2
  have hpLim := pullback_height_of_density (Z ω) (H ω) hphysical p.2 bp ⟨θ.1, hp⟩
    (hplus _ hbasin.2) (F ω).2 hvp Kp cp Rp hKp hcp (hBp 1 zero_lt_one).2
  exact hmLim.prodMk_nhds hpLim

/-- The signed slopes in S, Proposition 2.11 and Remark 2.12. Identify the
larger-basin limit with the fixed-direction Busemann profiles and apply JRS
Theorem 3.1(d) through `busemann_anchored_spatial_growth`. -/
theorem larger_basin_limit_slopes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (θ : Ioi (0 : ℝ)) (p₀ : HeightProfile × HeightProfile) (hp₀ : p₀ ∈ pairAttractionBasin θ)
    (F : Ω → HeightState × HeightState)
    (hlim : ∀ᵐ ω ∂P, Tendsto (pullbackPair (H ω) p₀) atTop (𝓝 (F ω))) :
    ∀ᵐ ω ∂P, ((F ω).1.1, (F ω).2.1) ∈ Y θ := by
  filter_upwards [larger_basin_line_event P W hW Z hZ (-θ.1) θ.1, hH, hlim]
    with ω hline hphysical hconv
  obtain ⟨bm, hm, hminus, hmt, hmb⟩ := hline (-θ.1) (Or.inl rfl)
  obtain ⟨bp, hp, hplus, hpt, hpb⟩ := hline θ.1 (Or.inr rfl)
  -- The density ratios identify each pinned limit with its signed Busemann profile.
  have hvm := pullback_density_target (Z ω) (H ω) hphysical p₀.1 bm ⟨-θ.1, hm⟩
    (hminus _ hp₀.1) (F ω).1 ((continuous_fst.tendsto (F ω)).comp hconv)
  have hvp := pullback_density_target (Z ω) (H ω) hphysical p₀.2 bp ⟨θ.1, hp⟩
    (hplus _ hp₀.2) (F ω).2 ((continuous_snd.tendsto (F ω)).comp hconv)
  have hmEq (x : ℝ) : (F ω).1.1.1 x = bm (-θ.1) .minus ((0, 0), (0, x)) :=
    Real.exp_injective (hvm x)
  have hpEq (x : ℝ) : (F ω).2.1.1 x = bp θ.1 .minus ((0, 0), (0, x)) :=
    Real.exp_injective (hvp x)
  exact ⟨hmt.congr fun x => by rw [hmEq], hmb.congr fun x => by rw [hmEq],
    hpt.congr fun x => by rw [hpEq], hpb.congr fun x => by rw [hpEq]⟩

/-- The temporal invariance step of `prop:spatially-homog-convergence`, using `forwardPair_identDistrib_pullbackPair` with one common shift for both initial profiles. -/
theorem larger_basin_forward_identDistrib_pullback
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (p : HeightProfile × HeightProfile) (t : Ioi (0 : ℝ)) :
    IdentDistrib (fun ω => forwardPair (H ω) p t) (fun ω => pullbackPair (H ω) p t) P P := by
  exact forwardPair_identDistrib_pullbackPair P W hW Z hZ H hH p t

private def pinnedPath (f : HeightState) : PinnedPath := ⟨⟨f.1.1, f.1.2.1⟩, f.2⟩

private theorem measurable_pinnedPath : Measurable pinnedPath := by
  apply Measurable.subtype_mk
  have hc : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  exact hc.measurable.comp measurable_subtype_coe

private theorem brownianHeight_to_pinnedPath (ρ : ℝ) :
    IsProbabilityMeasure (muTheta ρ) ∧
      is_two_sided_brownian_with_drift (Subtype.val ∘ pinnedPath) (muTheta ρ) 1 ρ := by
  -- Unpack the Brownian height law on its full profile domain.
  let Q := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose
  have hQ := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure Q := hQ.1
  have hB : IsTwoSidedBrownianReal id Q :=
    (isTwoSidedBrownianReal_iff_drift_one_zero Q id).mpr hQ.2
  let D := Q.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
  let N (b : brownianProfileDomain ρ) :=
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  let H := logDensityState ∘ N
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms.2.2.2.2.2.2.2.measurable
  have hN : Measurable N := measurable_brownian_normalized_profile ρ
  have hH : Measurable H := hlog.comp hN
  have hmap : D.map H = muTheta ρ := (Measure.map_map hlog hN).symm
  have hdom := measurableSet_brownian_profile_domain ρ
  have hDmap : D.map Subtype.val = Q := by
    rw [map_comap_subtype_coe hdom, Measure.restrict_eq_self_of_ae_mem
      (brownian_profile_domain_ae Q hB ρ)]
  have hp : IsProbabilityMeasure (D.map Subtype.val) := hDmap ▸ hQ.1
  let : IsProbabilityMeasure D := Measure.isProbabilityMeasure_of_map
    measurable_subtype_coe.aemeasurable
  refine ⟨hmap ▸ (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance, ?_⟩
  rw [← hmap]
  apply (brownian_map_iff D H hH _ (measurable_subtype_coe.comp measurable_pinnedPath) 1 ρ).mpr
  -- Normalization and logarithm produce the drifted path on the Brownian pinning event.
  have hdrift := is_two_sided_brownian_with_drift_affine Q id hB 1 ρ one_ne_zero
  rw [← hDmap] at hdrift
  have ma : Measurable (affineBrownianPath 1 ρ) := by
    unfold affineBrownianPath
    exact (measurable_id.const_smul (1 : ℝ)).add_const _
  have hd := (brownian_map_iff D Subtype.val measurable_subtype_coe _ ma (1 ^ 2) ρ).mp hdrift
  rw [one_pow] at hd
  apply brownian_drift_of_identDistrib hd
  have heq : (affineBrownianPath 1 ρ ∘ Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ)) =ᵐ[D]
      (Subtype.val ∘ pinnedPath) ∘ H := by
    have hz := (ae_restrict_iff_subtype hdom).mp
      (hB.aemeasurable_and_zero.2.filter_mono ae_restrict_le)
    filter_upwards [hz] with b hb
    ext x
    change (affineBrownianPath 1 ρ b.1) x = Real.log ((N b).1.1 x)
    change b.1 0 = 0 at hb
    rw [brownian_initial_state_pointwise, Real.log_exp, hb, sub_zero]
    simp [affineBrownianPath, linearDriftPath]
  exact ⟨(ma.comp measurable_subtype_coe).aemeasurable,
    ((measurable_subtype_coe.comp measurable_pinnedPath).comp hH).aemeasurable,
    Measure.map_congr heq⟩

private def pairDrifts (θ : Ioi (0 : ℝ)) : OrderedDrifts 2 :=
  ⟨![-θ.1, θ.1], by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ h).elim
    · exact neg_lt_self θ.2
    · exact (by decide : ¬ (1 : Fin 2) < 0) h |>.elim
    · exact (lt_irrefl _ h).elim⟩

private def pinnedTuple (p : HeightState × HeightState) : Fin 2 → PinnedPath :=
  ![pinnedPath p.1, pinnedPath p.2]

private theorem measurable_pinnedTuple : Measurable pinnedTuple := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pinnedPath.comp measurable_fst
  · exact measurable_pinnedPath.comp measurable_snd

private theorem measurable_Y0_toHeightPair (θ : Ioi (0 : ℝ)) :
    Measurable (Y0.toHeightPair (θ := θ)) :=
  ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)

private theorem y0_finite_input_law (θ : Ioi (0 : ℝ)) :
    is_nu (pairDrifts θ) ((queueBrownianInput θ).map (pinnedTuple ∘ Y0.toHeightPair)) := by
  -- View the two independent height coordinates as a finite Brownian input.
  let A (i : Fin 2) : Measure HeightState := ![muTheta (-θ.1), muTheta θ.1] i
  let (i : Fin 2) : IsProbabilityMeasure (A i) := by
    fin_cases i
    · exact (brownianHeight_to_pinnedPath (-θ.1)).1
    · exact (brownianHeight_to_pinnedPath θ.1).1
  let e := MeasurableEquiv.piFinTwo (fun _ => HeightState)
  have he : (Measure.pi A).map e = (muTheta (-θ.1)).prod (muTheta θ.1) :=
    (measurePreserving_piFinTwo A).map_eq
  have hE := measurable_Y0_toHeightPair θ
  rw [← Measure.map_map measurable_pinnedTuple hE, (nuTheta_pushforward θ).1.map_eq,
    ← he, Measure.map_map measurable_pinnedTuple e.measurable]
  let f := pinnedTuple ∘ e
  have mf := measurable_pinnedTuple.comp e.measurable
  have hfi (p : Fin 2 → HeightState) (i : Fin 2) : f p i = pinnedPath (p i) := by
    fin_cases i <;> rfl
  have mcoord (i : Fin 2) : Measurable (fun p : Fin 2 → PinnedPath => (p i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance,
    (indep_map_iff (Measure.pi A) f mf _ mcoord).mpr ?_, fun i =>
      (brownian_map_iff (Measure.pi A) f mf _ (mcoord i) 1 _).mpr ?_⟩
  · simp only [Function.comp_def, hfi]
    exact iIndepFun_pi (fun _ => (measurable_subtype_coe.comp measurable_pinnedPath).aemeasurable)
  · simp only [Function.comp_def, hfi]
    apply (brownian_map_iff (Measure.pi A) _ (measurable_pi_apply i)
      (Subtype.val ∘ pinnedPath) (measurable_subtype_coe.comp measurable_pinnedPath) 1 _).mp
    rw [(measurePreserving_eval A i).map_eq]
    fin_cases i
    · exact (brownianHeight_to_pinnedPath (-θ.1)).2
    · exact (brownianHeight_to_pinnedPath θ.1).2

private theorem measurable_X0_toHeightPair (θ : Ioi (0 : ℝ)) :
    Measurable (X0.toHeightPair (θ := θ)) :=
  ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)

private theorem kh_queue_of_ks (θ : Ioi (0 : ℝ)) (Y : Y0 θ) :
    is_script_d unitTemperature (pinnedTuple (Y0.toHeightPair Y))
      (pinnedTuple (X0.toHeightPair (queueD θ Y))) := by
  intro i
  fin_cases i
  · -- The first prefix leaves the minus profile fixed by S, `eq:Ddef`.
    apply Subtype.ext
    ext x
    change (queueD θ Y).1.1.1 x = Y.1.1.1 x
    exact congrArg Prod.fst (queueD_apply θ Y x).2.2.2.2
  · -- At unit temperature the two positive integrals give the KH departure.
    refine ⟨(queueInput Y).1.2, rfl, queueInput Y, rfl, ?_⟩
    intro x
    obtain ⟨_, _, hx, h0, hpair⟩ := queueD_apply θ Y x
    change (queueD θ Y).1.2.1 x = d unitTemperature (queueInput Y) x
    have hformula : (queueD θ Y).1.2.1 x =
        Y.1.2.1 x + Real.log (queueIntegral unitTemperature (queueInput Y) x /
          queueIntegral unitTemperature (queueInput Y) 0) :=
      congrArg Prod.snd hpair
    rw [hformula, d, q, q, Real.log_div (ne_of_gt hx) (ne_of_gt h0)]
    simp only [unitTemperature, inv_one, one_mul]
    change Y.1.2.1 x +
        (Real.log (queueIntegral unitTemperature (queueInput Y) x) -
          Real.log (queueIntegral unitTemperature (queueInput Y) 0)) =
      Y.1.2.1 x + Real.log (queueIntegral unitTemperature (queueInput Y) x) -
        Real.log (queueIntegral unitTemperature (queueInput Y) 0)
    ring

private theorem queue_output_is_mu (θ : Ioi (0 : ℝ)) :
    is_mu unitTemperature (pairDrifts θ) ((nuTheta θ).map pinnedTuple) := by
  let U (Y : Y0 θ) : ↥(ySpace 2 Set.univ) :=
    ⟨pinnedTuple (Y0.toHeightPair Y), (pairDrifts θ).1,
      fun i => by
        fin_cases i
        · exact ⟨mem_univ _, Y.2.1.2.1⟩
        · exact ⟨mem_univ _, Y.2.1.2.2.2⟩,
      (pairDrifts θ).2⟩
  have mU : Measurable U :=
    (measurable_pinnedTuple.comp (measurable_Y0_toHeightPair θ)).subtype_mk
  obtain ⟨G, hG, mG⟩ := script_d_map_measurable unitTemperature 2
    Set.univ MeasurableSet.univ
  -- The same guarded departure formula identifies the KS output with the KH graph.
  have huniq (Y : Y0 θ) : (G (U Y)).1 = pinnedTuple (X0.toHeightPair (queueD θ Y)) :=
    (script_d_exists_unique unitTemperature 2 Set.univ (U Y).1 (U Y).2).unique
      (hG (U Y)) (kh_queue_of_ks θ Y)
  refine ⟨(queueBrownianInput θ).map U, ?_, G, hG, mG, ?_⟩
  · change is_nu (pairDrifts θ) (((queueBrownianInput θ).map U).map
      (Subtype.val : ↥(ySpace 2 Set.univ) → Fin 2 → PinnedPath))
    rw [Measure.map_map measurable_subtype_coe mU]
    exact y0_finite_input_law θ
  · have mout := (measurable_X0_toHeightPair θ).comp (measurable_queueD θ)
    change (nuTheta θ).map pinnedTuple = ((queueBrownianInput θ).map U).map (Subtype.val ∘ G)
    rw [← (nuTheta_pushforward θ).2.map_eq, Measure.map_map measurable_pinnedTuple mout,
      Measure.map_map (measurable_subtype_coe.comp mG) mU]
    exact congrArg ((queueBrownianInput θ).map) (funext fun Y => (huniq Y).symm)

/-- The queue heights of S, Definition 2.9 (`eq:nuthetadef` and `eq:Ddef`),
exponentiate to the two-direction horizon law at drifts `(-θ, θ)` and unit
temperature. This identifies the initial law for `prop:joint-stationarity`
using KH Proposition 2.10 (`prop:KPZH_cons`). This repeats the queue-law
identification `exists_ks_horizon_density_law` from the Proposition 2.10 provider. -/
theorem larger_basin_ks_horizon_density_law (θ : Ioi (0 : ℝ)) :
    ∃ (μ : Measure HorizonPath) (lam : OrderedDrifts 2),
      lam.1 = ![-θ.1, θ.1] ∧ is_kpz_horizon_law unitTemperature μ ∧
        (nuTheta θ).map expPinnedPair = μ.map (horizonExpProjection unitTemperature lam.1) := by
  obtain ⟨μ, hμ, _⟩ := kpz_horizon_law_exists_unique unitTemperature
  let lam := pairDrifts θ
  obtain ⟨M, hM, hproj⟩ := hμ.2 2 lam
  let bundle (p : Fin 2 → PinnedPath) := WholeLine.bundleProfiles (fun i => (p i).1)
  have mbundle : Measurable bundle :=
    WholeLine.continuous_bundleProfiles.measurable.comp measurable_forget_pinning
  -- Finite queue law uniqueness identifies the horizon's two pinned profiles.
  have heq := mu_unique unitTemperature lam _ _ (queue_output_is_mu θ) hM
  rw [← heq, Measure.map_map mbundle measurable_pinnedTuple] at hproj
  let expTuple := KPZHorizon.KHProveSemiDiscrete2.expTuple unitTemperature (k := 2) ∘
    WholeLine.unbundleProfiles
  have measurable_expTuple : Measurable expTuple :=
    (KPZHorizon.KHProveSemiDiscrete2.measurable_expTuple unitTemperature 2).comp
      WholeLine.continuous_unbundleProfiles.measurable
  have hexp := congrArg (fun M : Measure C(ℝ, Fin 2 → ℝ) => M.map expTuple) hproj
  rw [Measure.map_map measurable_expTuple (Cadlag.measurable_profileProjection lam.1),
    Measure.map_map measurable_expTuple (mbundle.comp measurable_pinnedTuple)] at hexp
  refine ⟨μ, lam, rfl, hμ, ?_⟩
  have h1 : expTuple ∘ Cadlag.profileProjection lam.1 =
      horizonExpProjection unitTemperature lam.1 := by
    funext F
    ext x i
    simp [expTuple, KPZHorizon.KHProveSemiDiscrete2.expTuple,
      KPZHorizon.expProfile, WholeLine.bundleProfiles, WholeLine.unbundleProfiles,
      unitTemperature]
    change Real.exp (F.1 (lam.1 i) x) = Real.exp (1 * F.1 (lam.1 i) x)
    rw [one_mul]
  have h2 : expTuple ∘ (bundle ∘ pinnedTuple) = expPinnedPair := by
    funext p
    ext x i
    simp [expTuple, KPZHorizon.KHProveSemiDiscrete2.expTuple,
      KPZHorizon.expProfile, WholeLine.bundleProfiles, WholeLine.unbundleProfiles,
      unitTemperature]
    fin_cases i <;> rfl
  rw [h1, h2] at hexp
  exact hexp.symm

end PathLaws.KS

end
