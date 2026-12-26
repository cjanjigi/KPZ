module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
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
public import PathLaws.Provider.KS.PairAttraction.Instances
import PathLaws.Provider.KS.PairAttraction.PairPullbackLimitAux
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
import KPZErgodicity.Main.State.QuotientReadouts
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.WalshChaos.RnFieldMeasurable
import KPZInvariance.SettingAux
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances


private theorem pullback_density_ratio (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0) (x : ℝ) :
    is_line_source_ratio z (heightStationaryDatum f) r 0 0 0 x
      (normalizedPullbackDensity H f r hr x) := by
  -- Use the physical evolution formula for both positive integrable convolutions.
  obtain ⟨hix, hpx, hex⟩ := hH.2.1 f r.1 0 hr x
  obtain ⟨hi0, hp0, he0⟩ := hH.2.1 f r.1 0 hr 0
  refine ⟨hr, hr, ?_, ?_, ?_⟩
  · simpa only [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
      AppendixC.stationaryDatum, physicalGreen, integrableOn_univ, setIntegral_univ] using
      And.intro hix hpx
  · simpa only [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
      AppendixC.stationaryDatum, physicalGreen, integrableOn_univ, setIntegral_univ] using
      And.intro hi0 hp0
  · simp only [normalizedPullbackDensity, spatialCenterPinned, spatialCenterHeight,
      spatialCenter, zero_add, hex, he0, Real.exp_sub, Real.exp_log hpx,
      Real.exp_log hp0, AppendixC.green, heightStationaryDatum, AppendixC.stationaryDatum,
      physicalGreen, Measure.restrict_univ]

private theorem pullback_height_tendsto (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H) (f : HeightProfile)
    (b : SignedCocycle) (lam : equalSignDomain b) (v : AppendixCExtension.State)
    (hv : is_attractor_state b lam.1 .minus v)
    (hline : is_line_busemann_limit z b lam (heightStationaryDatum f))
    (hEnvelope : ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
      ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
        ∀ x : ℝ, ∃ v : ℝ, is_line_source_ratio z (heightStationaryDatum f) r 0 0 0 x v ∧
          v ≤ K * Real.exp (c * |x|)) :
    Tendsto (fun T : Ioi (0 : ℝ) =>
      spatialCenterPinned 0 (H (f, ⟨(-T.1, 0), neg_nonpos.mpr T.2.le⟩)))
      atTop (𝓝 (logDensityState v)) := by
  let r (T : Ioi (0 : ℝ)) : AppendixC.NonpositiveTime := ⟨-T.1, neg_nonpos.mpr T.2.le⟩
  let u (T : Ioi (0 : ℝ)) : AppendixCExtension.State :=
    expHeightState (spatialCenterPinned 0 (H (f, ⟨((r T).1, 0), (r T).2⟩)))
  have hr : Tendsto (fun T => (r T).1) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_Ioi_atTop.mp tendsto_id)
  have hRatio (T : Ioi (0 : ℝ)) (x : ℝ) :
      is_line_source_ratio z (heightStationaryDatum f) (r T) 0 0 0 x ((u T).1.1 x) :=
    pullback_density_ratio z H hH f (r T) (neg_neg_of_pos T.2) x
  -- The fixed-direction line estimate is uniform on compact sets for all early real starts.
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun T x => (u T).1.1 x) v.1.1 atTop J := by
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
    have heq := line_source_ratio_unique z (heightStationaryDatum f) (r T) x _ _ (hRatio T x) hw
    have hTarget : v.1.1 x = Real.exp (unsignedBusemann b lam ((0, 0), (0, x))) := hv x
    simpa only [Real.dist_eq, heq, hTarget, abs_sub_comm] using hNear
  -- Transfer the ratio envelope by uniqueness and apply Gaussian dominated convergence.
  obtain ⟨K, c, R, hK, hc, _, hBound⟩ := hEnvelope
  have hMajorant : ∀ᶠ T in atTop, ∀ x, (u T).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hr.eventually (eventually_le_atBot R)] with T hT
    intro x
    obtain ⟨w, hw, hle⟩ := hBound (r T) hT x
    exact (line_source_ratio_unique z (heightStationaryDatum f) (r T) x _ _
      (hRatio T x) hw).trans_le hle
  have hdensity :=
    tendsto_state_of_guarded_line_ratios z (heightStationaryDatum f) r atTop u v
      (Eventually.of_forall hRatio) hUniform ⟨K, c, hK, hc, hMajorant⟩
  -- The continuous logarithm returns to the pinned height state.
  obtain ⟨_, _, _, _, hleft, _, _, hlog⟩ := exp_log_homeomorphisms_provider
  exact ((hlog.tendsto v).comp hdensity).congr fun T => hleft
    (spatialCenterPinned 0 (H (f, ⟨((r T).1, 0), (r T).2⟩)))

private theorem affine_height_mem (lam : ℝ) : (fun x : ℝ => lam * x) ∈ ckpz := by
  let f : C(ℝ, ℝ) := ⟨fun x => lam * x, continuous_const.mul continuous_id⟩
  have hBound (x : ℝ) : f x ≤ 0 + |lam| * |x| := by
    change lam * x ≤ 0 + |lam| * |x|
    rw [zero_add, ← abs_mul]
    exact le_abs_self _
  exact ⟨f.continuous, fun a ha =>
    (KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 |lam| hBound a ha).lintegral_lt_top⟩

private theorem affine_height_slope (lam : ℝ) :
    Tendsto (fun x : ℝ => lam * x / x) atTop (𝓝 lam) ∧
    Tendsto (fun x : ℝ => lam * x / x) atBot (𝓝 lam) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (mul_div_cancel_right₀ _ hx.ne').symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (mul_div_cancel_right₀ _ hx.ne).symm

private theorem past_measurable_pullback_height {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (f : HeightProfile) (s : ℝ) (hs : s < 0) :
    ∃ U : Ω → HeightState,
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] U ∧
      U =ᵐ[P] fun ω => spatialCenterPinned 0 (H ω (f, ⟨(s, 0), hs.le⟩)) := by
  classical
  -- The Green field on the start-to-zero slab is measurable for the past noise.
  let m := noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)
  have hband : @noiseSigma Ω mΩ P W (s : EReal) (0 : EReal) (EReal.coe_lt_coe_iff.mpr hs) ≤ m :=
    @noiseSigma_mono Ω mΩ P W _ _ _ _ (EReal.coe_lt_coe_iff.mpr hs)
      (EReal.bot_lt_coe 0) bot_le le_rfl
  have hGreen := @measurable_noiseSigma_rnField Ω mΩ P W Z hZ s 0 hs
  let k (x : ℝ) (ω : Ω) (y : ℝ) := physicalGreen (Z ω) 0 x s y hs * Real.exp (f.1 y)
  have hk (x : ℝ) : @StronglyMeasurable (Ω × ℝ) ℝ _ (m.prod inferInstance)
      (Function.uncurry (k x)) := by
    let : MeasurableSpace Ω := m
    have he : Measurable[(m.prod inferInstance), borel (ℝ × ℝ × ℝ)]
        (fun a : Ω × ℝ => ((1 : ℝ), x, a.2)) :=
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)).mono le_rfl
        BorelSpace.measurable_eq.ge
    have hz := hGreen.comp ((measurable_fst.mono le_rfl hband).prodMk he)
    have hheat : Measurable[(m.prod inferInstance)]
        (fun a : Ω × ℝ => heat (0 - s) (x - a.2)) :=
      measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
    exact ((hheat.mul hz).mul
      ((Real.continuous_exp.comp f.2.1).measurable.comp measurable_snd)).stronglyMeasurable
  let mass (x : ℝ) (ω : Ω) := ∫ y, k x ω y
  have hm (x : ℝ) : Measurable[m] (mass x) := by
    let : MeasurableSpace Ω := m
    exact ((hk x).integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  let A (x : ℝ) := {ω | Integrable (k x ω) ∧ 0 < mass x ω}
  have hA (x : ℝ) : MeasurableSet[m] (A x) := by
    let : MeasurableSpace Ω := m
    exact (measurableSet_integrable (f := k x) (hk x)).inter
      (measurableSet_lt measurable_const (hm x))
  -- Read the guarded rational ratios and recover the normalized density state.
  obtain ⟨decode, hdecode, hdecode_eval⟩ :=
    exists_measurable_stateRationalRetraction (expHeightState (spatialCenterPinned 0 f))
  let coords (ω : Ω) (q : ℚ) : ℝ :=
    if ω ∈ A q ∩ A 0 then mass q ω / mass 0 ω else 1
  have hcoords : Measurable[m] coords := measurable_pi_iff.mpr fun q =>
    Measurable.ite ((hA q).inter (hA 0)) ((hm q).div (hm 0)) measurable_const
  obtain ⟨_, _, _, _, hleft, _, _, hlog⟩ := exp_log_homeomorphisms_provider
  refine ⟨fun ω => logDensityState (decode (coords ω)),
    hlog.measurable.comp (hdecode.comp hcoords), ?_⟩
  filter_upwards [hH] with ω hω
  let u := spatialCenterPinned 0 (H ω (f, ⟨(s, 0), hs.le⟩))
  have heq : coords ω = fun q : ℚ => (expHeightState u).1.1 q := by
    funext q
    obtain ⟨hiq, hpq, heq⟩ := hω.2.1 f s 0 hs (q : ℝ)
    obtain ⟨hi0, hp0, he0⟩ := hω.2.1 f s 0 hs 0
    have hmem : ω ∈ A q ∩ A 0 := ⟨⟨hiq, hpq⟩, ⟨hi0, hp0⟩⟩
    change (if ω ∈ A q ∩ A 0 then mass q ω / mass 0 ω else 1) = _
    rw [ite_eq_left hmem]
    change mass q ω / mass 0 ω =
      Real.exp ((H ω (f, ⟨(s, 0), hs.le⟩)).1 (0 + (q : ℝ)) -
        (H ω (f, ⟨(s, 0), hs.le⟩)).1 0)
    rw [zero_add, heq, he0, Real.exp_sub, Real.exp_log hpq, Real.exp_log hp0]
  change logDensityState (decode (coords ω)) = u
  rw [heq, hdecode_eval, hleft]

/-- S, Proposition 2.11 (`eq:convergetofbar`), KS-E13–14.
The transported common line event gives pinned pullback convergence for every
admissible pair. A deterministic start along positive integer durations gives
a version measurable for the past noise. -/
theorem pair_pullback_limit_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ F : Ω → HeightState × HeightState,
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
      ∀ᵐ ω ∂P, ∀ p ∈ Y θ,
        Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω)) := by
  classical
  -- Select the two limit states before quantifying over all initial pairs.
  have hCommon : ∀ᵐ ω ∂P, ∃ v : HeightState × HeightState,
      ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 v) := by
    filter_upwards [pair_pullback_line_event P W hW Z hZ (-θ.1) θ.1, hH]
      with ω hline hphysical
    obtain ⟨bm, hm, vm, hvm, hminus⟩ := hline (-θ.1) (Or.inl rfl)
    obtain ⟨bp, hp, vp, hvp, hplus⟩ := hline θ.1 (Or.inr rfl)
    refine ⟨(logDensityState vm, logDensityState vp), fun p hpY => ?_⟩
    obtain ⟨hmt, hmb, hpt, hpb⟩ := hpY
    obtain ⟨hLm, hEm⟩ := hminus (heightStationaryDatum p.1)
      (height_stationary_datum_mem p.1 (-θ.1) (neg_ne_zero.mpr θ.2.ne') hmt hmb)
    obtain ⟨hLp, hEp⟩ := hplus (heightStationaryDatum p.2)
      (height_stationary_datum_mem p.2 θ.1 θ.2.ne' hpt hpb)
    exact (pullback_height_tendsto (Z ω) (H ω) hphysical p.1 bm ⟨-θ.1, hm⟩ vm hvm hLm hEm).prodMk_nhds
      (pullback_height_tendsto (Z ω) (H ω) hphysical p.2 bp ⟨θ.1, hp⟩ vp hvp hLp hEp)
  -- Integer readouts of one deterministic admissible pair suffice for past measurability.
  let p : HeightProfile × HeightProfile :=
    (⟨fun x => -θ.1 * x, affine_height_mem (-θ.1)⟩, ⟨fun x => θ.1 * x, affine_height_mem θ.1⟩)
  have hp : p ∈ Y θ :=
    ⟨(affine_height_slope (-θ.1)).1, (affine_height_slope (-θ.1)).2,
      (affine_height_slope θ.1).1, (affine_height_slope θ.1).2⟩
  let T (n : ℕ) : Ioi (0 : ℝ) := ⟨((n + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩
  have hT : Tendsto T atTop atTop :=
    tendsto_Ioi_atTop.mpr (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hVersion (n : ℕ) :
      ∃ U : Ω → HeightState × HeightState,
        Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] U ∧
        U =ᵐ[P] fun ω => pullbackPair (H ω) p (T n) := by
    obtain ⟨L, hL, heL⟩ :=
      past_measurable_pullback_height P W Z hZ H hH p.1 (-(T n).1) (neg_neg_of_pos (T n).2)
    obtain ⟨R, hR, heR⟩ :=
      past_measurable_pullback_height P W Z hZ H hH p.2 (-(T n).1) (neg_neg_of_pos (T n).2)
    refine ⟨fun ω => (L ω, R ω), hL.prodMk hR, ?_⟩
    filter_upwards [heL, heR] with ω hl hr
    exact Prod.ext hl hr
  choose U hU heU using hVersion
  -- Put the exceptional set into a measurable null set in the past sigma algebra.
  let good (ω : Ω) := (∃ v : HeightState × HeightState,
      ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 v)) ∧
      ∀ n, U n ω = pullbackPair (H ω) p (T n)
  have hgood : ∀ᵐ ω ∂P, good ω := hCommon.and (ae_all_iff.mpr heU)
  let bad := toMeasurable P {ω | ¬ good ω}
  have hbad : P bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hgood)
  have hbPast : MeasurableSet[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] bad :=
    nullSigmaAlgebra_le_noiseSigma P W _ _ _ _
      (MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_toMeasurable _ _, hbad⟩)
  have hgood_of (ω : Ω) (hw : ω ∉ bad) : good ω := by
    by_contra h
    exact hw (subset_toMeasurable P _ h)
  let v₀ := (spatialCenterPinned 0 p.1, spatialCenterPinned 0 p.2)
  let F (ω : Ω) := if hw : ω ∈ bad then v₀ else (hgood_of ω hw).1.choose
  -- On the good event the readouts converge to the common limit, and off it use v₀.
  let : PolishSpace HeightProfile := Provider.ckpz_topology_polish.2
  have hF : Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F := by
    let : MeasurableSpace Ω := noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)
    refine measurable_of_tendsto_metrizable
      (f := fun n => bad.piecewise (fun _ => v₀) (U n))
      (fun n => measurable_const.piecewise hbPast (hU n)) (tendsto_pi_nhds.mpr ?_)
    intro ω
    by_cases hw : ω ∈ bad
    · simpa only [F, dite_eq_left hw, piecewise_eq_of_mem _ _ _ hw] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => v₀) atTop (𝓝 v₀))
    · simp only [F, dite_eq_right hw, piecewise_eq_of_notMem _ _ _ hw, (hgood_of ω hw).2]
      exact ((hgood_of ω hw).1.choose_spec p hp).comp hT
  refine ⟨F, hF, ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ bad := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hbad)
  filter_upwards [hae] with ω hw
  simpa only [F, dite_eq_right hw] using (hgood_of ω hw).1.choose_spec

end PathLaws.KS

end
