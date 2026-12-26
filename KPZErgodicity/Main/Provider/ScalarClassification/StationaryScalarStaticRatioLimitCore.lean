module

public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerDensity
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.ScalarClassification.PositiveStaticProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassificationSlope
public import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- The canonical completed SHE model retains the prescribed Green field, by `exists_canonical_ergodicity_models_provider`. -/
theorem exists_completed_she_model
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.green = Z := by
  -- Use the canonical temporal action and retain the given Green field on completion.
  obtain ⟨rawU, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨rawU, hU⟩
  obtain ⟨rawR, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨rawR, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hW' : HermiteSobolev.IsWhiteNoise P.1 W :=
    (GreensCDRP.hermiteSobolev_isIsonormalProcess_iff P.1 W).mpr hW
  obtain ⟨_, _, _, M, _, _, hMP, hMW, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U R P W G hW' hrecall hG
  let completedModel :
      AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1) := M
  have hcompletedP : completedModel.probability = HermiteSobolev.completedMeasure P.1 := hMP
  have hcompletedW : completedModel.noise = W := hMW
  have hZc : GreensCDRP.IsNormalizedGreenField completedModel.probability completedModel.noise Z := by
    rw [hcompletedP, hcompletedW]
    exact GreensCDRP.isNormalizedGreenField_completion hZ
  exact ⟨{ completedModel with green := Z, rnField := hZc }, hcompletedP, rfl⟩

section UniverseTransport

open AppendixCExtension

universe u

variable {Ω : Type} [MeasurableSpace Ω]

private noncomputable def uliftSheModel (M : SHEModel Ω) : SHEModel (ULift.{u} Ω) := by
  letI : TopologicalSpace Ω := M.topology
  letI : PolishSpace Ω := M.polish
  letI : IsProbabilityMeasure M.probability := M.isProbability
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := M.probability.map e.symm
  have hdown : MeasurePreserving e Q M.probability :=
    ⟨e.measurable, e.map_map_symm⟩
  let shift (r : ℝ) : ULift.{u} Ω ≃ᵐ ULift.{u} Ω :=
    e.trans ((M.noiseShift r).trans e.symm)
  -- Pull back the noise and Green field together and conjugate the time action.
  refine {
    topology := inferInstance
    polish := Equiv.ulift.polishSpace_induced
    borel_le := ?_
    probability := Q
    isProbability := inferInstanceAs (IsProbabilityMeasure (M.probability.map e.symm))
    complete := ?_
    noise := fun f => M.noise f ∘ ULift.down
    whiteNoise := GreensCDRP.isWhiteNoise_comp_measurePreserving hdown M.whiteNoise
    green := M.green ∘ ULift.down
    rnField := GreensCDRP.isNormalizedGreenField_comp_measurePreserving hdown M.rnField
    noiseShift := shift
    shift_zero := fun w => ULift.ext (M.shift_zero w.down)
    shift_add := fun r s w => ULift.ext (M.shift_add r s w.down)
    shiftContinuous := ?_
    shiftPreserving := ?_
    noise_covariance := ?_ }
  · rw [show @borel (ULift.{u} Ω) inferInstance = (@borel Ω M.topology).comap ULift.down
      from borel_comap]
    exact (MeasurableSpace.comap_mono M.borel_le).trans e.measurable.comap_le
  · rw [Measure.isComplete_iff]
    intro s hs
    change M.probability.map e.symm s = 0 at hs
    rw [MeasurableEquiv.map_apply] at hs
    exact e.symm.measurableSet_preimage.mp (M.complete.out _ hs)
  · intro r
    exact Homeomorph.ulift.symm.continuous.comp
      ((M.shiftContinuous r).comp Homeomorph.ulift.continuous)
  · intro r
    have hup : MeasurePreserving e.symm M.probability Q := ⟨e.symm.measurable, rfl⟩
    exact hup.comp ((M.shiftPreserving r).comp hdown)
  · intro r f g hfg
    exact hdown.quasiMeasurePreserving.ae_eq_comp (M.noise_covariance r f g hfg)

private theorem measurePreserving_ulift_down (M : SHEModel Ω) :
    MeasurePreserving (ULift.down : ULift.{u} Ω → Ω)
      (uliftSheModel M).probability M.probability :=
  ⟨measurable_down, MeasurableEquiv.ulift.map_map_symm⟩

private def uliftSampleDown (M : SHEModel Ω) (w : Sample (uliftSheModel.{u} M)) : Sample M :=
  -- The pointwise solution formula is identical under projection, including its domain.
  ⟨w.1.down, fun s f => ⟨(w.2 s f).valid, (w.2 s f).continuous⟩⟩

private theorem measurePreserving_ulift_sample (M : SHEModel Ω) :
    MeasurePreserving (uliftSampleDown.{u} M)
      (sampleProbability (uliftSheModel.{u} M)) (sampleProbability M) := by
  have hD : Measurable (uliftSampleDown.{u} M) :=
    (measurable_down.comp measurable_subtype_coe).subtype_mk
  obtain ⟨hm, _, hM, _⟩ := sample_probability_provider M
  obtain ⟨_, _, hU, _⟩ := sample_probability_provider (uliftSheModel.{u} M)
  refine ⟨hD, (MeasurableEmbedding.subtype_coe hm).map_injective ?_⟩
  -- Both restrictions push forward to the original full measure on Ω.
  have hval : Measurable (Subtype.val : Sample M → Ω) := measurable_subtype_coe
  have hvalLift : Measurable (Subtype.val : Sample (uliftSheModel.{u} M) → ULift.{u} Ω) :=
    measurable_subtype_coe
  calc
    Measure.map Subtype.val (Measure.map (uliftSampleDown M) _) =
        Measure.map (ULift.down ∘ Subtype.val) (sampleProbability (uliftSheModel.{u} M)) :=
      Measure.map_map hval hD
    _ = Measure.map ULift.down (Measure.map Subtype.val _) :=
      (Measure.map_map measurable_down hvalLift).symm
    _ = M.probability := hU ▸ (measurePreserving_ulift_down.{u} M).map_eq
    _ = _ := hM.symm

private theorem map_prod_readout {X Y A R : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace R]
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y}
    {ρ : Measure A} [IsProbabilityMeasure ρ] {d : X → Y}
    (hd : MeasurePreserving d P Q) {f : Y × A → R} (hf : Measurable f) :
    Measure.map (fun z : X × A => f (d z.1, z.2)) (P.prod ρ) =
      Measure.map f (Q.prod ρ) := by
  have hprod := hd.prod (MeasurePreserving.id ρ)
  rw [← hprod.map_eq, Measure.map_map hf hprod.measurable]
  rfl

private theorem ulift_ergodic_initial_iff (M : SHEModel Ω) (μ : Measure State)
    [IsProbabilityMeasure μ] :
    is_ergodic_initial (uliftSheModel.{u} M) μ ↔ is_ergodic_initial M μ := by
  let := (sample_probability_provider (uliftSheModel.{u} M)).2.1
  -- The normalized evolution agrees pointwise after projecting the regular sample.
  have heval := ((readouts_measurable_provider M).1 0).2
  have hm (t : Set.Ici (0 : ℝ)) :
      Measure.map (fun z => sols (uliftSheModel.{u} M) 0 t z.1 z.2)
        ((sampleProbability (uliftSheModel.{u} M)).prod μ) =
      Measure.map (fun z => sols M 0 t z.1 z.2) ((sampleProbability M).prod μ) :=
    map_prod_readout (measurePreserving_ulift_sample M) (heval t)
  have hpath : forwardStateLaw (uliftSheModel.{u} M) μ = forwardStateLaw M μ :=
    map_prod_readout (measurePreserving_ulift_sample M) (Measurable.of_eval heval)
  simp only [is_ergodic_initial, is_invariant_initial, hm, hpath]

private theorem ulift_isExtension_iff (M : SHEModel Ω) (μ : Measure State)
    [IsProbabilityMeasure μ] (η : Measure Gamma) :
    IsExtension (uliftSheModel.{u} M) μ η ↔ IsExtension M μ η := by
  let := (sample_probability_provider (uliftSheModel.{u} M)).2.1
  -- Project the common regular sample in both coordinates of the future readout.
  have hp (s : ℝ) : pS (uliftSheModel.{u} M) μ s = pS M μ s :=
    map_prod_readout (measurePreserving_ulift_sample M)
      ((readouts_measurable_provider M).1 s).1
  simp only [IsExtension, hp]

private theorem ulift_ergodic_tuple_initial (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    {n : ℕ} (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
    (hν : is_ergodic_tuple_initial M.probability S ν) :
    is_ergodic_tuple_initial (uliftSheModel.{u} M).probability (fun w => S w.down) ν := by
  let := (uliftSheModel.{u} M).isProbability
  -- The projected noise and the same independent tuple give the same forward law.
  have hm : Measurable (fun p : Ω × RadonTuple n =>
      fun t : ℝ≥0 => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) := by
    refine Measurable.of_eval fun t => Measurable.of_eval fun i => ?_
    exact (hSm ⟨(0, t), t.2⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hlaw : tuplePathLaw (uliftSheModel.{u} M).probability ν (fun w => S w.down) =
      tuplePathLaw M.probability ν S :=
    map_prod_readout (measurePreserving_ulift_down M) hm
  simpa only [is_ergodic_tuple_initial, hlaw] using hν

end UniverseTransport

private theorem measurableSet_finite_stationary_log_slope
    (l : Filter SpatialSlopePoint) [l.IsCountablyGenerated] (a : ℝ) :
    MeasurableSet {f : AppendixCExtension.State |
      Tendsto (fun x => (stationaryLogSlope f x : EReal)) l (𝓝 (a : EReal))} := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  -- Closed-ball tests are closed in the profile by continuity of point evaluation.
  have hclosed (n k : ℕ) : IsClosed {f : AppendixCExtension.State |
      ∀ x ∈ s k, stationaryLogSlope f x ∈ Metric.closedBall a (1 / ((n : ℝ) + 1))} := by
    rw [show {f : AppendixCExtension.State |
        ∀ x ∈ s k, stationaryLogSlope f x ∈ Metric.closedBall a (1 / ((n : ℝ) + 1))} =
        ⋂ x : s k, {f | stationaryLogSlope f x ∈ Metric.closedBall a (1 / ((n : ℝ) + 1))}
      by ext f; simp]
    apply isClosed_iInter
    intro x
    have hprofile : Continuous (fun f : AppendixCExtension.State =>
        (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
      (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).comp
        continuous_subtype_val
    have heval : Continuous (fun f : AppendixCExtension.State => f.1.1 x.1.1) :=
      continuous_eval.comp (hprofile.prodMk continuous_const)
    have hlog : Continuous (fun f : AppendixCExtension.State =>
        Real.log (f.1.1 x.1.1)) :=
      heval.log fun f => (f.1.2.2.1 _).ne'
    exact Metric.isClosed_closedBall.preimage (hlog.div_const _)
  have heq : {f : AppendixCExtension.State |
      Tendsto (fun x => (stationaryLogSlope f x : EReal)) l (𝓝 (a : EReal))} =
      ⋂ n : ℕ, ⋃ k : ℕ, {f | ∀ x ∈ s k,
        stationaryLogSlope f x ∈ Metric.closedBall a (1 / ((n : ℝ) + 1))} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, EReal.tendsto_coe]
    simpa only [true_and, forall_const] using
      (hs.1.tendsto_iff (Metric.nhds_basis_closedBall_inv_nat_succ (x := a))
        (f := stationaryLogSlope f))
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => (hclosed n k).measurableSet

private theorem log_slope_of_normalize {X : Type*} (f : AppendixCExtension.Profile)
    (x : X → ℝ) (l : Filter X) (a : ℝ)
    (h : Tendsto (fun y => (x y)⁻¹ *
      Real.log ((AppendixCExtension.normalize f).1.1 (x y))) l (𝓝 a))
    (hinv : Tendsto (fun y => (x y)⁻¹) l (𝓝 0)) :
    Tendsto (fun y => (x y)⁻¹ * Real.log (f.1 (x y))) l (𝓝 a) := by
  -- Multiplying back by f(0) adds log f(0) divided by the spatial coordinate.
  have hadd := h.add (hinv.mul_const (Real.log (f.1 0)))
  simp only [zero_mul, add_zero] at hadd
  convert hadd using 1
  funext y
  change _ = (x y)⁻¹ * Real.log (f.1 (x y) / f.1 0) + _
  rw [Real.log_div (f.2.2.1 _).ne' (f.2.2.1 _).ne', mul_sub, sub_add_cancel]

private theorem has_class_log_slopes_of_stationary
    (u : AppendixCExtension.State) (am ap : ℝ)
    (hm : has_stationary_left_slope u (am : EReal))
    (hp : has_stationary_right_slope u (ap : EReal)) :
    has_class_log_slopes (continuousStateClass u) am ap := by
  refine ⟨⟨u, rfl⟩, fun f hf => ?_⟩
  -- All representatives normalize to the same state by injectivity of the embedding.
  have heq := injective_continuousStateClass hf
  subst u
  let leftPoint (x : Set.Iio (0 : ℝ)) : SpatialSlopePoint := ⟨x.1, ne_of_lt x.2⟩
  let rightPoint (x : Set.Ioi (0 : ℝ)) : SpatialSlopePoint := ⟨x.1, ne_of_gt x.2⟩
  have hl : Tendsto leftPoint (comap Subtype.val atBot) (comap Subtype.val atBot) :=
    tendsto_comap_iff.mpr tendsto_comap
  have hr : Tendsto rightPoint (comap Subtype.val atTop) (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr tendsto_comap
  have hml := (EReal.tendsto_coe.mp hm).comp hl
  have hpr := (EReal.tendsto_coe.mp hp).comp hr
  exact ⟨log_slope_of_normalize f Subtype.val _ am
      (by simpa only [Function.comp_def, stationaryLogSlope, div_eq_inv_mul] using hml)
      (tendsto_inv_atBot_zero.comp tendsto_comap),
    log_slope_of_normalize f Subtype.val _ ap
      (by simpa only [Function.comp_def, stationaryLogSlope, div_eq_inv_mul] using hpr)
      (tendsto_inv_atTop_zero.comp tendsto_comap)⟩

private theorem positiveStaticProfile_mem_of_slopes
    (q : AppendixD.RadonQuotient) (am ap : ℝ) (hslopes : has_class_log_slopes q am ap)
    (horder : am ≤ ap) (lam : ℝ) (hcase : is_classification_slope am ap lam)
    (f : AppendixCExtension.Profile) (hf : continuousStateClass (AppendixCExtension.normalize f) = q) :
    positiveStaticProfile f ∈ staticInitialDataClass lam := by
  -- Positive continuous representatives have a continuous, locally bounded logarithm.
  have hfcont : Continuous f.1 := f.2.1
  have hlog : Continuous (fun x => Real.log (f.1 x)) := hfcont.log fun x => (f.2.2.1 x).ne'
  refine ⟨(hfcont.subtype_mk _).measurable, fun K hK => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (hK.image hlog).bddAbove
    exact ⟨m, fun x hx => hm ⟨x, hx, rfl⟩⟩
  -- The left condition in specialW uses the absolute value of the spatial coordinate.
  obtain ⟨hm, hp⟩ := hslopes.2 f hf
  have hleft : Tendsto (fun x : AppendixC.NegativeReal =>
      Real.log (f.1 x) / |(x : ℝ)|) AppendixC.negativeInfinity (𝓝 (-am)) := by
    rw [AppendixC.negativeInfinity]
    convert hm.neg using 1
    funext x
    rw [abs_of_neg x.2, div_neg, div_eq_inv_mul]
  have hright : Tendsto (fun x : AppendixC.PositiveReal =>
      Real.log (f.1 x) / (x : ℝ)) AppendixC.positiveInfinity (𝓝 ap) := by
    simpa only [AppendixC.positiveInfinity, div_eq_inv_mul] using hp
  have : NeBot AppendixC.negativeInfinity := by
    rw [AppendixC.negativeInfinity]
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atBot : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact eventually_lt_atBot (0 : ℝ)
  have : NeBot AppendixC.positiveInfinity := by
    rw [AppendixC.positiveInfinity]
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atTop : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact eventually_gt_atTop (0 : ℝ)
  -- Apply G1, G2, or the two-sided bound G3 at the selected slope.
  rcases hcase with ⟨hpos, rfl⟩ | ⟨hneg, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨fun _ => ⟨?_, hright⟩, fun h => by linarith, fun h => by linarith⟩
    change limsup (fun x : AppendixC.NegativeReal =>
      ((Real.log (f.1 x) / |(x : ℝ)| : ℝ) : EReal)) _ < _
    rw [(EReal.tendsto_coe.mpr hleft).limsup_eq, EReal.coe_lt_coe_iff]
    linarith
  · refine ⟨fun h => by linarith, fun hlam => ⟨?_, ?_⟩, fun h => by linarith⟩
    · simpa only [positiveStaticProfile, abs_of_neg hlam] using hleft
    · change limsup (fun x : AppendixC.PositiveReal =>
        ((Real.log (f.1 x) / (x : ℝ) : ℝ) : EReal)) _ < _
      rw [(EReal.tendsto_coe.mpr hright).limsup_eq, abs_of_neg hlam, EReal.coe_lt_coe_iff]
      linarith
  · refine ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim, fun _ => ?_⟩
    -- The two zero tail limits bound the limsup along |x| tending to infinity.
    unfold AppendixC.g3
    apply (Filter.limsup_le_iff').mpr
    intro y hy
    have hy' : ((0 : ℝ) : EReal) < y := EReal.coe_zero.symm ▸ hy
    have hleft0 : Tendsto (fun x : AppendixC.NegativeReal =>
        Real.log (f.1 x) / |(x : ℝ)|) AppendixC.negativeInfinity (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using hleft
    have hyl : ∀ᶠ x : AppendixC.NegativeReal in AppendixC.negativeInfinity,
        ((Real.log (f.1 x) / |(x : ℝ)| : ℝ) : EReal) ≤ y :=
      ((tendsto_order.1 (EReal.tendsto_coe.mpr hleft0)).2 y hy').mono fun _ hx => hx.le
    have hyr : ∀ᶠ x : AppendixC.PositiveReal in AppendixC.positiveInfinity,
        ((Real.log (f.1 x) / (x : ℝ) : ℝ) : EReal) ≤ y :=
      ((tendsto_order.1 (EReal.tendsto_coe.mpr hright)).2 y hy').mono fun _ hx => hx.le
    change Filter.Eventually _ (comap ((abs : ℝ → ℝ) ∘
      (Subtype.val : SpatialSlopePoint → ℝ)) atTop)
    rw [← comap_comap, comap_abs_atTop, comap_sup, eventually_sup]
    constructor
    · rw [AppendixC.negativeInfinity, eventually_comap] at hyl
      rw [eventually_comap]
      filter_upwards [hyl, eventually_lt_atBot (0 : ℝ)] with x hx hxneg z hz
      have hb := hx (⟨x, hxneg⟩ : AppendixC.NegativeReal) rfl
      change ((Real.log (f.1 z.1) / |z.1| : ℝ) : EReal) ≤ y
      simpa only [hz] using hb
    · rw [AppendixC.positiveInfinity, eventually_comap] at hyr
      rw [eventually_comap]
      filter_upwards [hyr, eventually_gt_atTop (0 : ℝ)] with x hx hxpos z hz
      have hb := hx (⟨x, hxpos⟩ : AppendixC.PositiveReal) rfl
      change ((Real.log (f.1 z.1) / |z.1| : ℝ) : EReal) ≤ y
      simpa only [hz, abs_of_pos hxpos] using hb

-- Retain the interface names for premise binders in the dependency types.
set_option linter.unusedVariables false in
/-- For a noncemetery ergodic scalar law, the ordered finite slopes select the
deterministic slope of `bb407` under its classification guard. On the independent
product event, its guarded ratio limit holds for every representative. This uses
`stationary_quotient_lift_continuous` (KM-PROVE-MAIN-STATIONARY-SLICE),
`deterministic_extended_slopes_provider` (KM-PROVE-MAIN-EXTENDED-SLOPES),
`stationary_slopes_finite_provider` (KM-PROVE-MAIN-FINITE-SLOPES),
`generic_speed_between_stationary_slopes` (KM-PROVE-MAIN-SPEED-SLOPE-BOUNDS),
`static_busemann_limit_fixed_slope_provider` (KM-PROVE-MAIN-STATIC-FIXED),
and `generic_polymer_exists_unique_provider` (KM-PROVE-MAIN-GENERIC-EXISTS). -/
theorem stationary_scalar_static_ratio_limit_provider_of_deps
    (h_stationary_quotient_lift_continuous :
        ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (S : QuotientEvolution Ω)
        (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
        (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
        (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν]
        (hν : is_ergodic_tuple_initial M.probability S (singletonClassLaw ν))
        (hne : ν ≠ Measure.dirac cemeteryClass),
        ν continuousClasses = 1 ∧
          ∃ μ : Measure AppendixCExtension.State, IsProbabilityMeasure μ ∧
            Measure.map continuousStateClass μ = ν ∧
            AppendixCExtension.is_ergodic_initial M μ)
    (h_deterministic_extended_slopes_provider :
        ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P),
        ∃! slopes : EReal × EReal,
          is_deterministic_extended_slopes P slopes.1 slopes.2)
    (h_stationary_slopes_finite_provider :
        ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (lamMinus lamPlus : EReal)
        (hslopes : is_deterministic_extended_slopes P lamMinus lamPlus),
        ⊥ < lamMinus ∧ lamMinus < ⊤ ∧ ⊥ < lamPlus ∧ lamPlus < ⊤)
    (h_generic_speed_between_stationary_slopes :
        ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
          ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
              (genericWholeLaw 0 (Q 0 0)).toMeasure
                {X | ∃ v : EReal, is_realized_generic_speed X v ∧
                  -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1)
    (h_static_busemann_limit_fixed_slope_provider :
        ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          HermiteSobolev.completedMeasure P.1 E = 1 ∧
          ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
            ∀ g ∈ staticInitialDataClass lam,
              is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g))
    (h_generic_polymer_exists_unique_provider :
        ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
          (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
            Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
            (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
              ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
          (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ᵐ p : NullMeasurableSpace HermiteSobolev.HDual P.1 × AppendixD.RadonQuotient
                ∂(@Measure.prod (NullMeasurableSpace HermiteSobolev.HDual P.1)
                  AppendixD.RadonQuotient inferInstance inferInstance
                  (HermiteSobolev.completedMeasure P.1) ν),
                ∃ hlam : lam ∈ equalSignDomain (B p.1),
                  ∀ f : AppendixCExtension.Profile,
                    continuousStateClass (AppendixCExtension.normalize f) = p.2 →
                    is_line_busemann_limit (Z p.1) (B p.1) ⟨lam,hlam⟩
                      (AppendixC.stationaryDatum (positiveStaticProfile f))) := by
  -- Construct the quotient evolution on the completed canonical model.
  obtain ⟨M, hMP, hMZ⟩ := exists_completed_she_model ι P W hW hrecall Z hZ
  obtain ⟨S, hS, hSm, _⟩ := exists_measurable_quotient_evolution_provider M
  have hSZ := hS
  rw [hMZ] at hSZ
  refine ⟨S, hSZ, hSm, ?_⟩
  intro ν hνprob hν hne
  let := hνprob
  -- Lift the quotient law using the same evolution on universe-lifted samples.
  rw [← hMP] at hν
  let : IsProbabilityMeasure (singletonClassLaw ν) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.map (fun q => fun _ : Fin 1 => q) ν))
  obtain ⟨hcontinuous, μ, hμprob, hmap, hμlift⟩ :=
    h_stationary_quotient_lift_continuous
      (uliftSheModel M) (fun w => S w.down) (fun w => hS w.down)
      (fun st => (hSm st).comp ((measurable_down.comp measurable_fst).prodMk measurable_snd))
      ν (ulift_ergodic_tuple_initial M S hSm _ hν) hne
  let := hμprob
  have hμ : AppendixCExtension.is_ergodic_initial M μ :=
    (ulift_ergodic_initial_iff M μ).mp hμlift
  -- Choose the unique extended slopes of the lifted stationary law.
  obtain ⟨⟨lamMinus, lamPlus⟩, hslopes, _⟩ :=
    h_deterministic_extended_slopes_provider (uliftSheModel M) μ
      ((ulift_ergodic_initial_iff M μ).mpr hμ)
  change is_deterministic_extended_slopes μ lamMinus lamPlus at hslopes
  obtain ⟨hmBot, hmTop, hpBot, hpTop⟩ :=
    h_stationary_slopes_finite_provider (uliftSheModel M) μ
      ((ulift_ergodic_initial_iff M μ).mpr hμ) lamMinus lamPlus hslopes
  -- The extension and its generic polymer give a speed between the two endpoints.
  obtain ⟨η, hη, _⟩ := (AppendixCExtension.exists_unique_extension_provider M μ hμ.1).2.1
  let := hη.1
  obtain ⟨E, hE, hEone, hQ⟩ :=
    h_generic_polymer_exists_unique_provider (uliftSheModel M) μ
      ((ulift_ergodic_initial_iff M μ).mpr hμ) η ((ulift_isExtension_iff M μ η).mpr hη)
  obtain ⟨F, hF, hFone, hbounds⟩ :=
    h_generic_speed_between_stationary_slopes (uliftSheModel M) μ
      ((ulift_ergodic_initial_iff M μ).mpr hμ) η ((ulift_isExtension_iff M μ η).mpr hη)
  have hEF : ∀ᵐ γ ∂η, γ ∈ E ∧ γ ∈ F :=
    ((ae_mem_iff_measure_eq hE.nullMeasurableSet).mpr (hEone.trans (measure_univ).symm)).and
      ((ae_mem_iff_measure_eq hF.nullMeasurableSet).mpr (hFone.trans (measure_univ).symm))
  obtain ⟨γ, hγE, hγF⟩ := hEF.exists
  obtain ⟨Q, hQγ, _⟩ := (hQ γ hγE).1
  have hspeed := hbounds γ hγF Q hQγ lamMinus lamPlus hslopes
  have horder : lamMinus ≤ lamPlus := by
    by_contra! hlt
    have hempty : {X | ∃ v : EReal, is_realized_generic_speed X v ∧
        -lamPlus ≤ v ∧ v ≤ -lamMinus} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨v, _, hvp, hvm⟩
      exact hlt.not_ge (EReal.neg_le_neg_iff.mp (hvp.trans hvm))
    rw [hempty, measure_empty] at hspeed
    exact zero_ne_one hspeed
  -- Pass from finite extended slopes to real slopes on the quotient law.
  let am := lamMinus.toReal
  let ap := lamPlus.toReal
  have ham : (am : EReal) = lamMinus := EReal.coe_toReal hmTop.ne hmBot.ne'
  have hap : (ap : EReal) = lamPlus := EReal.coe_toReal hpTop.ne hpBot.ne'
  have horderReal : am ≤ ap := EReal.coe_le_coe_iff.mp (ham.symm ▸ hap.symm ▸ horder)
  have hleft : ∀ᵐ u ∂μ, has_stationary_left_slope u (am : EReal) := by
    apply (ae_iff_measure_eq (measurableSet_finite_stationary_log_slope
      (comap Subtype.val atBot) am).nullMeasurableSet).mpr
    change μ {u | has_stationary_left_slope u (am : EReal)} = μ Set.univ
    rw [ham, hslopes.2, measure_univ]
  have hright : ∀ᵐ u ∂μ, has_stationary_right_slope u (ap : EReal) := by
    apply (ae_iff_measure_eq (measurableSet_finite_stationary_log_slope
      (comap Subtype.val atTop) ap).nullMeasurableSet).mpr
    change μ {u | has_stationary_right_slope u (ap : EReal)} = μ Set.univ
    rw [hap, hslopes.1, measure_univ]
  have hq : ∀ᵐ q ∂ν, has_class_log_slopes q am ap := by
    let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
    let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
    have hembed := continuous_continuousStateClass.measurableEmbedding
      injective_continuousStateClass
    rw [← hmap, ae_iff, hembed.map_apply]
    have h : ∀ᵐ u ∂μ, has_class_log_slopes (continuousStateClass u) am ap := by
      filter_upwards [hleft, hright] with u hm hp using has_class_log_slopes_of_stationary u am ap hm hp
    exact ae_iff.mp h
  refine ⟨hcontinuous, am, ap, horderReal, hq, fun hcase => ?_⟩
  -- Select the deterministic slope by the three cases in bb407.
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, is_classification_slope am ap lam := by
    rcases lt_trichotomy 0 (ap + am) with hpos | hzero | hneg
    · exact ⟨ap, Or.inl ⟨hpos, rfl⟩⟩
    · rcases hcase with hne | ⟨hm, hp⟩
      · exact (hne (by linarith)).elim
      · exact ⟨0, Or.inr (Or.inr ⟨hm, hp, rfl⟩)⟩
    · exact ⟨am, Or.inr (Or.inl ⟨hneg, rfl⟩)⟩
  refine ⟨lam, hlam, ?_⟩
  -- Use the fixed-slope common event and the quotient slope event on the product.
  obtain ⟨Eω, hEω, hone, hlimit⟩ :=
    h_static_busemann_limit_fixed_slope_provider ι P W hW hrecall Z hZ B hB lam
  have : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    hMP ▸ M.isProbability
  have hω : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ Eω :=
    (ae_mem_iff_measure_eq hEω.nullMeasurableSet).mpr (hone.trans (measure_univ).symm)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hω, Measure.quasiMeasurePreserving_snd.ae hq]
    with p hpω hpq
  obtain ⟨hagree, hstatic⟩ := hlimit p.1 hpω
  exact ⟨hagree, fun f hf =>
    hstatic _ (positiveStaticProfile_mem_of_slopes p.2 am ap hpq horderReal lam hlam f hf)⟩

end KPZErgodicity

end
