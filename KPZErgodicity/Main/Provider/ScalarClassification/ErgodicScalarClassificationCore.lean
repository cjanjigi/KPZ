module

public import KPZErgodicity.Frozen.Main.ScalarClassification.BusemannRatioWindow
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsGenericRatioWindow
public import KPZErgodicity.Frozen.Main.ScalarClassification.GenericCutProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.GenericFutureGreen
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassificationSlope
public import KPZErgodicity.Frozen.Main.ScalarClassification.ScalarRatioRestart
public import KPZErgodicity.Frozen.Main.ScalarClassification.StateContinuousProfile
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreen
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Green.BusemannStateMarginal
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import PathLaws.Measure.FiniteEvaluationExt

/-! Classification of ergodic scalar laws in `thm:unique.ii`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

open AppendixCExtension in
/-- The sample-space lift preserves the laws of `forwardStateLaw` and `pS`
used in `sec:unique` and `thm:unique.ii`, with the same normalized readouts. -/
private theorem exists_ulift_sheModel.{u} {Ω : Type} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∃ M' : SHEModel (ULift.{u} Ω),
      (∀ μ : Measure State, IsProbabilityMeasure μ →
        (is_ergodic_initial M μ → is_ergodic_initial M' μ) ∧
        ∀ η : Measure Gamma, IsExtension M μ η → IsExtension M' μ η) := by
  let : TopologicalSpace Ω := M.topology
  let : PolishSpace Ω := M.polish
  let := M.isProbability
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let H : ULift.{u} Ω ≃ₜ Ω := Homeomorph.ulift
  let P := Measure.map e.symm M.probability
  have hP : MeasurePreserving e P M.probability := e.symm.measurePreserving_symm _
  have hcomplete : P.IsComplete := by
    refine ⟨fun s hs => ?_⟩
    have hnull := (e.symm.measurableEmbedding.map_apply M.probability s).symm.trans hs
    have hpre := e.measurable (M.complete.out _ hnull)
    simp only [Set.preimage_preimage, MeasurableEquiv.symm_apply_apply] at hpre
    change MeasurableSet (id ⁻¹' s) at hpre
    rwa [Set.preimage_id] at hpre
  let θ (t : ℝ) : ULift.{u} Ω ≃ᵐ ULift.{u} Ω := (e.trans (M.noiseShift t)).trans e.symm
  -- Pull back the noise and Green field, and conjugate every shift.
  let M' : SHEModel (ULift.{u} Ω) :=
    { topology := inferInstance
      polish := H.isClosedEmbedding.polishSpace
      borel_le := by
        rw [H.isInducing.eq_induced, borel_comap]
        exact (e.measurable.mono le_rfl M.borel_le).comap_le
      probability := P
      isProbability := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr
        M.isProbability
      complete := hcomplete
      noise := fun f => M.noise f ∘ e
      whiteNoise := GreensCDRP.isWhiteNoise_comp_measurePreserving hP M.whiteNoise
      green := M.green ∘ e
      rnField := GreensCDRP.isNormalizedGreenField_comp_measurePreserving hP M.rnField
      noiseShift := θ
      shift_zero := fun ω => congrArg ULift.up (M.shift_zero ω.down)
      shift_add := fun s t ω => congrArg ULift.up (M.shift_add s t ω.down)
      shiftContinuous := fun t => H.symm.continuous.comp ((M.shiftContinuous t).comp H.continuous)
      shiftPreserving := fun t =>
        (e.symm.measurable.measurePreserving M.probability).comp ((M.shiftPreserving t).comp hP)
      noise_covariance := fun t f g hfg =>
        hP.quasiMeasurePreserving.ae_eq_comp (M.noise_covariance t f g hfg) }
  refine ⟨M', fun μ hμ => ?_⟩
  let := hμ
  -- The strict Green and solution profiles are unchanged on the lifted physical domain.
  let d : Sample M' → Sample M := fun ω =>
    ⟨ω.1.down, fun s f => ⟨(ω.2 s f).valid, (ω.2 s f).continuous⟩⟩
  have hd : Measurable d := (e.measurable.comp measurable_subtype_coe).subtype_mk
  obtain ⟨hdom, _, hsample, _⟩ := sample_probability_provider M
  obtain ⟨_, hprob', hsample', _⟩ := sample_probability_provider M'
  let := hprob'
  have hsampleEq : Measure.map d (sampleProbability M') = sampleProbability M := by
    apply (show MeasurableEmbedding (Subtype.val : Sample M → Ω) from
      MeasurableEmbedding.subtype_coe hdom).map_injective
    rw [Measure.map_map measurable_subtype_coe hd, hsample]
    change Measure.map (e ∘ (Subtype.val : Sample M' → ULift.{u} Ω))
      (sampleProbability M') = M.probability
    rw [← Measure.map_map e.measurable measurable_subtype_coe, hsample']
    exact hP.map_eq
  have hprod : Measure.map (Prod.map d id) ((sampleProbability M').prod μ) =
      (sampleProbability M).prod μ := by
    rw [← Measure.map_prod_map _ _ hd measurable_id, hsampleEq, Measure.map_id]
  have hmap {X : Type} [MeasurableSpace X] (G : Sample M × State → X) (hG : Measurable G) :
      Measure.map (G ∘ Prod.map d id) ((sampleProbability M').prod μ) =
        Measure.map G ((sampleProbability M).prod μ) := by
    rw [← Measure.map_map hG (hd.prodMap measurable_id), hprod]
  constructor
  · rintro ⟨hinv, R, hR, hshift, hforward, herg⟩
    have hsols := ((readouts_measurable_provider M).1 0).2
    refine ⟨fun t ht => (hmap _ (hsols ⟨t, ht⟩)).trans (hinv t ht), R, hR, hshift, ?_, herg⟩
    exact hforward.trans (hmap _ (Measurable.of_eval hsols)).symm
  · intro η hη
    exact ⟨hη.1, fun t => (hη.2 t).trans (hmap _ ((readouts_measurable_provider M).1 t).1).symm⟩

private local instance (m : ℝ) : LocallyCompactSpace (ScalarRatioWindow m) := by
  apply IsClosed.locallyCompactSpace
  have hbound (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (hf : Continuous f) :
      IsClosed {q | |f q| ≤ m} := isClosed_le hf.abs continuous_const
  exact (hbound _ (by fun_prop)).inter ((hbound _ (by fun_prop)).inter
    ((hbound _ (by fun_prop)).inter (hbound _ (by fun_prop))))

private theorem measurable_greenRadonEvolution (st : ForwardTimes) :
    Measurable (fun p : GreensCDRP.NormalizedGreenFunction × AppendixD.Radon =>
      radonEvolution p.1 st p.2) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  have hmeasure : Measurable (fun μ : AppendixD.FullSupportMeasure => μ.1.1) :=
    AppendixD.measurable_positiveRadon_to_measure.comp continuous_induced_dom.measurable
  -- Apply the measurable SHE map on the full-support branch and fix the cemetery.
  have hleft : Measurable (fun p : GreensCDRP.NormalizedGreenFunction ×
      AppendixD.FullSupportMeasure => radonEvolution p.1 st (Sum.inl p.2)) :=
    measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure measurable_fst
        (hmeasure.comp measurable_snd) (fun p => p.2.1.2) st.1.1 st.1.2 st.2)
  have hright : Measurable (fun p : GreensCDRP.NormalizedGreenFunction × Unit =>
      radonEvolution p.1 st (Sum.inr p.2)) := measurable_const
  have hinl : MeasurableEmbedding (Sum.inl : AppendixD.FullSupportMeasure →
      AppendixD.Radon) := Topology.IsClosedEmbedding.inl.measurableEmbedding
  have hinr : MeasurableEmbedding (Sum.inr : Unit → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inr.measurableEmbedding
  have hcover : Set.univ ⊆
      Set.range (Prod.map (id : GreensCDRP.NormalizedGreenFunction → _)
        (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon)) ∪
      Set.range (Prod.map (id : GreensCDRP.NormalizedGreenFunction → _)
        (Sum.inr : Unit → AppendixD.Radon)) := by
    rintro ⟨z, μ | u⟩ _
    · exact Or.inl ⟨(z, μ), rfl⟩
    · exact Or.inr ⟨(z, u), rfl⟩
  exact Measurable.of_union_range_cover (MeasurableEmbedding.id.prodMap hinl)
    (MeasurableEmbedding.id.prodMap hinr) hcover hleft hright

private theorem scalar_forward_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : Measurable Z) (hZ' : Measurable Z') (hlaw : IdentDistrib Z Z' P P')
    (S : QuotientEvolution Ω) (S' : QuotientEvolution Ω')
    (hS : ∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q')
    (hS' : ∀ ω st q q', is_quotient_evolution (Z' ω) st q q' ↔ S' ω st q = q')
    (ν : Measure (RadonTuple 1)) [IsProbabilityMeasure ν] :
    tuplePathLaw P ν S = tuplePathLaw P' ν S' := by
  obtain ⟨σ, hσ, hsection⟩ := exists_borel_radon_section_provider
  let F : GreensCDRP.NormalizedGreenFunction × RadonTuple 1 → ℝ≥0 → RadonTuple 1 :=
    fun p t i => AppendixD.quotientProjection
      (radonEvolution p.1 ⟨(0, t), t.2⟩ (σ (p.2 i)))
  have hF : Measurable F := by
    have hπ : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
    refine Measurable.of_eval fun t => Measurable.of_eval fun i => hπ.measurable.comp ?_
    exact (measurable_greenRadonEvolution ⟨(0, t), t.2⟩).comp
      (measurable_fst.prodMk (hσ.comp ((measurable_pi_apply i).comp measurable_snd)))
  -- Both actions read the same path from the Green function and the initial tuple.
  have hleft : (fun p : Ω × RadonTuple 1 =>
      fun t : ℝ≥0 => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) = F ∘ Prod.map Z id := by
    funext p t i
    exact (hS _ _ _ _).mp ⟨σ (p.2 i), hsection _, rfl⟩
  have hright : (fun p : Ω' × RadonTuple 1 =>
      fun t : ℝ≥0 => tupleEvolution S' p.1 ⟨(0, t), t.2⟩ p.2) = F ∘ Prod.map Z' id := by
    funext p t i
    exact (hS' _ _ _ _).mp ⟨σ (p.2 i), hsection _, rfl⟩
  rw [tuplePathLaw, tuplePathLaw, hleft, hright,
    ← Measure.map_map hF (hZ.prodMap measurable_id),
    ← Measure.map_map hF (hZ'.prodMap measurable_id),
    ← Measure.map_prod_map P ν hZ measurable_id,
    ← Measure.map_prod_map P' ν hZ' measurable_id, hlaw.map_eq]

private noncomputable def genericExponentialWindow (γ : AppendixCExtension.Gamma) (m : ℝ) :
    C(ScalarRatioWindow m, ℝ) :=
  ⟨fun q => Real.exp (γ.2 (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)), by fun_prop⟩

private theorem scalar_window_law
    {η : Measure AppendixCExtension.Gamma} {m : ℝ}
    (hrec : ∀ᵐ γ ∂η,
      (∀ r x s y t z : ℝ,
        genericCocycle γ r x s y + genericCocycle γ s y t z = genericCocycle γ r x t z) ∧
      ∀ (s x r t y : ℝ) (hrt : r < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
        Real.exp (genericCocycle γ s x t y) = ∫ z, genericRecoveryIntegrand γ s x r t y hrt z)
    {L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ)}
    (R : ScalarRatioRestart m → AppendixCExtension.Gamma → C(ScalarRatioWindow m, ℝ))
    (hR : ∀ r, ∀ᵐ γ ∂η, is_generic_ratio_window γ r.1 m (R r γ))
    (laws : ScalarRatioRestart m → ProbabilityMeasure C(ScalarRatioWindow m, ℝ))
    (hlaws : ∀ r, (laws r : Measure C(ScalarRatioWindow m, ℝ)) = Measure.map (R r) η)
    (hlim : Tendsto laws (comap Subtype.val atBot) (𝓝 L)) :
    Measure.map (fun γ => genericExponentialWindow γ m) η = (L : Measure _) := by
  -- Recovery evaluates both guarded integrals from the same restart r.
  have heq (r : ScalarRatioRestart m) :
      R r =ᵐ[η] fun γ => genericExponentialWindow γ m := by
    filter_upwards [hR r, hrec] with γ hγ hres
    ext q
    rcases q with ⟨⟨⟨s, x⟩, ⟨t, y⟩⟩, hq⟩
    obtain ⟨hrs, hrt, _, _, _, _, hval⟩ := hγ ⟨((s, x), (t, y)), hq⟩
    have hs := (hres.2 r.1 0 r.1 s x hrs).2
    have ht := (hres.2 r.1 0 r.1 t y hrt).2
    change R r γ ⟨((s, x), (t, y)), hq⟩ =
      (∫ z, genericRecoveryIntegrand γ r.1 0 r.1 t y hrt z) /
        (∫ z, genericRecoveryIntegrand γ r.1 0 r.1 s x hrs z) at hval
    change R r γ ⟨((s, x), (t, y)), hq⟩ = Real.exp (genericCocycle γ s x t y)
    rw [hval, ← hs, ← ht, ← Real.exp_sub]
    exact congrArg Real.exp
      (sub_eq_iff_eq_add.mpr ((hres.1 r.1 0 s x t y).symm.trans (add_comm _ _)))
  -- The law is constant in r, so uniqueness of the weak limit identifies L.
  let r₀ : ScalarRatioRestart m := ⟨-m - 1, by linarith⟩
  have hconst : ∀ r, (laws r : Measure C(ScalarRatioWindow m, ℝ)) =
      Measure.map (fun γ => genericExponentialWindow γ m) η :=
    fun r => (hlaws r).trans (Measure.map_congr (heq r))
  let : (comap (Subtype.val : ScalarRatioRestart m → ℝ) atBot).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.mpr (eventually_lt_atBot (-m)))
  have hconstant : Tendsto laws (comap Subtype.val atBot) (𝓝 (laws r₀)) := by
    apply tendsto_const_nhds.congr
    intro r
    exact ProbabilityMeasure.toMeasure_injective ((hconst r₀).trans (hconst r).symm)
  exact (hconst r₀).symm.trans (congrArg
    (fun p : ProbabilityMeasure C(ScalarRatioWindow m, ℝ) =>
      (p : Measure C(ScalarRatioWindow m, ℝ)))
    (tendsto_nhds_unique hconstant hlim))

private theorem stateContinuousProfile_embedding : MeasurableEmbedding stateContinuousProfile := by
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  have hp : Continuous (fun f : AppendixCExtension.Profile =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  have hc : Continuous stateContinuousProfile := hp.comp continuous_subtype_val
  apply hc.measurableEmbedding
  intro f g h
  exact Subtype.ext (Subtype.ext (congrArg (fun p : C(ℝ, ℝ) => (p : ℝ → ℝ)) h))

private noncomputable def anchoredScalarProfile (B : SignedCocycle) (lam : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => Real.exp (B lam .minus ((0, 0), (0, x))), by fun_prop⟩

private theorem scalar_profile_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → SignedCocycle) (lam : ℝ)
    (η : Measure AppendixCExtension.Gamma) (μ : Measure AppendixCExtension.State)
    [IsProbabilityMeasure μ]
    (hB : Measurable (fun ω => anchoredScalarProfile (B ω) lam))
    (hBw : ∀ m, Measurable (fun ω => busemannRatioWindow (B ω) lam m))
    (hprofile : Measure.map (fun γ => genericProfile γ 0) η =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) μ)
    (hwindows : ∀ m : ℝ, 0 < m →
      Measure.map (fun γ => genericExponentialWindow γ m) η =
        Measure.map (fun ω => busemannRatioWindow (B ω) lam m) P) :
    Measure.map stateContinuousProfile μ = Measure.map (fun ω => anchoredScalarProfile (B ω) lam) P := by
  classical
  let D : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
  -- Each finite set of rational coordinates lies in one window with both times zero.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ D Rat.denseRange_cast
  intro F
  let m : ℝ := 1 + ∑ q ∈ F, |q.1|
  have hm : 0 < m := by dsimp only [m]; positivity
  have hx (q : F) : |q.1.1| ≤ m := by
    have hsum := Finset.single_le_sum (f := fun x : D => |x.1|)
      (fun x _ => abs_nonneg x.1) q.2
    dsimp only [m]
    linarith
  let point (q : F) : ScalarRatioWindow m :=
    ⟨((0, 0), (0, q.1.1)), by
      simpa only [ratioEndpointBox, Set.mem_ofPred_eq, abs_zero] using
        And.intro hm.le (And.intro hm.le (And.intro hm.le (hx q)))⟩
  let E : C(ScalarRatioWindow m, ℝ) → (F → ℝ) := fun f q => f (point q)
  let A : (ℝ → ℝ) → (F → ℝ) := fun f q => f q.1.1
  have hE : Measurable E := Measurable.of_eval fun q => ContinuousMap.measurable_eval (point q)
  have hA : Measurable A := Measurable.of_eval fun q => measurable_pi_apply q.1.1
  have hG : Measurable (fun γ : AppendixCExtension.Gamma => genericProfile γ 0) := by
    refine Measurable.of_eval fun x => ?_
    exact ((ContinuousMap.measurable_eval (0, 0, 0, x)).comp measurable_snd).exp
  have hμ : Measurable (fun f : AppendixCExtension.State => f.1.1) :=
    Measurable.of_eval fun x =>
      (ContinuousMap.measurable_eval x).comp stateContinuousProfile_embedding.measurable
  have hread : Measurable (fun f : C(ℝ, ℝ) => fun q : F => f q.1.1) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval q.1.1
  have hwindow := congrArg (Measure.map E) (hwindows m hm)
  -- Measurability of the window readouts follows from their continuous coordinates.
  have hGeneric : Measurable (fun γ => genericExponentialWindow γ m) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact ((ContinuousMap.measurable_eval (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)).comp
      measurable_snd).exp
  rw [Measure.map_map hread stateContinuousProfile_embedding.measurable,
    Measure.map_map hread hB]
  rw [Measure.map_map hE hGeneric, Measure.map_map hE (hBw m)] at hwindow
  have hstate := congrArg (Measure.map A) hprofile
  rw [Measure.map_map hA hG, Measure.map_map hA hμ] at hstate
  exact hstate.symm.trans hwindow

private theorem log_slope_of_anchored_growth
    (b : ContinuousCocycle) (lam : ℝ) {α : Type*} {l : Filter α} (v : α → ℝ)
    (hne : ∀ x, v x ≠ 0) (habs : Tendsto (fun x => |v x|) l atTop)
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    Tendsto (fun x => (v x)⁻¹ * Real.log (Real.exp (b ((0, 0), (0, v x))))) l (𝓝 lam) := by
  let w : α → {x : ℝ // x ≠ 0} := fun x => ⟨v x, hne x⟩
  have hw : Tendsto w l (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) :=
    tendsto_comap_iff.mpr habs
  have herror := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hgrowth.comp hw)
  apply tendsto_sub_nhds_zero_iff.mp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine (show Tendsto _ l (𝓝 (0 : ℝ)) from herror).congr fun x => ?_
  dsimp [busemannAnchoredSpatialGrowthError, w, Function.comp_def]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)),
    Real.log_exp, ← abs_inv, ← abs_mul, mul_sub]
  rw [mul_left_comm ((v x)⁻¹) lam (v x), inv_mul_cancel₀ (hne x), mul_one]

private theorem normalize_pinned (f : AppendixCExtension.State) :
    AppendixCExtension.normalize f.1 = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.1.1 x / f.1.1 0 = f.1.1 x
  rw [f.2, div_one]

set_option linter.unusedVariables false in
/-- `thm:unique.ii` classifies the ergodic scalar quotient laws. This core uses
`stationary_quotient_lift_continuous` (KM-PROVE-MAIN-STATIONARY-SLICE),
`stationary_scalar_extension_ratio_weak_limit_provider` (KM-PROVE-MAIN-SCALAR-WEAK),
`stationary_extension_properties_provider` (KM-PROVE-MAIN-EXTENSION), and
`busemann_anchored_spatial_growth_provider` (KM-PROVE-MAIN-SPATIAL-GROWTH). -/
theorem ergodic_scalar_classification_provider_of_deps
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
    (h_stationary_scalar_extension_ratio_weak_limit_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
        M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.green = Z ∧
        ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
        (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
        (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
          AppendixD.RadonQuotient => S p.1 st p.2)) ∧
        ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          is_ergodic_tuple_initial
            (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
            (HermiteSobolev.completedMeasure P.1) S (singletonClassLaw ν) →
          ν ≠ Measure.dirac cemeteryClass →
          ∃ μ : Measure AppendixCExtension.State, IsProbabilityMeasure μ ∧
            Measure.map continuousStateClass μ = ν ∧
            AppendixCExtension.is_ergodic_initial M μ ∧
            ∃ η : Measure AppendixCExtension.Gamma, AppendixCExtension.IsExtension M μ η ∧
            (∀ r : ℝ, Measure.map (fun γ => (genericCutProfile γ r, genericFutureGreen γ r)) η =
              (Measure.map stateContinuousProfile μ).prod
                (Measure.map (fun ω => tupleFutureGreen (M.green ω) r) M.probability)) ∧
            ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
            ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
              ∃ lam : ℝ, is_classification_slope am ap lam ∧
                ∀ m : ℝ, 0 < m →
                  ∃ L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                    (L : Measure C(ScalarRatioWindow m, ℝ)) =
                      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) inferInstance
                        (fun ω => busemannRatioWindow (B ω) lam m)
                        (HermiteSobolev.completedMeasure P.1) ∧
                    ∃ R : ScalarRatioRestart m → AppendixCExtension.Gamma →
                      C(ScalarRatioWindow m, ℝ),
                      (∀ r, AEMeasurable (R r) η ∧
                        ∀ᵐ γ ∂η, is_generic_ratio_window γ r.1 m (R r γ)) ∧
                      ∃ laws : ScalarRatioRestart m → ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                        (∀ r, (laws r : Measure C(ScalarRatioWindow m, ℝ)) = Measure.map (R r) η) ∧
                        Tendsto laws (Filter.comap Subtype.val atBot) (𝓝 L)))
    (h_stationary_extension_properties_provider :
      ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        (∀ r x s y t z : ℝ,
          genericCocycle γ r x s y + genericCocycle γ s y t z =
            genericCocycle γ r x t z) ∧
        (∀ (s x r t y : ℝ) (hrt : r < t),
          Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
          Real.exp (genericCocycle γ s x t y) =
            ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
        ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
      ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
        Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_busemann_anchored_spatial_growth_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        ∀ (t lam : ℝ) (sig : BusemannSign),
          Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
            (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν = Measure.dirac cemeteryClass ∨
          (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
            (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
            ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
              am = ap ∧ ν = brownianClassLaw Q am)) := by
  classical
  let := M.isProbability
  obtain ⟨S, hS, hSm, _, _, _⟩ := exists_measurable_quotient_evolution_provider M
  -- Construct the canonical noise, normalized Green field and Busemann field together.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι U
  let T : HermiteSobolev.TestActions ι U := ⟨r, hr⟩
  obtain ⟨p, hp, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let P : HermiteSobolev.CanonicalMeasure ι := ⟨p, hp⟩
  let : IsProbabilityMeasure P.1 := hp.1
  obtain ⟨W, hW, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  have hwhite := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W).1 hW
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W hwhite
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hwhite hrecall Z hZ
  obtain ⟨Mc, hMcP, hMcZ, Sc, hSc, _, hweak⟩ :=
    h_stationary_scalar_extension_ratio_weak_limit_provider ι P W hwhite hrecall Z hZ B hB
  let := Mc.isProbability
  have hScGraph : ∀ ω st q q', is_quotient_evolution (Mc.green ω) st q q' ↔ Sc ω st q = q' := by
    rw [hMcZ]
    exact hSc
  -- Transport the existing stationary ergodic path witness along the common forward law.
  have hgreen := normalizedGreenField_identDistrib_of_whiteNoise M.probability Mc.probability
    M.noise Mc.noise M.whiteNoise Mc.whiteNoise M.green Mc.green M.rnField Mc.rnField
  refine ⟨S, hS, hSm, ?_⟩
  intro ν hν herg
  let := hν
  by_cases hne : ν = Measure.dirac cemeteryClass
  · exact Or.inl hne
  right
  have : IsProbabilityMeasure (singletonClassLaw ν) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ => measurable_id).aemeasurable).mpr hν
  have hforward := scalar_forward_law M.rnField.1 Mc.rnField.1 hgreen S Sc hS hScGraph
    (singletonClassLaw ν)
  obtain ⟨π, hπ, hshift, hpath, he⟩ := herg
  have hergC : is_ergodic_tuple_initial Mc.probability Sc (singletonClassLaw ν) :=
    ⟨π, hπ, hshift, hpath.trans hforward, he⟩
  -- Apply the continuous-slice statement at its sample-space universe.
  have hmass : ν continuousClasses = 1 := by
    obtain ⟨Mlift, _⟩ := exists_ulift_sheModel Mc
    let := Mlift.isProbability
    obtain ⟨Slift, hSlift, hSliftm, _, _, _⟩ := exists_measurable_quotient_evolution_provider Mlift
    have hgreenLift := normalizedGreenField_identDistrib_of_whiteNoise Mc.probability Mlift.probability
      Mc.noise Mlift.noise Mc.whiteNoise Mlift.whiteNoise Mc.green Mlift.green Mc.rnField Mlift.rnField
    have hlawLift := scalar_forward_law Mc.rnField.1 Mlift.rnField.1 hgreenLift Sc Slift
      hScGraph hSlift (singletonClassLaw ν)
    have hergLift : is_ergodic_tuple_initial Mlift.probability Slift (singletonClassLaw ν) :=
      ⟨π, hπ, hshift, hpath.trans (hforward.trans hlawLift), he⟩
    exact (h_stationary_quotient_lift_continuous Mlift Slift hSlift hSliftm ν hergLift hne).1
  have hergCompleted : is_ergodic_tuple_initial
      (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
      (HermiteSobolev.completedMeasure P.1) Sc
      (singletonClassLaw ν) := hMcP ▸ hergC
  obtain ⟨μ, hμ, hμclass, hμerg, η, hη, _, am, ap, horder, hslopes, hbranch⟩ :=
    hweak ν hν hergCompleted hne
  refine ⟨hmass, am, ap, horder, hslopes, ?_⟩
  intro hadd
  obtain ⟨lam, _, hwindows⟩ := hbranch hadd
  let := hμ
  let := hη.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨Measure.completion_apply _ _ |>.trans measure_univ⟩
  -- Recovery and the time-zero marginal belong to the very extension used in bb409.
  obtain ⟨Mlift, hlift⟩ := exists_ulift_sheModel Mc
  obtain ⟨⟨E, hE, hEone, hEprop⟩, hprofile⟩ :=
    h_stationary_extension_properties_provider Mlift μ ((hlift μ hμ).1 hμerg)
      η ((hlift μ hμ).2 η hη)
  have hEae : ∀ᵐ γ ∂η, γ ∈ E := (mem_ae_iff_prob_eq_one hE).mpr hEone
  have hrec := hEae.mono fun γ hγ => And.intro (hEprop γ hγ).2.1 (hEprop γ hγ).2.2.1
  have hEval : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le .minus le_rfl))
  have hX : Measurable (fun ω => anchoredScalarProfile (B ω) lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (((ContinuousMap.measurable_eval ((0, 0), (0, x))).comp hEval).comp hB.1).exp
  have hBw (m : ℝ) : Measurable (fun ω => busemannRatioWindow (B ω) lam m) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact (((ContinuousMap.measurable_eval q.1).comp hEval).comp hB.1).exp
  -- From constant window laws recover the whole normalized continuous profile law.
  have hpaths := scalar_profile_law (HermiteSobolev.completedMeasure P.1) B lam η μ hX hBw
    (hprofile 0) (fun m hm => by
      obtain ⟨L, hL, R, hR, laws, hlaws, hlim⟩ := hwindows m hm
      exact (scalar_window_law hrec R (fun r => (hR r).2) laws hlaws hlim).trans hL)
  -- Transport both given slopes to this Busemann profile and use the spatial growth limit.
  have hμslopes : ∀ᵐ f ∂μ, has_class_log_slopes (continuousStateClass f) am ap :=
    ae_of_ae_map continuous_continuousStateClass.measurable.aemeasurable (hμclass.symm ▸ hslopes)
  have hfslopes : ∀ᵐ f ∂Measure.map stateContinuousProfile μ,
      (Tendsto (fun x : Set.Iio (0 : ℝ) => (x : ℝ)⁻¹ * Real.log (f x))
        (comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) (𝓝 am)) ∧
      (Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)⁻¹ * Real.log (f x))
        (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) (𝓝 ap)) := by
    apply stateContinuousProfile_embedding.ae_map_iff.mpr
    filter_upwards [hμslopes] with f hf
    exact hf.2 f.1 (congrArg continuousStateClass (normalize_pinned f))
  have hbslopes := ae_of_ae_map hX.aemeasurable (hpaths ▸ hfslopes)
  obtain ⟨ω, hgiven, hgrowth⟩ :=
    (hbslopes.and (h_busemann_anchored_spatial_growth_provider ι P W hwhite hrecall Z hZ B hB)).exists
  let : (comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.mpr (eventually_lt_atBot 0))
  let : (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.mpr (eventually_gt_atTop 0))
  have hleft := log_slope_of_anchored_growth (B ω lam .minus) lam
    (Subtype.val : Set.Iio (0 : ℝ) → ℝ) (fun x => ne_of_lt x.2)
    (tendsto_abs_atBot_atTop.comp tendsto_comap) (hgrowth 0 lam .minus)
  have hright := log_slope_of_anchored_growth (B ω lam .minus) lam
    (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (fun x => ne_of_gt x.2)
    (tendsto_abs_atTop_atTop.comp tendsto_comap) (hgrowth 0 lam .minus)
  have ham : am = lam := tendsto_nhds_unique hgiven.1 hleft
  have hap : ap = lam := tendsto_nhds_unique hgiven.2 hright
  refine ⟨ham.trans hap.symm, ?_⟩
  -- The time-zero Busemann marginal identifies its normalized State law.
  let D : Set HermiteSobolev.HDual := {ω | (fun x => Real.exp (B ω lam .minus ((0, 0), (0, x)))) ∈
    GreensCDRP.cicm ∧ Real.exp (B ω lam .minus ((0, 0), (0, 0))) = 1}
  let G : D → AppendixCExtension.State := fun ω => ⟨⟨fun x =>
    Real.exp (B ω.1 lam .minus ((0, 0), (0, x))), ω.2.1⟩, ω.2.2⟩
  have hD : MeasurableSet D := by
    let L : HermiteSobolev.HDual → C(ℝ, ℝ) := fun ω => ⟨fun x => B ω lam .minus ((0, 0), (0, x)), by fun_prop⟩
    have hL : Measurable L := ContinuousMap.measurable_iff_eval.mpr fun x =>
      (((ContinuousMap.measurable_eval ((0, 0), (0, x))).comp hEval).comp hB.1)
    rw [show D = L ⁻¹' (brownianProfileDomain 0 ∩ {f | f 0 = 0}) by
      ext ω; simp [D, L, brownianProfileDomain, KPZInvariance.initialProfile]]
    exact ((measurableSet_brownian_profile_domain 0).inter
      ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))).preimage hL
  let noiseMeasure := HermiteSobolev.completedMeasure P.1
  have hDae : ∀ᵐ ω ∂noiseMeasure, ω ∈ D :=
    stationary_busemann_anchored_profile_ae ι U T P W hwhite hrecall Z hZ B hB Q hQ 0 lam
  have hG : Measurable G := (AppendixCExtension.measurable_state_iff G).mpr fun x => by
    change Measurable (fun ω : D => anchoredScalarProfile (B ω.1) lam (x : ℝ))
    exact ((ContinuousMap.measurable_eval (x : ℝ)).comp hX).comp measurable_subtype_coe
  have hprofileG : Measure.map stateContinuousProfile (Measure.map G (Measure.comap
      (Subtype.val : D → HermiteSobolev.HDual) noiseMeasure)) =
      Measure.map (fun ω => anchoredScalarProfile (B ω) lam) noiseMeasure := by
    rw [Measure.map_map stateContinuousProfile_embedding.measurable hG]
    have hfun : stateContinuousProfile ∘ G = (fun ω => anchoredScalarProfile (B ω) lam) ∘
        (Subtype.val : D → HermiteSobolev.HDual) := funext fun ω => rfl
    rw [hfun, ← Measure.map_map hX measurable_subtype_coe, map_comap_subtype_coe hD,
      Measure.restrict_eq_self_of_ae_mem hDae]
  have hstateMarginal := stationary_busemann_state_marginal ι U T P W hwhite hrecall Z hZ B hB Q hQ 0 lam
  have hstate : μ = Measure.map G (Measure.comap (Subtype.val : D → HermiteSobolev.HDual) noiseMeasure) := by
    apply stateContinuousProfile_embedding.map_injective
    exact hpaths.trans hprofileG.symm
  have hclass : ν = brownianClassLaw Q lam := calc
    ν = Measure.map continuousStateClass μ := hμclass.symm
    _ = Measure.map continuousStateClass (Measure.map G
      (Measure.comap (Subtype.val : D → HermiteSobolev.HDual) noiseMeasure)) :=
        congrArg (Measure.map continuousStateClass) hstate
    _ = Measure.map continuousStateClass (brownianStateLaw Q lam) :=
        congrArg (Measure.map continuousStateClass) hstateMarginal
    _ = brownianClassLaw Q lam := rfl
  rw [← ham] at hclass
  exact hclass
end KPZErgodicity
end
