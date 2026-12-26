module

public import KPZErgodicity.Frozen.Main.ScalarClassification.BusemannRatioWindow
public import KPZErgodicity.Frozen.Main.ScalarClassification.GenericCutProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.GenericFutureGreen
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassificationSlope
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsGenericRatioWindow
public import KPZErgodicity.Frozen.Main.ScalarClassification.PositiveStaticProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.ScalarRatioRestart
public import KPZErgodicity.Frozen.Main.ScalarClassification.StateContinuousProfile
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreen
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe
public import KPZErgodicity.AppendixC.TransitionKernels
public import KPZErgodicity.CanonicalNoise.SHEModel
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimitAux
import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimitCore
public import GreensCDRP.CanonicalNoise.Covariances
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import HermiteSobolev.Symmetry.TestActions
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Prod

/-! The weak window limit of the scalar restart ratios in `bb409`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology ENNReal NNReal

private instance (r : ℝ) : LocallyCompactSpace (TupleFutureGreenDomain r) :=
  (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

private theorem isCompact_scalarRatioBox (m : ℝ) : IsCompact (ratioEndpointBox m) := by
  have heq : ratioEndpointBox m =
      ((Set.Icc (-m) m ×ˢ Set.Icc (-m) m) ×ˢ (Set.Icc (-m) m ×ˢ Set.Icc (-m) m)) := by
    ext q
    simp only [ratioEndpointBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    tauto
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

private instance (m : ℝ) : CompactSpace (ScalarRatioWindow m) :=
  isCompact_iff_compactSpace.mp (isCompact_scalarRatioBox m)

private theorem measurable_stateContinuousProfile : Measurable stateContinuousProfile := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (continuous_profile_value.comp
    (continuous_subtype_val.prodMk continuous_const)).measurable

private theorem measurable_tupleFutureGreen_model {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (r : ℝ) : Measurable (fun ω => tupleFutureGreen (M.green ω) r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  have hlt : q.1.1.1 < q.1.1.2.2.1 := q.1.2
  exact ((ContinuousMap.measurable_eval (⟨q.1.1, hlt.le⟩, (1 : ℝ))).comp
    M.rnField.1).const_mul _

private theorem measurable_extensionCut (r : ℝ) :
    Measurable (fun γ : Gamma => (genericCutProfile γ r, genericFutureGreen γ r)) := by
  apply Measurable.prodMk
  · exact ContinuousMap.measurable_iff_eval.mpr fun x =>
      ((ContinuousMap.measurable_eval (r, 0, r, x)).comp measurable_snd).exp
  · exact (ContinuousMap.continuous_precomp _).measurable.comp measurable_fst

private theorem extension_cut_product_law {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (μ : Measure State) [IsProbabilityMeasure μ]
    (η : Measure Gamma) (hη : IsExtension M μ η) (r : ℝ) :
    Measure.map (fun γ => (genericCutProfile γ r, genericFutureGreen γ r)) η =
      (Measure.map stateContinuousProfile μ).prod
        (Measure.map (fun ω => tupleFutureGreen (M.green ω) r) M.probability) := by
  let := M.isProbability
  obtain ⟨_, hprob, hsample, _⟩ := sample_probability_provider M
  let := hprob
  -- Both readouts factor through restriction to the same Appendix C future window.
  let F : GammaS r → C(ℝ, ℝ) × C(TupleFutureGreenDomain r, ℝ) := fun p =>
    (⟨fun x => Real.exp (p.2 ⟨(r, 0, r, x), le_rfl, le_rfl⟩), by fun_prop⟩,
      p.1.comp ⟨fun q => ⟨q.1.1, q.2, q.1.2⟩, by fun_prop⟩)
  have hF : Measurable F := by
    apply Measurable.prodMk
    · exact ContinuousMap.measurable_iff_eval.mpr fun x =>
        ((ContinuousMap.measurable_eval (⟨(r, 0, r, x), le_rfl, le_rfl⟩ : RS r)).comp
          measurable_snd).exp
    · exact (ContinuousMap.continuous_precomp _).measurable.comp measurable_fst
  change Measure.map (F ∘ restrictS r) η = _
  rw [← Measure.map_map hF (continuous_restrictS r).measurable, hη.2 r, pS,
    Measure.map_map hF ((readouts_measurable_provider M).1 r).1]
  -- At the initial time the normalized state is the sampled state itself.
  have hpair : F ∘ jointS M r =
      (Prod.map stateContinuousProfile
        ((fun ω => tupleFutureGreen (M.green ω) r) ∘ (Subtype.val : Sample M → Ω))) ∘ Prod.swap := by
    funext z
    apply Prod.ext
    · ext x
      change Real.exp (bS M r z.1 z.2 ⟨(r, 0, r, x), le_rfl, le_rfl⟩) = z.2.1.1 x
      rw [← sols_eq_exp_bS M r ⟨r, le_rfl⟩ z.1 z.2 x, sols_initial]
    · ext q
      rfl
  have hG := measurable_tupleFutureGreen_model M r
  rw [hpair, ← Measure.map_map (measurable_stateContinuousProfile.prodMap
    (hG.comp measurable_subtype_coe)) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_stateContinuousProfile (hG.comp measurable_subtype_coe)]
  rw [← Measure.map_map hG measurable_subtype_coe, hsample]

private theorem scalar_restart_before (m : ℝ) (r : ScalarRatioRestart m)
    (q : ScalarRatioWindow m) : r.1 < q.1.1.1 ∧ r.1 < q.1.2.1 :=
  ⟨r.2.trans_le (abs_le.mp q.2.1).1, r.2.trans_le (abs_le.mp q.2.2.2.1).1⟩

private noncomputable def scalarCocycleRatio (m : ℝ) (γ : Gamma) :
    C(ScalarRatioWindow m, ℝ) :=
  ⟨fun q => Real.exp (γ.2 (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)), by fun_prop⟩

private theorem measurable_scalarCocycleRatio (m : ℝ) : Measurable (scalarCocycleRatio m) :=
  ContinuousMap.measurable_iff_eval.mpr fun q =>
    ((ContinuousMap.measurable_eval (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)).comp
      measurable_snd).exp

private theorem scalar_ratio_of_recovery {m : ℝ} (r : ScalarRatioRestart m) (γ : Gamma)
    (hc : ∀ a x b y c z : ℝ,
      genericCocycle γ a x b y + genericCocycle γ b y c z = genericCocycle γ a x c z)
    (hr : ∀ (s x u t y : ℝ) (hut : u < t),
      Integrable (genericRecoveryIntegrand γ s x u t y hut) volume ∧
      Real.exp (genericCocycle γ s x t y) = ∫ z, genericRecoveryIntegrand γ s x u t y hut z) :
    is_generic_ratio_window γ r.1 m (scalarCocycleRatio m γ) := by
  intro q
  obtain ⟨hrs, hrt⟩ := scalar_restart_before m r q
  -- Recover both integrals from the common root (r, 0) and cancel by the cocycle law.
  obtain ⟨hni, hn⟩ := hr r.1 0 r.1 q.1.2.1 q.1.2.2 hrt
  obtain ⟨hdi, hd⟩ := hr r.1 0 r.1 q.1.1.1 q.1.1.2 hrs
  refine ⟨hrs, hrt, hni, hdi, ?_, ?_, ?_⟩
  · exact hn ▸ Real.exp_pos _
  · exact hd ▸ Real.exp_pos _
  · change Real.exp (genericCocycle γ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) =
      (∫ z, genericRecoveryIntegrand γ r.1 0 r.1 q.1.2.1 q.1.2.2 hrt z) /
      (∫ z, genericRecoveryIntegrand γ r.1 0 r.1 q.1.1.1 q.1.1.2 hrs z)
    rw [← hn, ← hd, ← Real.exp_sub]
    exact congrArg Real.exp (eq_sub_of_add_eq'
      (hc r.1 0 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2))

private noncomputable def sampleRatioWindow {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {m : ℝ} (r : ScalarRatioRestart m) (p : Sample M × State) :
    C(ScalarRatioWindow m, ℝ) :=
  ⟨fun q => Real.exp (bS M r.1 p.1 p.2
    ⟨(q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2),
      (scalar_restart_before m r q).1.le, (scalar_restart_before m r q).2.le⟩), by
    fun_prop⟩

private theorem measurable_sampleRatioWindow {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {m : ℝ} (r : ScalarRatioRestart m) :
    Measurable (sampleRatioWindow M r) := by
  have hb := measurable_snd.comp ((readouts_measurable_provider M).1 r.1).1
  exact ContinuousMap.measurable_iff_eval.mpr fun q =>
    ((ContinuousMap.measurable_eval (⟨_, (scalar_restart_before m r q).1.le,
      (scalar_restart_before m r q).2.le⟩ : RS r.1)).comp hb).exp

private theorem sample_ratio_eval {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {m : ℝ} (r : ScalarRatioRestart m) (p : Sample M × State) (q : ScalarRatioWindow m) :
    sampleRatioWindow M r p q =
      (physicalSolution M r.1 ⟨q.1.2.1, (scalar_restart_before m r q).2.le⟩
        p.1.1 p.2.1 q.1.2.2).toReal /
      (physicalSolution M r.1 ⟨q.1.1.1, (scalar_restart_before m r q).1.le⟩
        p.1.1 p.2.1 q.1.1.2).toReal := by
  simp only [sampleRatioWindow, bS, ContinuousMap.coe_mk, Real.exp_sub]
  rw [Real.exp_log (((p.1.2 r.1 p.2.1).valid _).2.2.1 _),
    Real.exp_log (((p.1.2 r.1 p.2.1).valid _).2.2.1 _)]

private theorem scalar_ratio_law_from_cut {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (μ : Measure State) [IsProbabilityMeasure μ]
    (η : Measure Gamma) (hη : IsExtension M μ η) {m : ℝ} (r : ScalarRatioRestart m)
    (hR : ∀ᵐ γ ∂η, is_generic_ratio_window γ r.1 m (scalarCocycleRatio m γ)) :
    Measure.map (scalarCocycleRatio m) η =
      Measure.map (sampleRatioWindow M r) ((sampleProbability M).prod μ) := by
  let := M.isProbability
  obtain ⟨_, hprob, hsample, _⟩ := sample_probability_provider M
  let := hprob
  let Q := (sampleProbability M).prod μ
  let E : C(ScalarRatioWindow m, ℝ) → (ScalarRatioWindow m → ℝ) := fun F q => F q
  have hE : Measurable E := Measurable.of_eval ContinuousMap.measurable_eval
  -- Test the two window laws jointly at their coordinates, using one cut pair.
  let K : (C(ℝ, ℝ) × C(TupleFutureGreenDomain r.1, ℝ)) → (ScalarRatioWindow m → ℝ) :=
    fun p q =>
      (∫ z, p.2 ⟨⟨(r.1, z, q.1.2.1, q.1.2.2), (scalar_restart_before m r q).2⟩,
        le_rfl⟩ * p.1 z) /
      (∫ z, p.2 ⟨⟨(r.1, z, q.1.1.1, q.1.1.2), (scalar_restart_before m r q).1⟩,
        le_rfl⟩ * p.1 z)
  -- Joint continuity of evaluation gives measurable integrals on the cut pair.
  have hK : Measurable K := by
    apply Measurable.of_eval
    intro q
    have hint (t x : ℝ) (hrt : r.1 < t) : Measurable (fun p :
        C(ℝ, ℝ) × C(TupleFutureGreenDomain r.1, ℝ) =>
          ∫ z, p.2 ⟨⟨(r.1, z, t, x), hrt⟩, le_rfl⟩ * p.1 z) := by
      have hcont : Continuous (fun p :
          (C(ℝ, ℝ) × C(TupleFutureGreenDomain r.1, ℝ)) × ℝ =>
            p.1.2 ⟨⟨(r.1, p.2, t, x), hrt⟩, le_rfl⟩ * p.1.1 p.2) := by
        fun_prop
      exact hcont.measurable.stronglyMeasurable.integral_prod_right'.measurable
    exact (hint _ _ (scalar_restart_before m r q).2).div
      (hint _ _ (scalar_restart_before m r q).1)
  let cut : Gamma → C(ℝ, ℝ) × C(TupleFutureGreenDomain r.1, ℝ) :=
    fun γ => (genericCutProfile γ r.1, genericFutureGreen γ r.1)
  let init : Sample M × State → C(ℝ, ℝ) × C(TupleFutureGreenDomain r.1, ℝ) :=
    fun p => (stateContinuousProfile p.2, tupleFutureGreen (M.green p.1.1) r.1)
  have hG := measurable_tupleFutureGreen_model M r.1
  have hinit : Measurable init := (measurable_stateContinuousProfile.comp measurable_snd).prodMk
    (hG.comp measurable_fst.subtype_coe)
  -- The cut product law agrees with the regular-sample restart after forgetting the subtype.
  have hmaps : Measure.map cut η = Measure.map init Q := by
    change Measure.map cut η =
      Measure.map ((Prod.map stateContinuousProfile
        ((fun ω => tupleFutureGreen (M.green ω) r.1) ∘ (Subtype.val : Sample M → Ω))) ∘ Prod.swap) Q
    rw [extension_cut_product_law M μ η hη, ← Measure.map_map
      (measurable_stateContinuousProfile.prodMap (hG.comp measurable_subtype_coe))
      measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _
      measurable_stateContinuousProfile (hG.comp measurable_subtype_coe),
      ← Measure.map_map hG measurable_subtype_coe, hsample]
  -- Recovery identifies the extension evaluations with the guarded integral ratios.
  have hext : E ∘ scalarCocycleRatio m =ᵐ[η] K ∘ cut := by
    filter_upwards [hR] with γ hγ
    funext q
    obtain ⟨_, _, _, _, _, _, hq⟩ := hγ q
    exact hq
  have hbase : MeasurePreserving (fun p : Sample M × State => p.1.1) Q M.probability :=
    (⟨measurable_subtype_coe, hsample⟩ :
      MeasurePreserving (Subtype.val : Sample M → Ω) (sampleProbability M) M.probability).comp
        measurePreserving_fst
  have hphysical := hbase.quasiMeasurePreserving.ae (physical_solution_integral_ae_provider M)
  -- The physical superposition formula gives those evaluations at an independent restart.
  have hind : E ∘ sampleRatioWindow M r =ᵐ[Q] K ∘ init := by
    filter_upwards [hphysical] with p hp
    funext q
    obtain ⟨hrs, hrt⟩ := scalar_restart_before m r q
    change sampleRatioWindow M r p q = _
    rw [sample_ratio_eval, (hp r.1 p.2.1 q.1.2.1 hrt q.1.2.2).2.2.2,
      (hp r.1 p.2.1 q.1.1.1 hrs q.1.1.2).2.2.2]
    rfl
  have heq : Measure.map E (Measure.map (scalarCocycleRatio m) η) =
      Measure.map E (Measure.map (sampleRatioWindow M r) Q) := by
    rw [Measure.map_map hE (measurable_scalarCocycleRatio m), Measure.map_congr hext,
      ← Measure.map_map hK (measurable_extensionCut r.1), hmaps, Measure.map_map hK hinit,
      ← Measure.map_congr hind, ← Measure.map_map hE (measurable_sampleRatioWindow M r)]
  -- The compact-open Borel sigma algebra is generated by the evaluations.
  have hcomap : MeasurableSpace.comap E inferInstance =
      (inferInstance : MeasurableSpace C(ScalarRatioWindow m, ℝ)) :=
    (MeasurableSpace.comap_process_pi
      (fun q (f : C(ScalarRatioWindow m, ℝ)) => f q)).trans
        ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet[MeasurableSpace.comap E inferInstance] A := hcomap.symm ▸ hA
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  simpa only [Measure.map_apply hE hU] using congrArg (fun ρ : Measure _ => ρ U) heq

private theorem sample_ratio_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {m : ℝ} (hm : 0 < m) (p : Sample M × State)
    (b : SignedCocycle) (lam : ℝ) (hlam : lam ∈ equalSignDomain b)
    (hstatic : is_line_busemann_limit (M.green p.1.1) b ⟨lam, hlam⟩
      (AppendixC.stationaryDatum (positiveStaticProfile p.2.1)))
    (hphysical : ∀ (r t : ℝ) (hrt : r < t) (x : ℝ),
      Integrable (fun z => GreensCDRP.greenFunction (M.green p.1.1) 1 r z t x hrt * p.2.1.1 z) ∧
      (physicalSolution M r ⟨t, hrt.le⟩ p.1.1 p.2.1 x).toReal =
        ∫ z, GreensCDRP.greenFunction (M.green p.1.1) 1 r z t x hrt * p.2.1.1 z) :
    Tendsto (fun r => sampleRatioWindow M r p) (Filter.comap Subtype.val atBot)
      (𝓝 (busemannRatioWindow b lam m)) := by
  -- The static uniform estimate is a bound in the supremum metric on the window.
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, hbound⟩ := hstatic m (ε / 2) hm (half_pos hε)
  rw [Filter.eventually_comap, Filter.eventually_atBot]
  refine ⟨a, ?_⟩
  intro u hu r hru
  have hra : r.1 ≤ a := hru.trans_le hu
  have hsmall : dist (sampleRatioWindow M r p) (busemannRatioWindow b lam m) ≤ ε / 2 := by
    apply (ContinuousMap.dist_le (half_pos hε).le).mpr
    intro q
    obtain ⟨ratio, hratio, hclose⟩ :=
      hbound ⟨r.1, hra.trans ha.le⟩ hra q.1 q.2
    obtain ⟨hrs, hrt, _, _, hvalue⟩ := hratio
    have heval : sampleRatioWindow M r p q = ratio := by
      rw [sample_ratio_eval, (hphysical r.1 _ hrt _).2, (hphysical r.1 _ hrs _).2, hvalue]
      simp only [setIntegral_univ]
      rfl
    rw [heval, Real.dist_eq]
    exact hclose.le
  exact hsmall.trans_lt (half_lt_self hε)

private theorem measurable_busemannRatioWindow
    {P : Measure HermiteSobolev.HDual} {B : HermiteSobolev.HDual → SignedCocycle}
    (hB : @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B)
    (lam m : ℝ) :
    @Measurable _ _ (HermiteSobolev.completedSigma P) _
      (fun ω => busemannRatioWindow (B ω) lam m) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  have hb : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le BusemannSign.minus le_rfl))
  exact ((ContinuousMap.measurable_eval q.1).comp (hb.comp hB)).exp

set_option linter.unusedVariables false in
/-- The scalar restart ratios converge weakly on each compact endpoint window in `bb409`.
This core uses `stationary_scalar_static_ratio_limit_provider` (KM-PROVE-MAIN-SCALAR-STATIC),
`stationary_quotient_lift_continuous` (KM-PROVE-MAIN-STATIONARY-SLICE), and
`stationary_extension_properties_provider` (KM-PROVE-MAIN-EXTENSION). -/
theorem stationary_scalar_extension_ratio_weak_limit_provider_of_deps
    (h_stationary_scalar_static_ratio_limit_provider : ∀
      (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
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
                        (AppendixC.stationaryDatum (positiveStaticProfile f))))
    (h_stationary_quotient_lift_continuous : ∀
      {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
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
    (h_stationary_extension_properties_provider : ∀
      {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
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
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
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
                      Tendsto laws (Filter.comap Subtype.val atBot) (𝓝 L)) := by
  -- Use the same completed environment and quotient flow for the lift and static limit.
  obtain ⟨M, hMP, hMZ⟩ := exists_completed_she_model ι P W hW hrecall Z hZ
  obtain ⟨S, hS, hSm, hclassify⟩ :=
    h_stationary_scalar_static_ratio_limit_provider ι P W hW hrecall Z hZ B hB
  refine ⟨M, hMP, hMZ, S, hS, hSm, ?_⟩
  intro ν hνprob hν hne
  let := hνprob
  have hSM : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q' :=
    hMZ.symm ▸ hS
  have hνM : is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) := hMP.symm ▸ hν
  obtain ⟨_, μ, hμprob, hμmap, hμ⟩ :=
    scalar_quotient_lift_from_ulift h_stationary_quotient_lift_continuous M S hSM hSm ν hνM hne
  let := hμprob
  -- Construct one extension for all cuts and identify the independent cut pair.
  obtain ⟨η, hη, _⟩ := (exists_unique_extension_provider M μ hμ.1).2.1
  let := hη.1
  have hcut := extension_cut_product_law M μ η hη
  obtain ⟨_, am, ap, horder, hslopes, hlimit⟩ := hclassify ν hνprob hν hne
  refine ⟨μ, hμprob, hμmap, hμ, η, hη, hcut, am, ap, horder, hslopes, ?_⟩
  intro hcase
  obtain ⟨lam, hlam, hstatic⟩ := hlimit hcase
  refine ⟨lam, hlam, ?_⟩
  intro m hm
  let := M.isProbability
  -- Recovery on the chosen extension gives the cocycle readout and the integral guards.
  have hrec := h_stationary_extension_properties_provider (scalarULiftModel M) μ
    (scalarULift_ergodicInitial_iff M μ |>.mpr hμ) η
    (scalarULift_isExtension_iff M μ η |>.mpr hη)
  obtain ⟨⟨E, hE, hEfull, hproperties⟩, _⟩ := hrec
  have hR (r : ScalarRatioRestart m) :
      ∀ᵐ γ ∂η, is_generic_ratio_window γ r.1 m (scalarCocycleRatio m γ) := by
    have hmem : ∀ᵐ γ ∂η, γ ∈ E :=
      (ae_mem_iff_measure_eq hE.nullMeasurableSet).mpr (hEfull.trans measure_univ.symm)
    filter_upwards [hmem] with γ hγ
    exact scalar_ratio_of_recovery r γ (hproperties γ hγ).2.1 (hproperties γ hγ).2.2.1
  -- Pull the independent product event back to the regular samples with normalized cut states.
  obtain ⟨_, hprob, hsample, _⟩ := sample_probability_provider M
  let := hprob
  let Q := (sampleProbability M).prod μ
  let π := fun p : Sample M × State => (p.1.1, continuousStateClass p.2)
  have hπ : MeasurePreserving π Q (M.probability.prod ν) := by
    have hclass := continuous_continuousStateClass.measurable
    refine ⟨measurable_subtype_coe.prodMap hclass, ?_⟩
    change Measure.map (Prod.map Subtype.val continuousStateClass) Q = _
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe hclass, hsample, hμmap]
  have hbase : MeasurePreserving (fun p : Sample M × State => p.1.1) Q M.probability :=
    (⟨measurable_subtype_coe, hsample⟩ :
      MeasurePreserving Subtype.val (sampleProbability M) M.probability).comp measurePreserving_fst
  have hstat := hπ.quasiMeasurePreserving.ae (hMP.symm ▸ hstatic)
  have hphysical := hbase.quasiMeasurePreserving.ae (physical_solution_integral_ae_provider M)
  -- Apply the locally uniform static limit on the fixed compact window.
  let Y : NullMeasurableSpace HermiteSobolev.HDual P.1 → C(ScalarRatioWindow m, ℝ) :=
    fun ω => busemannRatioWindow (B ω) lam m
  have hY : Measurable Y := measurable_busemannRatioWindow hB.1 lam m
  have hYm : Measurable (Y ∘ (fun p : Sample M × State => p.1.1)) := hY.comp hbase.measurable
  have hconv : ∀ᵐ p ∂Q, Tendsto (fun r => sampleRatioWindow M r p)
      (Filter.comap Subtype.val atBot) (𝓝 (Y p.1.1)) := by
    filter_upwards [hstat, hphysical] with p hp hphys
    obtain ⟨hl, hp⟩ := hp
    have hnorm : normalize p.2.1 = p.2 := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change p.2.1.1 x / p.2.1.1 0 = p.2.1.1 x
      rw [p.2.2, div_one]
    have hline := hp p.2.1 (congrArg continuousStateClass hnorm)
    rw [← hMZ] at hline
    exact sample_ratio_tendsto M hm p (B p.1.1) lam hl hline fun r t hrt x =>
      ⟨(hphys r p.2.1 t hrt x).1, (hphys r p.2.1 t hrt x).2.2.2⟩
  -- Pass from almost sure convergence to weak convergence, then use the cut product law.
  have hweak := tendstoInDistribution_of_ae_tendsto
    (fun r => (measurable_sampleRatioWindow M r).aemeasurable) hYm.aemeasurable hconv
  have hYlaw : Measure.map (Y ∘ (fun p : Sample M × State => p.1.1)) Q =
      Measure.map Y (HermiteSobolev.completedMeasure P.1) := by
    rw [← Measure.map_map hY hbase.measurable, hbase.map_eq]
    exact congrArg (Measure.map Y) hMP
  let L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ) :=
    ⟨Measure.map (Y ∘ (fun p : Sample M × State => p.1.1)) Q, inferInstance⟩
  let laws : ScalarRatioRestart m → ProbabilityMeasure C(ScalarRatioWindow m, ℝ) :=
    fun r => ⟨Measure.map (sampleRatioWindow M r) Q, inferInstance⟩
  refine ⟨L, hYlaw, fun _ => scalarCocycleRatio m, ?_, laws, ?_, hweak.tendsto⟩
  · exact fun r => ⟨(measurable_scalarCocycleRatio m).aemeasurable, hR r⟩
  · exact fun r => (scalar_ratio_law_from_cut M μ η hη r (hR r)).symm

end KPZErgodicity

end
