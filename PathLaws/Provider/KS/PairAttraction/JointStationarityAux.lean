module

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import KPZHorizon.FiniteLaw
import KPZHorizon.Frozen.Horizon.KpzHorizonLawExistsUnique
import KPZHorizon.Frozen.StateSpace.ScriptDExistsUnique
import KPZHorizon.Frozen.StateSpace.ScriptDMapMeasurable
import KPZHorizon.HorizonAux
import KPZHorizon.SemiDiscreteInvariantAux
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity KPZHorizon MeasureTheory PathLaws.Queues ProbabilityTheory Set
open scoped Topology PathLaws.KS.PairAttractionInstances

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
using KH Proposition 2.10 (`prop:KPZH_cons`). -/
theorem exists_ks_horizon_density_law (θ : Ioi (0 : ℝ)) :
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
