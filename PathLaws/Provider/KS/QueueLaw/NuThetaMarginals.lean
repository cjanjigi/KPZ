module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
import PathLaws.Provider.KS.QueueLaw.NuThetaPushforward
import KPZHorizon.FiniteLawContinuityLimitAux
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts
import GreensCDRP.Topology.Provider.CKPZTopologyPolish
import GreensCDRP.Topology.Provider.CKPZTopologyEq

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity KPZHorizon MeasureTheory PathLaws.Queues
  ProbabilityTheory Set Topology

private def heightPath (f : HeightState) : C(ℝ, ℝ) := ⟨f.1.1, f.1.2.1⟩

private def pinnedHeightPath (f : HeightState) : PinnedPath := ⟨heightPath f, f.2⟩

private theorem heightPath_embedding : MeasurableEmbedding heightPath := by
  -- The height topology contains the compact-open topology.
  let : PolishSpace HeightProfile := GreensCDRP.Provider.ckpz_topology_polish.2
  have hc : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  have he := hc.measurableEmbedding (fun _ _ h => Subtype.ext (congrArg DFunLike.coe h))
  have hp : MeasurableSet {f : HeightProfile | f.1 0 = 0} :=
    measurableSet_singleton 0 |>.preimage ((ContinuousMap.measurable_eval 0).comp he.measurable)
  exact he.comp (MeasurableEmbedding.subtype_coe hp)

private theorem muTheta_brownian (ρ : ℝ) :
    IsProbabilityMeasure (muTheta ρ) ∧
      is_two_sided_brownian_with_drift heightPath (muTheta ρ) 1 ρ := by
  let Q := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose
  have hQ := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure Q := hQ.1
  have hB : IsTwoSidedBrownianReal id Q :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q id).mpr hQ.2
  let D := Q.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
  let N (b : brownianProfileDomain ρ) := AppendixCExtension.normalize
    ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  let H := logDensityState ∘ N
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have hN : Measurable N := measurable_brownian_normalized_profile ρ
  have hH : Measurable H := hlog.comp hN
  have hlaw : D.map H = muTheta ρ := (Measure.map_map hlog hN).symm
  -- The normalization domain has full Brownian mass.
  have he := MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain ρ)
  have hfull := (brownian_profile_domain_ae Q hB ρ).mono fun b hb =>
    show b ∈ range (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ)) from ⟨⟨b, hb⟩, rfl⟩
  have hD : D.map Subtype.val = Q :=
    (he.map_comap Q).trans (Measure.restrict_eq_self_of_ae_mem hfull)
  let : IsProbabilityMeasure D := he.isProbabilityMeasure_comap hfull
  refine ⟨hlaw ▸ (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance, ?_⟩
  -- The pinned logarithm of the normalized profile is Brownian plus its drift.
  have hBD : IsTwoSidedBrownianReal (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ)) D := by
    have h := brownian_map_iff D Subtype.val he.measurable id measurable_id 1 0
    rw [hD] at h
    exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider D Subtype.val).mpr (h.mp hQ.2)
  have hheight : is_two_sided_brownian_with_drift (heightPath ∘ H) D 1 ρ := by
    refine ⟨zero_lt_one, hBD.congr_paths ?_⟩
    filter_upwards [hBD.aemeasurable_and_zero_provider.2] with b hb
    ext x
    have hval : heightPath (H b) x = b.1 x + ρ * x := by
      change Real.log ((N b).1.1 x) = _
      rw [brownian_initial_state_pointwise ρ b x, Real.log_exp, hb, sub_zero]
    simp only [Real.sqrt_one, inv_one, one_smul, ContinuousMap.sub_apply, Function.comp_apply,
      hval, linearDriftPath, ContinuousMap.coe_mk, add_sub_cancel_right]
  rw [← hlaw]
  exact (brownian_map_iff D H hH heightPath heightPath_embedding.measurable 1 ρ).mpr hheight

/-- Dunlap–Sørensen, following `eq:nuthetadef` with KS-E2. The pinned queue law
has the two Brownian height marginals, by
`KPZHorizon.FiniteLawContinuity.mu_coordinate_brownian` for the departure. -/
theorem nuTheta_marginals_provider (θ : Ioi (0 : ℝ)) :
    Measure.map Prod.fst (nuTheta θ) = muTheta (-θ.1) ∧
      Measure.map Prod.snd (nuTheta θ) = muTheta θ := by
  let P := queueBrownianInput θ
  let input := Y0.toHeightPair (θ := θ)
  let output := X0.toHeightPair ∘ queueD θ
  obtain ⟨hinput, houtput⟩ := nuTheta_pushforward_provider θ
  let : IsProbabilityMeasure (muTheta (-θ.1)) := (muTheta_brownian (-θ.1)).1
  let : IsProbabilityMeasure (muTheta θ.1) := (muTheta_brownian θ.1).1
  have minput : Measurable input :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  -- The queue leaves the first height unchanged.
  have hfst : Measure.map Prod.fst (nuTheta θ) = muTheta (-θ.1) := by
    calc
      _ = P.map (Prod.fst ∘ output) := houtput.map_eq ▸
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable houtput.aemeasurable
      _ = P.map (Prod.fst ∘ input) := rfl
      _ = _ := by
        rw [← Measure.map_map measurable_fst minput, hinput.map_eq,
          Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨hfst, ?_⟩
  -- Put the independent input paths and the queue output in KH coordinate order.
  let lam : OrderedDrifts 2 := ⟨![-θ.1, θ.1], Fin.strictMono_iff_lt_succ.mpr fun i => by
    fin_cases i
    exact neg_lt_self θ.2⟩
  let e : (Fin 2 → HeightState) ≃ᵐ HeightState × HeightState := MeasurableEquiv.finTwoArrow
  let G (p : HeightState × HeightState) (i : Fin 2) := pinnedHeightPath (e.symm p i)
  let Y := G ∘ input
  let η := G ∘ output
  have mG : Measurable G :=
    Measurable.of_eval fun i => (heightPath_embedding.measurable.subtype_mk).comp
      ((measurable_pi_apply i).comp e.symm.measurable)
  -- The two-coordinate product law supplies the independent KH input.
  let M (i : Fin 2) := muTheta (lam.1 i)
  have hM (i : Fin 2) := muTheta_brownian (lam.1 i)
  let (i : Fin 2) : IsProbabilityMeasure (M i) := (hM i).1
  have hprod : (Measure.pi M).map e = (muTheta (-θ.1)).prod (muTheta θ.1) :=
    (measurePreserving_piFinTwo M).map_eq
  let F (f : Fin 2 → HeightState) (i : Fin 2) := pinnedHeightPath (f i)
  have mF : Measurable F := Measurable.of_eval fun i =>
    heightPath_embedding.measurable.subtype_mk.comp (measurable_pi_apply i)
  have hYlaw : P.map Y = (Measure.pi M).map F := by
    change P.map (G ∘ input) = _
    rw [← Measure.map_map mG minput,
      hinput.map_eq, ← hprod, Measure.map_map mG e.measurable]
    apply congrArg ((Measure.pi M).map)
    funext f i
    change pinnedHeightPath (e.symm (e f) i) = _
    rw [e.symm_apply_apply]
  have mcoord (i : Fin 2) : Measurable (fun v : Fin 2 → PinnedPath => (v i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hν : is_nu lam (P.map Y) := by
    rw [hYlaw]
    refine ⟨(Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance,
      (indep_map_iff _ F mF _ mcoord).mpr
        (iIndepFun_pi fun _ => heightPath_embedding.measurable.aemeasurable), ?_⟩
    intro i
    apply (brownian_map_iff _ F mF _ (mcoord i) 1 _).mpr
    have h := brownian_map_iff (Measure.pi M) (fun v => v i) (measurable_pi_apply i)
      heightPath heightPath_embedding.measurable 1 (lam.1 i)
    rw [(measurePreserving_eval M i).map_eq] at h
    exact h.mp (hM i).2
  -- The input carrier gives the ordered left slopes for both paths.
  have hY (f : Y0 θ) : Y f ∈ ySpaceReal 2 := by
    refine ⟨lam.1, ?_, lam.2⟩
    intro i
    refine ⟨mem_univ _, ?_⟩
    fin_cases i
    · exact f.2.1.2.1
    · exact f.2.1.2.2.2
  -- The first prefix is the identity. The second prefix is the guarded departure.
  have hη (f : Y0 θ) : is_script_d unitTemperature (Y f) (η f) := by
    intro i
    fin_cases i
    · rfl
    · have hprefix : pathPrefix (Y f) (1 : Fin 2) =
          Fin.cons ((queueInput f).1.1) (fun _ : Fin 1 => (queueInput f).1.2) := by
        funext j
        fin_cases j <;> rfl
      change is_d_iterate unitTemperature 1 (pathPrefix (Y f) (1 : Fin 2)) (η f 1)
      rw [hprefix, is_d_iterate_one_iff]
      exact ⟨queueInput f, rfl, fun _ => rfl⟩
  have mY : Measurable Y := mG.comp minput
  have hμ := is_mu_of_measurable_realization unitTemperature lam P Y η mY hY hη hν
  -- KH gives the Brownian departure law on continuous paths.
  have hB := FiniteLawContinuity.mu_coordinate_brownian unitTemperature lam (P.map η) hμ 1
  let S := Measure.map Prod.snd (nuTheta θ)
  have hpath : S.map heightPath = (P.map η).map (fun v => (v 1).1) := by
    have mη : AEMeasurable η P := mG.comp_aemeasurable houtput.aemeasurable
    change ((nuTheta θ).map Prod.snd).map heightPath = _
    rw [Measure.map_map heightPath_embedding.measurable measurable_snd,
      ← houtput.map_eq, AEMeasurable.map_map_of_aemeasurable
        (heightPath_embedding.measurable.comp measurable_snd).aemeasurable houtput.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (mcoord 1).aemeasurable mη]
    rfl
  -- Brownian path-law uniqueness and the embedding recover the full height law.
  have hid : IdentDistrib (fun v : Fin 2 → PinnedPath => (v 1).1) heightPath (P.map η) S :=
    ⟨(mcoord 1).aemeasurable, heightPath_embedding.measurable.aemeasurable, hpath.symm⟩
  have hout : is_two_sided_brownian_with_drift heightPath S 1 θ.1 :=
    brownian_drift_of_identDistrib hB hid
  exact heightPath_embedding.map_injective
    (identDistrib_two_sided_brownian_with_drift_provider S (muTheta θ.1) heightPath heightPath
      1 θ.1 hout (muTheta_brownian θ.1).2).map_eq

end PathLaws.KS

end
