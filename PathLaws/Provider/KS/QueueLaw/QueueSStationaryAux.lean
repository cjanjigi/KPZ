module

public import PathLaws.Frozen.KS.QueueLaw.QueueS
public import PathLaws.Frozen.KS.QueueLaw.QueueBrownianInput
public import PathLaws.Provider.KS.Spaces.SpatialCenterY0
import PathLaws.Provider.KS.QueueLaw.NuThetaPushforwardAux
import PathLaws.Provider.KS.QueueLaw.MeasurableQueueDAux
import PathLaws.Provider.KS.Spaces.SpatialCenterContinuous
import PathLaws.Provider.KS.Spaces.Y0Borel
import KPZErgodicity.Main.Green.BrownianReanchorMixing
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set
open scoped Topology

/-- The workload in Dunlap–Sørensen, `eq:Sdef`, is measurable by
`queue_maps_measurable_provider`. -/
theorem measurable_queueS (θ : Ioi (0 : ℝ)) : Measurable (queueS θ) := by
  -- Use the guarded input and forget only its integral witnesses.
  let input : Y0 θ → QueueDomain := fun f => ⟨(queueInput f).1, (queueInput f).2.1⟩
  have hm : Measurable input := (measurable_subtype_coe.comp measurable_queueInput).subtype_mk
  obtain ⟨Q, _, _, hQ, hmeas, _, _⟩ := queue_maps_measurable_provider unitTemperature
  -- The KH map gives the full workload as a measurable continuous path.
  have hEq : queueS θ = (fun w : C(ℝ, ℝ) => (w : ℝ → ℝ)) ∘ Q ∘ input := by
    funext f x
    obtain ⟨p, hp, he⟩ := (hQ (input f)).1
    have hp' : p = queueInput f := Subtype.ext hp
    exact ((he x).trans (congrArg (fun p => q unitTemperature p x) hp')).symm
  rw [hEq]
  exact (measurable_pi_iff.mpr ContinuousMap.measurable_eval).comp (hmeas.comp hm)

private theorem continuous_heightPath :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ _
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem heightPath_embedding :
    MeasurableEmbedding (fun f : HeightState => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) := by
  -- The compact-open readout is injective and the pinned slice is Borel.
  let : PolishSpace HeightProfile := GreensCDRP.Provider.ckpz_topology_polish.2
  have h := continuous_heightPath.measurableEmbedding
    (fun _ _ h => Subtype.ext (congrArg DFunLike.coe h))
  exact h.comp (MeasurableEmbedding.subtype_coe
    (isClosed_eq ((continuous_eval_const 0).comp continuous_heightPath)
      continuous_const).measurableSet)

private def centerHeightState (a : ℝ) (f : HeightState) : HeightState :=
  ⟨spatialCenterHeight a f.1, by simp [spatialCenterHeight, spatialCenter]⟩

private theorem measurable_centerHeightState (a : ℝ) : Measurable (centerHeightState a) := by
  apply Measurable.subtype_mk
  exact (spatialCenter_continuous_provider.comp
    (continuous_const.prodMk continuous_subtype_val)).measurable

private theorem muTheta_center (ρ a : ℝ) :
    IsProbabilityMeasure (muTheta ρ) ∧
      MeasurePreserving (centerHeightState a) (muTheta ρ) (muTheta ρ) := by
  let Q := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose
  have hQ := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure Q := hQ.1
  have hB : IsTwoSidedBrownianReal id Q :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q id).mpr hQ.2
  let c : brownianProfileDomain ρ → C(ℝ, ℝ) := Subtype.val
  let N (b : brownianProfileDomain ρ) :=
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  let H := logDensityState ∘ N
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have hN : Measurable N := measurable_brownian_normalized_profile ρ
  have hH : Measurable H := hlog.comp hN
  let : IsProbabilityMeasure (brownianStateLaw Q ρ) := brownian_state_law_probability Q hB ρ
  have hprob : IsProbabilityMeasure (muTheta ρ) :=
    (Measure.isProbabilityMeasure_map_iff hlog.aemeasurable).mpr inferInstance
  have hHlaw : (Q.comap c).map H = muTheta ρ := (Measure.map_map hlog hN).symm
  let E : HeightState → C(ℝ, ℝ) := fun f => ⟨f.1.1, f.1.2.1⟩
  have hE : MeasurableEmbedding E := heightPath_embedding
  have hc := MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain ρ)
  -- The profile domain has full Brownian measure, so forgetting the witness recovers Q.
  have hcLaw : (Q.comap c).map c = Q := by
    refine (hc.map_comap Q).trans (Measure.restrict_eq_self_of_ae_mem ?_)
    filter_upwards [brownian_profile_domain_ae Q hB ρ] with b hb
    exact ⟨⟨b, hb⟩, rfl⟩
  let L (b : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
    ⟨fun x => b x - b 0 + ρ * x,
      (b.continuous.sub continuous_const).add (continuous_const.mul continuous_id)⟩
  have hL : Measurable L := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ((ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval 0)).add_const _
  -- Logarithm and normalization give the pinned Brownian path with its drift.
  have hread : E ∘ H = L ∘ c := by
    funext b
    ext x
    change Real.log ((N b).1.1 x) = _
    rw [brownian_initial_state_pointwise ρ b x, Real.log_exp]
    rfl
  have hElaw : (muTheta ρ).map E = Q.map L := by
    rw [← hHlaw, Measure.map_map hE.measurable hH, hread, ← Measure.map_map hL hc.measurable, hcLaw]
  -- Centering the drifted path subtracts the value at a and leaves the drift unchanged.
  have hcenter : E ∘ centerHeightState a = reanchorPath a ∘ E := by
    funext f
    ext x
    change f.1.1 (a + x) - f.1.1 a = f.1.1 (x + a) - f.1.1 a
    rw [add_comm a x]
  have hcomm : reanchorPath a ∘ L = L ∘ reanchorPath a := by
    funext b
    ext x
    change (b (x + a) - b 0 + ρ * (x + a)) - (b a - b 0 + ρ * a) =
      (b (x + a) - b a) - (b (0 + a) - b a) + ρ * x
    rw [zero_add]
    ring
  -- Stationarity of Brownian increments transfers through the drift and the height readout.
  have hR := brownian_reanchor_measurePreserving Q hB a
  refine ⟨hprob, measurable_centerHeightState a, hE.map_injective ?_⟩
  rw [Measure.map_map hE.measurable (measurable_centerHeightState a), hcenter,
    ← Measure.map_map hR.measurable hE.measurable, hElaw,
    Measure.map_map hR.measurable hL, hcomm, ← Measure.map_map hL hR.measurable, hR.map_eq]

/-- The input centering from Dunlap–Sørensen, `lem:Dshift`, on the pinned queue domain. -/
def centerQueueInput (θ : Ioi (0 : ℝ)) (a : ℝ) (f : Y0 θ) : Y0 θ :=
  ⟨spatialCenterPair a f.1, spatialCenter_Y0_provider θ a f.1 f.2.1⟩

/-- The independent drifted Brownian input in Dunlap–Sørensen, Definition 2.9,
is invariant under centering by `brownian_reanchor_measurePreserving` in each coordinate. -/
theorem centerQueueInput_measurePreserving (θ : Ioi (0 : ℝ)) (a : ℝ) :
    MeasurePreserving (centerQueueInput θ a) (queueBrownianInput θ) (queueBrownianInput θ) := by
  let E := Y0.toHeightPair (θ := θ)
  let F : HeightState × HeightState → HeightProfile × HeightProfile :=
    Prod.map Subtype.val Subtype.val
  -- Forgetting the pins recovers the Borel inclusion of the input subtype.
  have hF : Measurable F := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hFinj : Function.Injective F := Subtype.val_injective.prodMap Subtype.val_injective
  have hcoe : MeasurableEmbedding (Subtype.val : Y0 θ → HeightProfile × HeightProfile) :=
    MeasurableEmbedding.subtype_coe (Y0_borel_provider θ)
  have hE : MeasurableEmbedding E := by
    refine ⟨fun _ _ h => hcoe.injective (congrArg F h), ?_, ?_⟩
    · exact ((measurable_fst.comp hcoe.measurable).subtype_mk).prodMk
        ((measurable_snd.comp hcoe.measurable).subtype_mk)
    · intro s hs
      rw [show E '' s = F ⁻¹' (Subtype.val '' s) by
        change _ = F ⁻¹' ((F ∘ E) '' s)
        rw [Set.image_comp, hFinj.preimage_image]]
      exact hF (hcoe.measurableSet_image.mpr hs)
  -- Center the independent coordinates separately under the Brownian product law.
  obtain ⟨hm, hminus⟩ := muTheta_center (-θ.1) a
  obtain ⟨hp, hplus⟩ := muTheta_center θ.1 a
  let : IsProbabilityMeasure (muTheta (-θ.1)) := hm
  let : IsProbabilityMeasure (muTheta θ.1) := hp
  have hprod := hminus.prod hplus
  have hEq : E ∘ centerQueueInput θ a =
      Prod.map (centerHeightState a) (centerHeightState a) ∘ E := rfl
  have hmeas : Measurable (centerQueueInput θ a) := by
    apply hE.measurable_comp_iff.mp
    rw [hEq]
    exact hprod.measurable.comp hE.measurable
  -- The inclusion is a measurable embedding and its pushforward is the full product law.
  have hlaw := (queueBrownianInput_hasLaw θ).map_eq
  refine ⟨hmeas, hE.map_injective ?_⟩
  rw [Measure.map_map hE.measurable hmeas, hEq,
    ← Measure.map_map hprod.measurable hE.measurable, hlaw, hprod.map_eq]

end PathLaws.KS

end
