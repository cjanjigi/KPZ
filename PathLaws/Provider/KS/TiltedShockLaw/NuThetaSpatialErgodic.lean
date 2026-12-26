module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.SpatialCenterOnX0
public import Mathlib.Dynamics.Ergodic.Ergodic
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import PathLaws.Frozen.KS.QueueLaw.MeasurableQueueD
import PathLaws.Frozen.KS.QueueLaw.QueueDSpatialCenter
import PathLaws.Frozen.KS.Spaces.SpatialCenterY0
import PathLaws.Frozen.KS.Spaces.SpatialCenterContinuous
import PathLaws.Frozen.KS.VShapeLimits.QueueBrownianInputHasLaw
import PathLaws.Frozen.KS.VShapeLimits.Y0ToHeightPairEmbedding
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
import KPZErgodicity.Main.Green.BrownianReanchorMixing
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts
import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero
import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianRealAemeasurableAndZero
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
import ErgodicTheory.ProductMixing

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

private noncomputable def standardBrownian : Measure C(ℝ, ℝ) :=
  (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose

private instance : IsProbabilityMeasure standardBrownian :=
  (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose_spec.1

private theorem standardBrownian_isBrownian :
    IsTwoSidedBrownianReal (fun b => b) standardBrownian :=
  (isTwoSidedBrownianReal_iff_drift_one_zero standardBrownian id).mpr
    (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose_spec.2

private noncomputable def removeDrift (ρ : ℝ) (f : HeightState) : C(ℝ, ℝ) :=
  ⟨f.1.1, f.1.2.1⟩ - linearDriftPath ρ

private theorem removeDrift_embedding (ρ : ℝ) : MeasurableEmbedding (removeDrift ρ) := by
  -- The height topology contains the compact-open topology, and linear drift is reversible.
  let : PolishSpace HeightProfile := GreensCDRP.ckpz_topology_polish.2
  have hc : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  have hp : MeasurableSet {f : HeightProfile | f.1 0 = 0} :=
    (isClosed_eq ((continuous_eval_const 0).comp hc) continuous_const).measurableSet
  have hpath : Continuous (fun f : HeightProfile =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ)) - linearDriftPath ρ) := hc.sub continuous_const
  refine (hpath.measurableEmbedding ?_).comp (MeasurableEmbedding.subtype_coe hp)
  intro f g h
  exact Subtype.ext (congrArg DFunLike.coe (sub_left_inj.mp h))

private theorem removeDrift_measurePreserving (ρ : ℝ) :
    MeasurePreserving (removeDrift ρ) (muTheta ρ) standardBrownian := by
  let Q := standardBrownian
  let c : brownianProfileDomain ρ → C(ℝ, ℝ) := Subtype.val
  let D := Q.comap c
  let N (b : brownianProfileDomain ρ) :=
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  let H := logDensityState ∘ N
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms.2.2.2.2.2.2.2.measurable
  have hN : Measurable N := measurable_brownian_normalized_profile ρ
  have hH : Measurable H := hlog.comp hN
  have hHlaw : D.map H = muTheta ρ := (Measure.map_map hlog hN).symm
  have hc : MeasurableEmbedding c :=
    MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain ρ)
  -- The normalization domain has full Brownian mass, so its inclusion recovers the original law.
  have hcLaw : D.map c = Q := by
    refine (hc.map_comap Q).trans (Measure.restrict_eq_self_of_ae_mem ?_)
    filter_upwards [brownian_profile_domain_ae Q standardBrownian_isBrownian ρ] with b hb
    exact ⟨⟨b, hb⟩, rfl⟩
  -- On pinned Brownian paths, subtracting the drift after taking logs recovers the input.
  have hpin : ∀ᵐ b ∂D, c b 0 = 0 := by
    have hzero : ∀ᵐ b : C(ℝ, ℝ) ∂Q, b 0 = 0 :=
      standardBrownian_isBrownian.aemeasurable_and_zero.2
    rw [← hcLaw] at hzero
    exact (ae_map_iff hc.measurable.aemeasurable
      ((ContinuousMap.measurable_eval 0) (measurableSet_singleton 0))).mp hzero
  have hread : removeDrift ρ ∘ H =ᵐ[D] c := by
    filter_upwards [hpin] with b hb
    ext x
    change Real.log ((N b).1.1 x) - ρ * x = c b x
    rw [brownian_initial_state_pointwise ρ b x, Real.log_exp]
    change c b x - c b 0 + ρ * x - ρ * x = c b x
    rw [hb, sub_zero, add_sub_cancel_right]
  have hm := (removeDrift_embedding ρ).measurable
  exact ⟨hm, by rw [← hHlaw, Measure.map_map hm hH, Measure.map_congr hread, hcLaw]⟩

private def centerInput (θ : Ioi (0 : ℝ)) (x : ℝ) (f : Y0 θ) : Y0 θ :=
  ⟨spatialCenterPair x f.1, spatialCenter_Y0 θ x f.1 f.2.1⟩

private theorem measurable_centerPair (x : ℝ) : Measurable (spatialCenterPair x) := by
  have hm : Measurable (spatialCenterHeight x) :=
    (spatialCenter_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  exact hm.prodMap hm

private noncomputable def inputBrownianPaths (θ : Ioi (0 : ℝ)) :
    Y0 θ → C(ℝ, ℝ) × C(ℝ, ℝ) :=
  Prod.map (removeDrift (-θ.1)) (removeDrift θ.1) ∘ Y0.toHeightPair

private theorem inputBrownianPaths_embedding (θ : Ioi (0 : ℝ)) :
    MeasurableEmbedding (inputBrownianPaths θ) :=
  ((removeDrift_embedding (-θ.1)).prodMap (removeDrift_embedding θ.1)).comp
    (VShapeLimitsLocal.Y0_toHeightPair_embedding θ)

private theorem inputBrownianPaths_measurePreserving (θ : Ioi (0 : ℝ)) :
    MeasurePreserving (inputBrownianPaths θ) (queueBrownianInput θ)
      (standardBrownian.prod standardBrownian) := by
  -- The pinned input inclusion has the independent drifted law of Definition 2.9.
  have hminus := removeDrift_measurePreserving (-θ.1)
  have hplus := removeDrift_measurePreserving θ.1
  let : IsProbabilityMeasure (muTheta (-θ.1)) :=
    (Measure.isProbabilityMeasure_map_iff hminus.aemeasurable).mp (hminus.map_eq ▸ inferInstance)
  let : IsProbabilityMeasure (muTheta θ.1) :=
    (Measure.isProbabilityMeasure_map_iff hplus.aemeasurable).mp (hplus.map_eq ▸ inferInstance)
  have hin := VShapeLimitsLocal.queueBrownianInput_hasLaw θ
  exact (hminus.prod hplus).comp
    ⟨(VShapeLimitsLocal.Y0_toHeightPair_embedding θ).measurable, hin.map_eq⟩

private theorem inputBrownianPaths_center (θ : Ioi (0 : ℝ)) (x : ℝ) :
    Function.Semiconj (inputBrownianPaths θ) (centerInput θ x)
      (Prod.map (reanchorPath x) (reanchorPath x)) := by
  -- Reanchoring a height subtracts its value at x, and reanchoring its drift subtracts ρ * x.
  have h (ρ : ℝ) (f : HeightState) :
      removeDrift ρ (spatialCenterPinned x f.1) = reanchorPath x (removeDrift ρ f) := by
    ext y
    change f.1.1 (x + y) - f.1.1 x - ρ * y =
      (f.1.1 (y + x) - ρ * (y + x)) - (f.1.1 x - ρ * x)
    rw [add_comm x y]
    ring
  intro f
  exact Prod.ext (h (-θ.1) (Y0.toHeightPair f).1) (h θ.1 (Y0.toHeightPair f).2)

private theorem centerInput_measurePreserving (θ : Ioi (0 : ℝ)) (x : ℝ) :
    MeasurePreserving (centerInput θ x) (queueBrownianInput θ) (queueBrownianInput θ) := by
  have hm : Measurable (centerInput θ x) :=
    ((measurable_centerPair x).comp measurable_subtype_coe).subtype_mk
  have hB := brownian_reanchor_measurePreserving standardBrownian standardBrownian_isBrownian x
  have he := inputBrownianPaths_embedding θ
  have hE := inputBrownianPaths_measurePreserving θ
  -- Preservation of the Brownian product law implies preservation on the embedded input carrier.
  refine ⟨hm, he.map_injective ?_⟩
  rw [Measure.map_map he.measurable hm, (inputBrownianPaths_center θ x).comp_eq,
    ← Measure.map_map (hB.prod hB).measurable he.measurable, hE.map_eq, (hB.prod hB).map_eq]

private theorem centerInput_self_correlation (θ : Ioi (0 : ℝ)) (A : Set (Y0 θ))
    (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ => (queueBrownianInput θ).real
      (A ∩ centerInput θ (n : ℝ) ⁻¹' A)) atTop
      (𝓝 ((queueBrownianInput θ).real A * (queueBrownianInput θ).real A)) := by
  let E := inputBrownianPaths θ
  let P := standardBrownian.prod standardBrownian
  let R (n : ℕ) := Prod.map (reanchorPath (n : ℝ)) (reanchorPath (n : ℝ))
  let B := E '' A
  have he := inputBrownianPaths_embedding θ
  have hE := inputBrownianPaths_measurePreserving θ
  have hB : MeasurableSet B := he.measurableSet_image.mpr hA
  have hpre : E ⁻¹' B = A := he.injective.preimage_image A
  have hmass : P.real B = (queueBrownianInput θ).real A := by
    rw [← hE.measureReal_preimage hB.nullMeasurableSet, hpre]
  have hpres (n : ℕ) :=
    brownian_reanchor_measurePreserving standardBrownian standardBrownian_isBrownian (n : ℝ)
  -- The two one-coordinate mixing limits give the joint Brownian mixing limit.
  have hlim := ErgodicTheory.tendsto_prod_inter_preimage standardBrownian standardBrownian
    (fun n : ℕ => reanchorPath (n : ℝ)) (fun n : ℕ => reanchorPath (n : ℝ)) atTop
    hpres hpres (brownian_reanchor_mixing standardBrownian standardBrownian_isBrownian)
    (brownian_reanchor_mixing standardBrownian standardBrownian_isBrownian) B B hB hB
  change Tendsto (fun n => P.real (B ∩ R n ⁻¹' B)) atTop (𝓝 (P.real B * P.real B)) at hlim
  rw [hmass] at hlim
  -- Measure preservation and covariance identify each correlation on the two carriers.
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hmeas : Measurable (R n) := ((hpres n).prod (hpres n)).measurable
  rw [← hE.measureReal_preimage (hB.inter (hmeas hB)).nullMeasurableSet,
    preimage_inter, ← preimage_comp, ← (inputBrownianPaths_center θ (n : ℝ)).comp_eq,
    preimage_comp, hpre]

private theorem centerInput_ae_empty_or_univ (θ : Ioi (0 : ℝ)) (A : Set (Y0 θ))
    (hA : MeasurableSet A)
    (hInv : ∀ x : ℝ, centerInput θ x ⁻¹' A =ᵐ[queueBrownianInput θ] A) :
    EventuallyEmptyOrUniv A (ae (queueBrownianInput θ)) := by
  let μ := queueBrownianInput θ
  have hE := inputBrownianPaths_measurePreserving θ
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mp (hE.map_eq ▸ inferInstance)
  -- An invariant event has constant self-correlation equal to its own probability.
  have hlim := centerInput_self_correlation θ A hA
  have hconst (n : ℕ) : μ.real (A ∩ centerInput θ (n : ℝ) ⁻¹' A) = μ.real A := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hInv (n : ℝ)] with f hf
    change (f ∈ A ∧ f ∈ centerInput θ (n : ℝ) ⁻¹' A) = (f ∈ A)
    rw [hf, and_self]
  have hid : μ.real A = μ.real A * μ.real A :=
    tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr' (Eventually.of_forall hconst))
  have hzero : μ.real A * (μ.real A - 1) = 0 := by
    rw [mul_sub, mul_one, ← hid, sub_self]
  rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp hzero with h | h
  · exact Or.inl (ae_eq_empty.mpr ((measureReal_eq_zero_iff (measure_ne_top μ A)).mp h))
  · right
    apply ae_eq_univ.mpr
    apply (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp
    have hcompl := measureReal_add_measureReal_compl (μ := μ) hA
    rw [probReal_univ, sub_eq_zero.mp h] at hcompl
    linarith

/-- Spatial reanchoring preserves ν_θ and invariant measurable events have
probability zero or one. This is the spatial ergodicity used in Dunlap–Sørensen,
Lemma `lem:nuhatexpectation`, by `eq:nuthetadef` and queue covariance `lem:Dshift`. -/
theorem nuTheta_spatial_ergodic_provider (θ : Ioi (0 : ℝ)) :
    (∀ x : ℝ, MeasurePreserving (spatialCenterOnX0 θ x) (nuThetaOnX0 θ) (nuThetaOnX0 θ)) ∧
    ∀ A : Set (X0 θ), MeasurableSet A →
      (∀ x : ℝ, spatialCenterOnX0 θ x ⁻¹' A =ᵐ[nuThetaOnX0 θ] A) →
      EventuallyEmptyOrUniv A (ae (nuThetaOnX0 θ)) := by
  -- The Borel embedding of the output carrier identifies the restricted law with the queue law.
  have he := X0_toHeightPair_embedding θ
  have hq := measurable_queueD θ
  have hqLaw : MeasurePreserving (queueD θ) (queueBrownianInput θ) (nuThetaOnX0 θ) := by
    refine ⟨hq, ?_⟩
    rw [nuThetaOnX0, nuTheta, ← Measure.map_map he.measurable hq, he.comap_map]
  -- Lemma Dshift makes the queue intertwine the two spatial reanchoring maps.
  have hcov (x : ℝ) : Function.Semiconj (queueD θ) (centerInput θ x)
      (spatialCenterOnX0 θ x) :=
    fun f => Subtype.ext (queueD_spatialCenter θ f x).symm
  constructor
  · intro x
    have hm : Measurable (spatialCenterOnX0 θ x) :=
      ((measurable_centerPair x).comp measurable_subtype_coe).subtype_mk
    exact hqLaw.of_semiconj (centerInput_measurePreserving θ x) (hcov x) hm
  · intro A hA hInv
    -- Pull the invariant event back to the input, then transfer its zero–one law to ν_θ.
    apply (hqLaw.aeconst_preimage hA.nullMeasurableSet).mp
    apply centerInput_ae_empty_or_univ θ _ (hq hA)
    intro x
    have hpull := hqLaw.quasiMeasurePreserving.ae (hInv x)
    filter_upwards [hpull] with f hf
    change (queueD θ (centerInput θ x f) ∈ A) = (queueD θ f ∈ A)
    rwa [hcov x f]

end PathLaws.KS.TiltedShockLawLocal

end
