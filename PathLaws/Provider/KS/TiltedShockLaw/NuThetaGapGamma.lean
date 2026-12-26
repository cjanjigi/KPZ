module

public import PathLaws.Frozen.KS.TiltedShockLaw.R
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
import PathLaws.Frozen.KS.TiltedShockLaw.ReanchoredWeight
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableGapDerivative
import PathLaws.Frozen.KS.QueueLaw.NuThetaPushforward
import PathLaws.Frozen.KH.StationaryOCYBurke.ReciprocalExponentialFunctionalGammaOfFull
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero
import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw
import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianRealAemeasurableAndZero
import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianRealReanchor
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
import KPZErgodicity.Main.Green.BrownianStateInvariance

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private theorem queueGap_hasDerivAt (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    HasDerivAt (gap (queueD θ f).1.1 (queueD θ f).1.2) (reanchoredWeight f x)⁻¹ x := by
  let p := queueInput f
  have hI (y : ℝ) := (p.2.2 y).2
  -- Cancel the endpoint factors and write the log ratio as a difference of logs.
  have hgap : gap (queueD θ f).1.1 (queueD θ f).1.2 =
      fun y => Real.log (cumulativeWeight f y) - Real.log (cumulativeWeight f 0) := by
    funext y
    change d unitTemperature p y - p.1.1 y = _
    rw [d, q_eq_log_weightIntegral, q_eq_log_weightIntegral, p.1.1.2, p.1.2.2]
    simp only [show unitTemperature.1 = 1 from rfl, inv_one, one_mul, sub_self, zero_add]
    change p.1.2 y + (p.1.1 y - p.1.2 y + Real.log (cumulativeWeight f y)) -
      Real.log (cumulativeWeight f 0) - p.1.1 y = _
    ring
  -- Differentiate the cumulative weight and apply the logarithm's chain rule.
  rw [hgap]
  have hd := (hasDerivAt_integral_Iic (continuous_queueWeight _ _ _) (fun y => (hI y).1) x).log
    (hI x).2.ne'
  have hinv : (reanchoredWeight f x)⁻¹ =
      queueWeight unitTemperature p.1.1 p.1.2 x / cumulativeWeight f x := by
    change (queueIntegral unitTemperature p x)⁻¹ = _
    rw [queueIntegral_eq_weightIntegral, mul_inv_rev, ← Real.exp_neg, div_eq_mul_inv, mul_comm]
    unfold queueWeight
    rw [← mul_neg, neg_sub]
  rw [hinv]
  exact hd.sub_const _

private noncomputable def removeDrift (ρ : ℝ) (f : HeightState) : C(ℝ, ℝ) :=
  ⟨f.1.1, f.1.2.1⟩ - linearDriftPath ρ

private theorem removeDrift_measurable (ρ : ℝ) : Measurable (removeDrift ρ) := by
  have hpath : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ TopologicalSpace.induced _ _
    rw [ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  exact ((hpath.comp continuous_subtype_val).sub continuous_const).measurable

private theorem removeDrift_hasLaw (ρ : ℝ) :
    HasLaw (removeDrift ρ)
      (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists.choose
      (muTheta ρ) := by
  let law := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists
  let Q := law.choose
  let : IsProbabilityMeasure Q := law.choose_spec.1
  have hQ := (isTwoSidedBrownianReal_iff_drift_one_zero Q id).mpr law.choose_spec.2
  let A := Q.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
  let N (b : brownianProfileDomain ρ) :=
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  have hS := measurableSet_brownian_profile_domain ρ
  -- The restriction to admissible data has full Brownian measure.
  have hA : A.map Subtype.val = Q := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem]
    exact brownian_profile_domain_ae Q hQ ρ
  obtain ⟨_, _, _, _, _, _, _, hLog⟩ := exp_log_homeomorphisms
  refine ⟨(removeDrift_measurable ρ).aemeasurable, ?_⟩
  change (brownianHeightLaw Q ρ).map _ = Q
  rw [brownianHeightLaw, brownianStateLaw,
    Measure.map_map (removeDrift_measurable ρ) hLog.measurable,
    Measure.map_map ((removeDrift_measurable ρ).comp hLog.measurable)
      (measurable_brownian_normalized_profile ρ)]
  change A.map (removeDrift ρ ∘ logDensityState ∘ N) = Q
  rw [← hA]
  apply Measure.map_congr
  have hpin := ((MeasurableEmbedding.subtype_coe hS).ae_map_iff (μ := A)
    (p := fun b => b 0 = 0)).mp (hA.symm ▸ hQ.aemeasurable_and_zero.2)
  -- The height logarithm reverses the exponential. Pinning removes the normalization.
  filter_upwards [hpin] with b hb
  ext y
  change Real.log ((N b).1.1 y) - ρ * y = b.1 y
  rw [brownian_initial_state_pointwise, Real.log_exp, hb, sub_zero, add_sub_cancel_right]

private theorem queue_gap_hasLaw (θ : Ioi (0 : ℝ)) (x : ℝ) :
    HasLaw (fun f : Y0 θ => gapDerivative (queueD θ f).1.1 (queueD θ f).1.2 x)
      (gammaMeasure (2 * θ.1) 1) (queueBrownianInput θ) := by
  let P := queueBrownianInput θ
  let law := (existsUnique_two_sided_brownian_with_drift_law 1 0 zero_lt_one).exists
  let Q := law.choose
  let : IsProbabilityMeasure Q := law.choose_spec.1
  let b₁ := fun f : Y0 θ => removeDrift (-θ.1) (Y0.toHeightPair f).1
  let b₂ := fun f : Y0 θ => removeDrift θ.1 (Y0.toHeightPair f).2
  -- Remove the two drifts in the input product law to get independent Brownian paths.
  have hIn : Measurable (Y0.toHeightPair (θ := θ)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hPair := (nuTheta_pushforward θ).1.measurePreserving hIn
  have h₁ := (removeDrift_hasLaw (-θ.1)).measurePreserving (removeDrift_measurable _)
  have h₂ := (removeDrift_hasLaw θ.1).measurePreserving (removeDrift_measurable _)
  let : IsProbabilityMeasure (muTheta (-θ.1)) := h₁.hasLaw.isProbabilityMeasure
  let : IsProbabilityMeasure (muTheta θ.1) := h₂.hasLaw.isProbabilityMeasure
  have hprod := (h₁.prod h₂).comp hPair
  let : IsProbabilityMeasure P := hprod.hasLaw.isProbabilityMeasure
  have hfst : MeasurePreserving b₁ P Q := measurePreserving_fst.comp hprod
  have hsnd : MeasurePreserving b₂ P Q := measurePreserving_snd.comp hprod
  have hind : IndepFun b₁ b₂ P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst.hasLaw hsnd.hasLaw).2 hprod.hasLaw
  -- The difference has variance two, so dividing by √2 gives unit variance.
  let B : Y0 θ → C(ℝ, ℝ) := fun f => (-(Real.sqrt 2)⁻¹) • b₁ f + (Real.sqrt 2)⁻¹ • b₂ f
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hv : (-(Real.sqrt 2)⁻¹) ^ 2 * 1 + ((Real.sqrt 2)⁻¹) ^ 2 * 1 = 1 := by
    rw [neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hB : IsTwoSidedBrownianReal B P := by
    apply (isTwoSidedBrownianReal_iff_drift_one_zero P _).2
    simpa only [B, hv, mul_zero, add_zero, id_eq] using brownian_linear_combination
      (brownian_drift_of_identDistrib law.choose_spec.2 (HasLaw.id.identDistrib hfst.hasLaw))
      (brownian_drift_of_identDistrib law.choose_spec.2 (HasLaw.id.identDistrib hsnd.hasLaw)) hind
      (-(Real.sqrt 2)⁻¹) ((Real.sqrt 2)⁻¹) (hv.symm ▸ zero_lt_one)
  have hdiff (f : Y0 θ) (z : ℝ) :
      Real.sqrt 2 * B f z = f.1.2.1 z - f.1.1.1 z - (2 * θ.1) * z := by
    change Real.sqrt 2 * (-(Real.sqrt 2)⁻¹ * (f.1.1.1 z - -θ.1 * z) +
      (Real.sqrt 2)⁻¹ * (f.1.2.1 z - θ.1 * z)) = _
    field_simp [hs]
    ring
  -- Center the increments at x and apply the KH law to this unit Brownian path.
  obtain ⟨G, hG, hlaw⟩ := StationaryOCY.reciprocal_exponential_functional_gamma_of_full
    P (fun f => reanchorPath x (B f)) (hB.reanchor x).1 unitTemperature (2 * θ.1)
    (mul_pos zero_lt_two θ.2)
  simp only [show unitTemperature.1 = 1 from rfl, inv_one, mul_one, one_pow] at hlaw
  apply hlaw.congr
  filter_upwards [hG] with f hf
  let k := queueKernel unitTemperature (queueInput f).1.1 (queueInput f).1.2 x
  -- Under y ↦ y + x the anchored KH integrand is the queue kernel.
  have hk (y : ℝ) : k (y + x) =
      Real.exp (Real.sqrt 2 * unitTemperature.1 * reanchorPath x (B f) y +
        (2 * θ.1) * unitTemperature.1 * y) := by
    apply congrArg Real.exp
    change 1 * ((f.1.1.1 x - f.1.1.1 (y + x)) - (f.1.2.1 x - f.1.2.1 (y + x))) =
      Real.sqrt 2 * 1 * (B f (y + x) - B f x) + (2 * θ.1) * 1 * y
    simp only [one_mul, mul_one, mul_sub, hdiff]
    ring
  have htranslate : reanchoredWeight f x = ∫ y in Iic (0 : ℝ), k (y + x) := by
    change (∫ y in Iic x, k y) = _
    have hm := (MeasurableEquiv.addRight x).measurableEmbedding.setIntegral_map
      (μ := (volume : Measure ℝ)) k (Iic x)
    rw [show (⇑(MeasurableEquiv.addRight x) : ℝ → ℝ) = (· + x) from rfl,
      map_add_right_eq_self] at hm
    simpa only [preimage_add_const_Iic, sub_self] using hm
  rw [(queueGap_hasDerivAt θ f x).deriv, htranslate]
  simp_rw [hk]
  exact hf.2.2.2.symm

/-- The gap derivative has Gamma shape 2θ and rate one at every point, and
equals 2θR at zero in the queue realization (S, `eq:deriv-intro` and `eq:Rdef`,
with the coordinate order in KS-E20). -/
theorem nuTheta_gap_gamma_provider (θ : Ioi (0 : ℝ)) :
    (∀ x : ℝ, HasLaw (fun p : HeightState × HeightState =>
      gapDerivative p.1.1 p.2.1 x) (gammaMeasure (2 * θ.1) 1) (nuTheta θ)) ∧
    ∀ᵐ f ∂queueBrownianInput θ,
      let p := queueD θ f
      gapDerivative p.1.1 p.1.2 0 = (2 * θ.1) * R θ f := by
  constructor
  · intro x
    -- Push the law of the queue readout forward to the pinned height pair.
    exact HasLaw.comp_of_hasLaw_comp (measurable_gapDerivative x).aemeasurable
      (nuTheta_pushforward θ).2 HasLaw.id (queue_gap_hasLaw θ x)
  · apply ae_of_all
    intro f
    -- At zero the queue paths are pinned, so the endpoint factor is one.
    change deriv (gap (queueD θ f).1.1 (queueD θ f).1.2) 0 = _
    rw [(queueGap_hasDerivAt θ f 0).deriv]
    have hweight : reanchoredWeight f 0 = cumulativeWeight f 0 := by
      change queueIntegral unitTemperature (queueInput f) 0 = _
      rw [queueIntegral_eq_weightIntegral, (queueInput f).1.1.2, (queueInput f).1.2.2,
        sub_self, mul_zero, Real.exp_zero, one_mul]
    rw [hweight, R, ← mul_assoc, mul_one_div_cancel (mul_pos zero_lt_two θ.2).ne', one_mul]

end PathLaws.KS.TiltedShockLawLocal

end
