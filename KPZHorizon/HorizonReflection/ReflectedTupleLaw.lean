module

public import KPZHorizon.HorizonReflection.FixedDrift
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannReflectionJointLaw
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueTestActions

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- H `itm:reflinv`, KH-E23, conditional on the canonical model from
`exists_canonical_horizon_busemann` from `KH-PROVE-LAST-MODEL` and
`identDistrib_busemann_horizon_readout` from `KH-PROVE-LAST-IDENTIFY`. -/
theorem horizon_reflected_ordered_tuple_law_of_deps
    (h_model : ∃ (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
      (_R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B : HermiteSobolev.HDual → SignedCocycle),
      GreensCDRP.IsWhiteNoise P.1 W ∧
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω) ∧
      GreensCDRP.IsNormalizedGreenField P.1 W Z ∧
      is_original_noise_busemann P.1 W Z B)
    (h_identify : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B)
      (β : PositiveTemperature) (μ : Measure HorizonPath) (_hμ : is_kpz_horizon_law β μ),
      ∃ V : HermiteSobolev.HDual → HorizonPath,
        @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance V ∧
        (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
          (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
          horizonLeftProfile (V ω) l x =
            B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) ∧
        @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
          (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
          V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P.1) μ)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∀ (n : ℕ) (lam : OrderedDrifts n),
      IdentDistrib
        (fun F : HorizonPath => fun i =>
          (F.1 (-lam.1 i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩)
        (fun F : HorizonPath => fun i => F.1 (lam.1 i)) μ μ := by
  intro n lam
  -- Choose one canonical model and its simultaneous signed readout.
  obtain ⟨ι, U, R, P, W, Z, B, hW, hrecall, hZ, hB⟩ := h_model
  obtain ⟨V, hV, hform, hlaw⟩ := h_identify ι P W hW hrecall Z hZ B hB β μ hμ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  -- Project the joint cocycle law onto the normalized plus profiles.
  let proj : SignedCocycle → (Fin n → C(ℝ, ℝ)) := fun b i =>
    ⟨fun x => b (lam.1 i / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1,
      by fun_prop⟩
  have hproj : Measurable proj := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (lam.1 i / β.1) .plus) :=
      Measurable.of_comap_le (le_iSup_of_le _ (le_iSup_of_le _ le_rfl))
    exact ((ContinuousMap.measurable_eval _).comp hev).div_const _
  have href := (busemann_reflection_joint_law_provider ι P W hW hrecall Z hZ B hB).comp hproj
  -- Identify the projected original and reflected cocycles on the common event.
  have hplus : (fun ω => proj (B ω)) =ᵐ[HermiteSobolev.completedMeasure P.1]
      (fun ω i => (V ω).1 (lam.1 i)) := by
    filter_upwards [hform] with ω hω
    funext i
    apply ContinuousMap.ext
    intro x
    exact (hω _ _).1.symm
  have hminus : (fun ω => proj (signedCocycleReflection (B ω))) =ᵐ[HermiteSobolev.completedMeasure P.1]
      (fun ω i => (horizonLeftProfile (V ω) (-lam.1 i)).comp
        ⟨fun x : ℝ => -x, continuous_neg⟩) := by
    filter_upwards [hform] with ω hω
    funext i
    apply ContinuousMap.ext
    intro x
    simp only [proj, signedCocycleReflection, busemannSignSwap, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply]
    convert (hω (-lam.1 i) (-x)).2.symm using 1; simp only [neg_div, mul_neg, neg_zero]
  -- Transfer both profile tuples through the law of the same readout.
  have hright : Measurable (fun F : HorizonPath => fun i => F.1 (lam.1 i)) := by
    exact Measurable.of_eval fun i => (measurable_pi_apply _).comp
      (comap_measurable (fun F : HorizonPath => F.1))
  have hleft : Measurable (fun F : HorizonPath => fun i => horizonReflectedFamily F (lam.1 i)) := by
    exact Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_horizon_reflected_family
  have hidright := hlaw.comp hright
  have hidleft := hlaw.comp hleft
  have hmid := (IdentDistrib.of_ae_eq href.aemeasurable_fst hminus).symm.trans
    (href.trans (IdentDistrib.of_ae_eq href.aemeasurable_snd hplus))
  have hresult := hidleft.symm.trans (hmid.trans hidright)
  -- Fixed deterministic drifts share simultaneous left-profile agreement.
  have heq := horizon_reflected_family_ae_eq_finite β μ hμ lam.1
  exact (IdentDistrib.of_ae_eq hresult.aemeasurable_fst (by filter_upwards [heq] with F hF; funext i; exact hF i)).symm.trans hresult

end KPZHorizon
