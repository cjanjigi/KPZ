module

public import PathLaws.Frozen.KS.QueueLaw.QueueBrownianInput
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.Spaces.Y0Borel
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts
import PathLaws.Brownian.MaximalTail

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem y0_heightEmbedding (θ : Ioi (0 : ℝ)) :
    MeasurableEmbedding (Y0.toHeightPair (θ := θ)) := by
  let forget : HeightState × HeightState → ↥ckpz × ↥ckpz :=
    Prod.map Subtype.val Subtype.val
  have hforget : Measurable forget := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hinj : Function.Injective forget := Subtype.val_injective.prodMap Subtype.val_injective
  have hcoe : MeasurableEmbedding (Subtype.val : Y0 θ → ↥ckpz × ↥ckpz) :=
    MeasurableEmbedding.subtype_coe (Y0_borel_provider θ)
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact hcoe.injective (congrArg forget huv)
  · exact ((measurable_fst.comp hcoe.measurable).subtype_mk).prodMk
      ((measurable_snd.comp hcoe.measurable).subtype_mk)
  · intro s hs
    -- Forgetting the pins recovers the original inclusion into the height-profile pair.
    rw [show Y0.toHeightPair (θ := θ) '' s = forget ⁻¹' (Subtype.val '' s) by
      change _ = forget ⁻¹' ((forget ∘ Y0.toHeightPair) '' s)
      rw [Set.image_comp, hinj.preimage_image]]
    exact hforget (hcoe.measurableSet_image.mpr hs)

private theorem slope_of_linearBounds {l : Filter ℝ} (habs : Tendsto (abs : ℝ → ℝ) l atTop)
    (b : C(ℝ, ℝ)) (ρ : ℝ)
    (hb : ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| → |b x| ≤ a * |x|) :
    Tendsto (fun x : ℝ => (b x + ρ * x) / x) l (𝓝 ρ) := by
  -- Sublinearity controls the quotient at either end.
  have hzero : Tendsto (fun x : ℝ => b x / x) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := hb (ε / 2) (half_pos hε)
    filter_upwards [habs.eventually_ge_atTop (max R 1)] with x hx
    have hxpos : 0 < |x| := zero_lt_one.trans_le ((le_max_right R 1).trans hx)
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ hxpos).mpr (hR x ((le_max_left R 1).trans hx))).trans_lt
      (half_lt_self hε)
  have hdrift := hzero.add_const ρ
  rw [zero_add] at hdrift
  apply hdrift.congr'
  filter_upwards [habs.eventually_ge_atTop 1] with x hx
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hx)
  rw [add_div, mul_div_cancel_right₀ _ hx0]

private theorem brownian_height_slopes
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsTwoSidedBrownianReal id Q) (ρ : ℝ) :
    ∀ᵐ b ∂Q, b 0 = 0 ∧
      Tendsto (fun x : ℝ => (b x + ρ * x) / x) atTop (𝓝 ρ) ∧
      Tendsto (fun x : ℝ => (b x + ρ * x) / x) atBot (𝓝 ρ) := by
  -- Both half-lines share the almost sure Brownian growth event.
  have hgrowth := brownian_two_sided_ae_linear_growth_provider Q
    (fun _ : Fin 1 => id) (fun _ => hQ.1) (fun _ => hQ.2.1)
  filter_upwards [hQ.aemeasurable_and_zero_provider.2, hgrowth] with b hb hg
  have hbound (a : ℝ) (ha : 0 < a) :
      ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| → |b x| ≤ a * |x| := by
    obtain ⟨R, hR⟩ := (hg a ha).1
    exact ⟨R, hR 0⟩
  exact ⟨hb, slope_of_linearBounds tendsto_abs_atTop_atTop b ρ hbound,
    slope_of_linearBounds tendsto_abs_atBot_atTop b ρ hbound⟩

/-- Dunlap–Sørensen, Definition 2.9 and `eq:alwaysinX0`: the Brownian product
is carried by the pinned queue input space, so its inclusion recovers the product law. -/
theorem queueBrownianInput_hasLaw (θ : Ioi (0 : ℝ)) :
    HasLaw (Y0.toHeightPair (θ := θ)) ((muTheta (-θ.1)).prod (muTheta θ.1))
      (queueBrownianInput θ) := by
  let Q := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose
  have hQ := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure Q := hQ.1
  have hB : IsTwoSidedBrownianReal id Q :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q id).mpr hQ.2
  let D (ρ : ℝ) := Q.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
  let N (ρ : ℝ) (b : brownianProfileDomain ρ) :=
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩
  let H (ρ : ℝ) := logDensityState ∘ N ρ
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have hN (ρ : ℝ) : Measurable (N ρ) := measurable_brownian_normalized_profile ρ
  have hH (ρ : ℝ) : Measurable (H ρ) := hlog.comp (hN ρ)
  have hlaw (ρ : ℝ) : (D ρ).map (H ρ) = muTheta ρ := by
    -- The frozen height law maps the domain measure through normalization and logarithm.
    change (D ρ).map (H ρ) = ((D ρ).map (N ρ)).map logDensityState
    exact (Measure.map_map hlog (hN ρ)).symm
  have hslopes (ρ : ℝ) : ∀ᵐ b ∂D ρ,
      Tendsto (fun x : ℝ => (H ρ b).1.1 x / x) atTop (𝓝 ρ) ∧
      Tendsto (fun x : ℝ => (H ρ b).1.1 x / x) atBot (𝓝 ρ) := by
    -- Restrict the Brownian event to the domain used in the frozen measure.
    have he := (ae_restrict_iff_subtype (measurableSet_brownian_profile_domain ρ)).mp
      ((brownian_height_slopes Q hB ρ).filter_mono ae_restrict_le)
    filter_upwards [he] with b hb
    -- On the pinned event the logarithm of the normalized density is the drifted path.
    have hval (x : ℝ) : (H ρ b).1.1 x = b.1 x + ρ * x := by
      change Real.log ((N ρ b).1.1 x) = _
      rw [show (N ρ b).1.1 x = Real.exp (b.1 x - b.1 0 + ρ * x) from
        brownian_initial_state_pointwise ρ b x, Real.log_exp, hb.1, sub_zero]
    simpa only [hval] using hb.2
  let M := (muTheta (-θ.1)).prod (muTheta θ.1)
  let E := Y0.toHeightPair (θ := θ)
  have hE := y0_heightEmbedding θ
  have hfull : ∀ᵐ p ∂M, p ∈ range E := by
    -- Independence gives the product of the two restricted Brownian laws.
    change ∀ᵐ p ∂(muTheta (-θ.1)).prod (muTheta θ.1), p ∈ range E
    rw [← hlaw (-θ.1), ← hlaw θ.1, Measure.map_prod_map _ _ (hH _) (hH _)]
    apply (ae_map_iff ((hH _).prodMap (hH _)).aemeasurable hE.measurableSet_range).mpr
    have hm := (Measure.quasiMeasurePreserving_fst (μ := D (-θ.1)) (ν := D θ.1)).ae (hslopes (-θ.1))
    have hp := (Measure.quasiMeasurePreserving_snd (μ := D (-θ.1)) (ν := D θ.1)).ae (hslopes θ.1)
    filter_upwards [hm, hp] with p hm hp
    let u := H (-θ.1) p.1
    let v := H θ.1 p.2
    refine ⟨⟨(u.1, v.1), ⟨hm.1, hm.2, hp.1, hp.2⟩,
      (mem_pinned_iff_provider u.1).mpr u.2, (mem_pinned_iff_provider v.1).mpr v.2⟩, rfl⟩
  -- Pushing the comap through its embedding restricts to a full-mass range.
  exact ⟨hE.measurable.aemeasurable,
    (hE.map_comap M).trans (Measure.restrict_eq_self_of_ae_mem hfull)⟩

end PathLaws.KS

end
