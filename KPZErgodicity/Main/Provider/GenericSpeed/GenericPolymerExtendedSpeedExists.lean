module

public import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimitFixedSlope
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericRatioMartingaleConvergence
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.AppendixC.FieldCarriers
public import GreensCDRP.CanonicalNoise.Identification
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import HermiteSobolev.Space.ProbabilitySpaceModel

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory

-- Disintegrate the joint law of the field and its sample, keeping the field fixed.
private theorem ae_exists_green_sample
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (G : A → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G) (p : A → Prop) (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ g ∂μ.map G, ∃ a, G a = g ∧ p a := by
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let K := condDistrib id G μ
  have hNae : ∀ᵐ a ∂μ, a ∈ Nᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hN
  have hjoint : ∀ᵐ ga : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × A ∂(μ.map G) ⊗ₘ K,
      G ga.2 = ga.1 ∧ ga.2 ∈ Nᶜ := by
    rw [ProbabilityTheory.compProd_map_condDistrib hG.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable
      ((measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst).inter
        (measurable_snd hNm.compl))).2
      (by filter_upwards [hNae] with a ha using ⟨rfl, ha⟩)
  have hcond := Measure.ae_ae_of_ae_compProd hjoint
  filter_upwards [hcond] with g hg
  obtain ⟨a, heq, ha⟩ := hg.exists
  exact ⟨a, heq, Classical.byContradiction fun h => ha (hsub h)⟩

private theorem ae_green_rational_directions
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    (hlaw : ν.map (fun γ : AppendixCExtension.Gamma => γ.1) =
      M.probability.map ((fun z => GreensCDRP.sheGreen z 1) ∘ M.green)) :
    ∀ᵐ γ ∂ν, ∃ (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle),
      GreensCDRP.sheGreen z 1 = γ.1 ∧
      (∀ q : ℚ, ∃ hq : (q : ℝ) ∈ equalSignDomain b,
        is_point_busemann_limit z b ⟨q, hq⟩) ∧
      (∀ (q : ℚ) (r x s y t w : ℝ),
        b q .minus ((r, x), (s, y)) + b q .minus ((s, y), (t, w)) =
          b q .minus ((r, x), (t, w))) ∧
      ∀ (q : ℚ) (t : ℝ), Tendsto (busemannAnchoredSpatialGrowthError (b q .minus) q t)
        (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) := by
  classical
  -- Construct all point limits and growth bounds on a common canonical event.
  obtain ⟨ι, _, _, μ, W, _, hwhite, hrecall, _⟩ :=
    HermiteSobolev.exists_probability_space_model_provider
  let : IsProbabilityMeasure μ.1 := μ.property.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux μ.1 W).mp hwhite
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField
    HermiteSobolev.HDual μ.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι μ W hW hrecall Z hZ
  have hpoint (q : ℚ) : ∀ᵐ ω ∂HermiteSobolev.completedMeasure μ.1,
      ∃ hq : (q : ℝ) ∈ equalSignDomain (B ω), is_point_busemann_limit (Z ω) (B ω) ⟨q, hq⟩ := by
    obtain ⟨E, hEm, hEone, hE⟩ :=
      point_busemann_limit_fixed_slope_provider ι μ W hW hrecall Z hZ B hB q
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure μ.1) := ⟨measure_univ (μ := μ.1)⟩
    have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure μ.1, ω ∈ E :=
      (mem_ae_iff_prob_eq_one hEm).2 hEone
    exact hEae.mono hE
  have hadd := original_noise_busemann_additivity μ.1 W Z B hB
  have hgrowth := busemann_anchored_spatial_growth_provider ι μ W hW hrecall Z hZ B hB
  let good (ω : HermiteSobolev.HDual) :=
    (∀ q : ℚ, ∃ hq : (q : ℝ) ∈ equalSignDomain (B ω),
      is_point_busemann_limit (Z ω) (B ω) ⟨q, hq⟩) ∧
    (∀ (q : ℚ) (r x s y t w : ℝ),
      B ω q .minus ((r, x), (s, y)) + B ω q .minus ((s, y), (t, w)) =
        B ω q .minus ((r, x), (t, w))) ∧
    ∀ (q : ℚ) (t : ℝ), Tendsto (busemannAnchoredSpatialGrowthError (B ω q .minus) q t)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)
  have hgood : ∀ᵐ ω ∂μ.1, good ω := by
    rw [← Measure.ae_completion]
    filter_upwards [ae_all_iff.2 hpoint, hadd, hgrowth] with ω hp ha hg
    exact ⟨hp, fun q => ha q .minus, fun q t => hg t q .minus⟩
  -- Identify the full physical law and read all three properties on the same fiber.
  have hmap : ν.map (fun γ : AppendixCExtension.Gamma => γ.1) =
      μ.1.map ((fun z => GreensCDRP.sheGreen z 1) ∘ Z) :=
    physicalGreen_map_eq_of_extension_marginal M (fun _ _ => rfl) hlaw hW hZ
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  have hsample := ae_exists_green_sample μ.1 ((fun z => GreensCDRP.sheGreen z 1) ∘ Z)
    (measurable_physicalGreen.comp hZ.1) good hgood
  rw [← hmap] at hsample
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hsample] with γ hγ
  obtain ⟨ω, heq, hp, ha, hg⟩ := hγ
  exact ⟨Z ω, B ω, heq, hp, ha, hg⟩

-- A path that visits both sides of a speed value arbitrarily far back hits it on every past tail.
private theorem speed_hits_of_crossing (X : C(ℝ, ℝ)) {a b : EReal} {v : ℝ}
    (hav : a < (v : EReal)) (hvb : (v : EReal) < b)
    (ha : ∃ᶠ r : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0,
      ((X r.1 / r.1 : ℝ) : EReal) < a)
    (hb : ∃ᶠ r : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0,
      b < ((X r.1 / r.1 : ℝ) : EReal)) :
    ∀ R : ℝ, R < 0 → ∃ r ≤ R, X r / r = v := by
  intro R hR
  have he : ∀ᶠ r : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0, r.1 ≤ R :=
    (tendsto_comap : Tendsto Subtype.val (backwardPolymerTimeFilter 0) atBot).eventually
      (eventually_le_atBot R)
  obtain ⟨p, hp, hpR⟩ := (ha.and_eventually he).exists
  obtain ⟨q, hq, hqR⟩ := (hb.and_eventually he).exists
  have hp' := EReal.coe_lt_coe_iff.mp (hp.trans hav)
  have hq' := EReal.coe_lt_coe_iff.mp (hvb.trans hq)
  have hc : ContinuousOn (fun r : ℝ => X r / r) (uIcc p.1 q.1) :=
    X.continuous.continuousOn.div continuousOn_id (fun r hr =>
      (lt_of_le_of_lt (hr.2.trans (max_le hpR hqR)) hR).ne)
  obtain ⟨r, hr, hval⟩ := intermediate_value_uIcc hc
    (show v ∈ uIcc (X p.1 / p.1) (X q.1 / q.1) from
      Icc_subset_uIcc ⟨hp'.le, hq'.le⟩)
  exact ⟨r, hr.2.trans (max_le hpR hqR), hval⟩

-- Along the characteristic hits, the reciprocal martingale has the Busemann point limit.
private theorem exp_busemann_eq_inv_ratio_limit
    {γ : AppendixCExtension.Gamma} {z : GreensCDRP.NormalizedGreenFunction}
    {b : SignedCocycle} (hz : GreensCDRP.sheGreen z 1 = γ.1)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (w y : ℝ), 0 < genericGreen γ r w t y hrt)
    {t : ℝ} (X : BackwardPolymerPath t) (s x y : ℝ)
    (lam : equalSignDomain b) (hpoint : is_point_busemann_limit z b lam)
    (hhit : ∀ R : ℝ, R < 0 → ∃ r ≤ R, genericWholePath t X r / r = -lam.1)
    {L : ℝ} (hm : Tendsto (fun r => genericRatioMartingale γ s x t y r X)
      (genericRatioTimeFilter γ s t y) (𝓝 L)) :
    Real.exp (unsignedBusemann b lam ((s, x), (t, y))) = L⁻¹ := by
  let R (n : ℕ) : ℝ := min (min (min s t) 0 - 1) (-(n : ℝ))
  have hR (n : ℕ) : R n < min (min s t) 0 := lt_of_le_of_lt (min_le_left ..) (by linarith)
  choose r hr hhit' using fun n => hhit (R n) ((hR n).trans_le (min_le_right ..))
  have hrs (n : ℕ) : r n < s :=
    (hr n).trans_lt ((hR n).trans_le ((min_le_left ..).trans (min_le_left ..)))
  have hrt (n : ℕ) : r n < t :=
    (hr n).trans_lt ((hR n).trans_le ((min_le_left ..).trans (min_le_right ..)))
  let ρ (n : ℕ) : GenericRatioTime γ s t y :=
    ⟨r n, hrs n, hrt n, fun h w => hpos _ _ h w y⟩
  have htail : Tendsto r atTop atBot :=
    tendsto_atBot_mono (fun n => (hr n).trans (min_le_right ..))
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hρ : Tendsto ρ atTop (genericRatioTimeFilter γ s t y) :=
    tendsto_comap_iff.mpr htail
  let C := |s| + |x| + |t| + |y| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbox : ((s, x), (t, y)) ∈ ratioEndpointBox C := by
    change |s| ≤ C ∧ |x| ≤ C ∧ |t| ≤ C ∧ |y| ≤ C
    dsimp [C]
    have hs := abs_nonneg s
    have hx := abs_nonneg x
    have ht := abs_nonneg t
    have hy := abs_nonneg y
    exact ⟨by linarith only [hx, ht, hy], by linarith only [hs, ht, hy],
      by linarith only [hs, hx, hy], by linarith only [hs, hx, ht]⟩
  have hrat : Tendsto (fun n => (genericRatioMartingale γ s x t y (ρ n) X)⁻¹) atTop
      (𝓝 (Real.exp (unsignedBusemann b lam ((s, x), (t, y))))) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨R₀, δ, _, hδ, hbound⟩ := hpoint C eps hC heps
    filter_upwards [htail.eventually (eventually_le_atBot R₀)] with n hn
    have hchar : |genericWholePath t X (r n) / r n + lam.1| < δ := by
      rwa [hhit' n, neg_add_cancel, abs_zero]
    obtain ⟨v, ⟨hs, ht, _, hv⟩, hvlim⟩ :=
      hbound (r n) hn (genericWholePath t X (r n)) hchar _ hbox
    have hval : genericWholePath t X (r n) = X ⟨r n, (hrt n).le⟩ := by
      simp only [genericWholePath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        min_eq_left (hrt n).le]
    have heq : (genericRatioMartingale γ s x t y (ρ n) X)⁻¹ = v := by
      rw [hv, hval]
      change (genericGreen γ (r n) _ s x _ / genericGreen γ (r n) _ t y _)⁻¹ = _
      rw [inv_div]
      congr 1
      · exact congrArg (fun g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => g ⟨(r n, X ⟨r n, (hrt n).le⟩, t, y), ht⟩)
          hz.symm
      · exact congrArg (fun g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => g ⟨(r n, X ⟨r n, (hrt n).le⟩, s, x), hs⟩)
          hz.symm
    rwa [Real.dist_eq, heq]
  have hinv := (continuousAt_inv₀ (Real.exp_pos
    (unsignedBusemann b lam ((s, x), (t, y)))).ne').tendsto.comp hrat
  have heq : L = (Real.exp (unsignedBusemann b lam ((s, x), (t, y))))⁻¹ :=
    tendsto_nhds_unique (hm.comp hρ) (by simpa only [Function.comp_def, inv_inv] using hinv)
  rw [heq, inv_inv]

private theorem anchored_busemann_slope (b : ContinuousCocycle) (q t : ℝ)
    (h : Tendsto (busemannAnchoredSpatialGrowthError b q t)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    Tendsto (fun x : ℝ => b ((0, 0), (t, max x 1)) / max x 1) atTop (𝓝 q) := by
  have hpos (x : ℝ) : 0 < max x 1 := zero_lt_one.trans_le (le_max_right ..)
  let u (x : ℝ) : {x : ℝ // x ≠ 0} := ⟨max x 1, (hpos x).ne'⟩
  have hmax : Tendsto (fun x : ℝ => max x 1) atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_left x 1) tendsto_id
  have hu : Tendsto u atTop (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) :=
    tendsto_comap_iff.mpr (by simpa only [Function.comp_def, u, abs_of_pos (hpos _)] using hmax)
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (h.comp hu)
  have herror : Tendsto (fun x : ℝ => |(b ((0, 0), (t, max x 1)) - q * max x 1) /
      max x 1|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, busemannAnchoredSpatialGrowthError, u, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)),
      div_eq_inv_mul, abs_mul, abs_inv] using hreal
  have hdiff := (tendsto_zero_iff_abs_tendsto_zero _).2 herror
  have heq (x : ℝ) : (b ((0, 0), (t, max x 1)) - q * max x 1) / max x 1 + q =
      b ((0, 0), (t, max x 1)) / max x 1 := by
    rw [sub_div, mul_div_cancel_right₀ _ (hpos x).ne', sub_add_cancel]
  simpa only [heq, zero_add] using hdiff.add_const q

-- Equality on the rational comparison roots implies equality of the two anchored slopes.
private theorem eq_slope_of_rat_busemann
    {b₁ b₂ : ContinuousCocycle} {q₁ q₂ t y : ℝ}
    (hRat : ∀ (s x : ℚ), (s : ℝ) < t → b₁ ((s, x), (t, y)) = b₂ ((s, x), (t, y)))
    (hadd₁ : ∀ x : ℝ, b₁ ((0, 0), (t, x)) + b₁ ((t, x), (t, y)) = b₁ ((0, 0), (t, y)))
    (hadd₂ : ∀ x : ℝ, b₂ ((0, 0), (t, x)) + b₂ ((t, x), (t, y)) = b₂ ((0, 0), (t, y)))
    (hg₁ : Tendsto (busemannAnchoredSpatialGrowthError b₁ q₁ t)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (hg₂ : Tendsto (busemannAnchoredSpatialGrowthError b₂ q₂ t)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    q₁ = q₂ := by
  have hclose : t ∈ closure (range ((↑) : ℚ → ℝ) ∩ Iio t) := by
    have hsub : Iio t ⊆ closure (range ((↑) : ℚ → ℝ) ∩ Iio t) := by
      simpa only [inter_comm] using
        Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio : IsOpen (Iio t))
    exact closure_minimal hsub isClosed_closure (by rw [closure_Iio]; exact self_mem_Iic)
  have hsame (x : ℝ) : b₁ ((t, x), (t, y)) = b₂ ((t, x), (t, y)) := by
    have hx (x : ℚ) : b₁ ((t, (x : ℝ)), (t, y)) = b₂ ((t, (x : ℝ)), (t, y)) := by
      have he : EqOn (fun s : ℝ => b₁ ((s, (x : ℝ)), (t, y)))
          (fun s : ℝ => b₂ ((s, (x : ℝ)), (t, y))) (range ((↑) : ℚ → ℝ) ∩ Iio t) := by
        rintro _ ⟨⟨s, rfl⟩, hs⟩
        exact hRat s x hs
      exact he.closure (by fun_prop) (by fun_prop) hclose
    have hc₁ : Continuous (fun x : ℝ => b₁ ((t, x), (t, y))) := by fun_prop
    have hc₂ : Continuous (fun x : ℝ => b₂ ((t, x), (t, y))) := by fun_prop
    exact congrFun (Rat.denseRange_cast.equalizer hc₁ hc₂ (funext hx)) x
  have heq (x : ℝ) : b₁ ((0, 0), (t, x)) - b₂ ((0, 0), (t, x)) =
      b₁ ((0, 0), (t, y)) - b₂ ((0, 0), (t, y)) := by
    linarith only [hadd₁ x, hadd₂ x, hsame x]
  have hd := (anchored_busemann_slope b₁ q₁ t hg₁).sub (anchored_busemann_slope b₂ q₂ t hg₂)
  have hmax : Tendsto (fun x : ℝ => max x 1) atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_left x 1) tendsto_id
  have hc := (tendsto_inv_atTop_zero.comp hmax).const_mul
    (b₁ ((0, 0), (t, y)) - b₂ ((0, 0), (t, y)))
  have hzero : Tendsto (fun x : ℝ => b₁ ((0, 0), (t, max x 1)) / max x 1 -
      b₂ ((0, 0), (t, max x 1)) / max x 1) atTop (𝓝 0) := by
    rw [show (fun x : ℝ => b₁ ((0, 0), (t, max x 1)) / max x 1 -
        b₂ ((0, 0), (t, max x 1)) / max x 1) =
      (fun x : ℝ => (b₁ ((0, 0), (t, y)) - b₂ ((0, 0), (t, y))) / max x 1) by
        funext x
        rw [← sub_div, heq]]
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hc
  exact sub_eq_zero.mp (tendsto_nhds_unique hd hzero)

private theorem realized_speed_of_ratio_limits
    {γ : AppendixCExtension.Gamma} {z : GreensCDRP.NormalizedGreenFunction}
    {b : SignedCocycle} (hz : GreensCDRP.sheGreen z 1 = γ.1)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (w y : ℝ), 0 < genericGreen γ r w t y hrt)
    (hp : ∀ q : ℚ, ∃ hq : (q : ℝ) ∈ equalSignDomain b,
      is_point_busemann_limit z b ⟨q, hq⟩)
    (hadd : ∀ (q : ℚ) (r x s y t w : ℝ),
      b q .minus ((r, x), (s, y)) + b q .minus ((s, y), (t, w)) = b q .minus ((r, x), (t, w)))
    (hg : ∀ (q : ℚ) (t : ℝ), Tendsto (busemannAnchoredSpatialGrowthError (b q .minus) q t)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    {t : ℝ} (y : ℝ) (X : BackwardPolymerPath t)
    (hm : ∀ s x : ℚ, ∃ L : ℝ, Tendsto (fun r => genericRatioMartingale γ s x t y r X)
      (genericRatioTimeFilter γ s t y) (𝓝 L)) :
    ∃ v : EReal, is_realized_generic_speed (genericWholePath t X) v := by
  -- A strict gap between possible speeds yields two rational characteristic directions.
  apply tendsto_of_no_upcrossings EReal.denseRange_ratCast
  intro a _ c _ hac ⟨ha, hc⟩
  obtain ⟨p, hap, hpc⟩ := EReal.exists_rat_btwn_of_lt hac
  obtain ⟨q, hpq, hqc⟩ := EReal.exists_rat_btwn_of_lt hpc
  have hhit₁ := speed_hits_of_crossing (genericWholePath t X) hap hpc ha hc
  have hhit₂ := speed_hits_of_crossing (genericWholePath t X) (hap.trans hpq) hqc ha hc
  obtain ⟨h₁, hp₁⟩ := hp (-p)
  obtain ⟨h₂, hp₂⟩ := hp (-q)
  have he₁ : ∀ R : ℝ, R < 0 → ∃ r ≤ R, genericWholePath t X r / r = -((-p : ℚ) : ℝ) := by
    simpa only [Rat.cast_neg, neg_neg] using hhit₁
  have he₂ : ∀ R : ℝ, R < 0 → ∃ r ≤ R, genericWholePath t X r / r = -((-q : ℚ) : ℝ) := by
    simpa only [Rat.cast_neg, neg_neg] using hhit₂
  -- Both point ratios identify the same martingale limit on the rational roots.
  have hrat (s x : ℚ) (_ : (s : ℝ) < t) :
      b (-p : ℚ) .minus ((s, x), (t, y)) = b (-q : ℚ) .minus ((s, x), (t, y)) := by
    obtain ⟨L, hL⟩ := hm s x
    have hleft := exp_busemann_eq_inv_ratio_limit hz hpos X s x y ⟨(-p : ℚ), h₁⟩ hp₁ he₁ hL
    have hright := exp_busemann_eq_inv_ratio_limit hz hpos X s x y ⟨(-q : ℚ), h₂⟩ hp₂ he₂ hL
    exact Real.exp_injective (hleft.trans hright.symm)
  -- Close the rational roots by continuity and compare their distinct spatial growth rates.
  have hsame := eq_slope_of_rat_busemann hrat
    (fun x => hadd (-p) 0 0 t x t y) (fun x => hadd (-q) 0 0 t x t y)
    (hg (-p) t) (hg (-q) t)
  have hlt : (p : ℝ) < (q : ℝ) := EReal.coe_lt_coe_iff.mp hpq
  exact (ne_of_lt (neg_lt_neg hlt)) (by simpa only [Rat.cast_neg] using hsame.symm)

set_option linter.unusedVariables false in
/-- The rational-direction argument fills the existence assertion in `chi6`.
It assumes pathwise martingale convergence from `generic_ratio_martingale_convergence_provider`
(KM-PROVE-MAIN-GENERIC-RATIO, `eq:polyMG`) and the Green marginal from
`stationary_extension_green_marginal` (KM-PROVE-MAIN-GREEN-MARGINAL, `UUdef`, `b379`).
It also uses characteristic point-ratio limits (`cor:Busp2p`) and anchored spatial growth
(`bus:exp'`); finiteness is deferred to `lm:lim<infty`. -/
theorem generic_polymer_extended_speed_exists_provider_of_deps.{u}
    (h_generic_ratio_martingale_convergence_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ s x t y : ℝ,
            (∀ r : GenericRatioTime γ s t y,
              Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) ∧
            (∀ q r : GenericRatioTime γ s t y, q.1 ≤ r.1 →
              (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
                genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
                  genericRatioMartingale γ s x t y q) ∧
            ∃ L : BackwardPolymerPath t → ℝ,
              Integrable L (Q t y).toMeasure ∧
              (∀ᵐ X ∂(Q t y).toMeasure,
                Tendsto (fun r => genericRatioMartingale γ s x t y r X)
                  (genericRatioTimeFilter γ s t y) (𝓝 (L X))) ∧
              (∀ r : GenericRatioTime γ s t y,
                Integrable (fun X => |genericRatioMartingale γ s x t y r X - L X|)
                  (Q t y).toMeasure) ∧
              Tendsto (fun r => ∫ X, |genericRatioMartingale γ s x t y r X - L X|
                ∂(Q t y).toMeasure) (genericRatioTimeFilter γ s t y) (𝓝 0))
    (h_stationary_extension_green_marginal :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
        Measurable G ∧
        (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
          G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
        Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
          Measure.map G M.probability)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
          {X | ∃ v : EReal, is_realized_generic_speed X v} = 1 := by
  classical
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨E, hEm, hEone, hE⟩ := h_generic_ratio_martingale_convergence_provider M P hP ν hν
  obtain ⟨G, _, hGeq, hlaw⟩ := h_stationary_extension_green_marginal M P ν hν
  have heq : G = (fun z => GreensCDRP.sheGreen z 1) ∘ M.green := by
    funext ω
    ext q
    exact hGeq ω q
  rw [heq] at hlaw
  -- Take one measurable full environment event for the Green and martingale properties.
  have hdir := ae_green_rational_directions M ν hlaw
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hdir)
  have hEae : ∀ᵐ γ ∂ν, γ ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hNae : ∀ᵐ γ ∂ν, γ ∈ Nᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hN
  have hgood : ∀ᵐ γ ∂ν, γ ∈ E ∩ Nᶜ := hEae.and hNae
  refine ⟨E ∩ Nᶜ, hEm.inter hNm.compl,
    (mem_ae_iff_prob_eq_one (hEm.inter hNm.compl)).1 hgood, ?_⟩
  intro γ hγ Q hQ t y
  obtain ⟨z, b, hz, hp, hadd, hg⟩ := Classical.byContradiction (fun hn => hγ.2 (hNsub hn))
  obtain ⟨hpos, hrat⟩ := hE γ hγ.1
  -- Intersect the path events for the rational comparison roots under this one law.
  have hm (s x : ℚ) : ∀ᵐ X ∂(Q t y).toMeasure, ∃ L : ℝ,
      Tendsto (fun r => genericRatioMartingale γ s x t y r X) (genericRatioTimeFilter γ s t y)
        (𝓝 L) := by
    obtain ⟨L, _, hL, _⟩ := (hrat Q hQ s x t y).2.2
    exact hL.mono fun X hX => ⟨L X, hX⟩
  have hpath : ∀ᵐ X ∂(Q t y).toMeasure,
      ∃ v : EReal, is_realized_generic_speed (genericWholePath t X) v := by
    filter_upwards [ae_all_iff.2 (fun s => ae_all_iff.2 (hm s))] with X hX
    exact realized_speed_of_ratio_limits hz hpos hp hadd hg y X hX
  -- Push the full path event along the extension that is constant after the terminal time.
  have hmeas : Measurable (genericWholePath t) := by
    let f : C(ℝ, Iic t) :=
      ⟨fun r => ⟨min r t, min_le_right r t⟩, (continuous_id.min continuous_const).subtype_mk _⟩
    exact (ContinuousMap.continuous_precomp f).measurable
  apply le_antisymm (prob_le_one (μ := (genericWholeLaw t (Q t y)).toMeasure))
  have hone : (Q t y).toMeasure
      ((genericWholePath t) ⁻¹' {X | ∃ v : EReal, is_realized_generic_speed X v}) = 1 :=
    (measure_congr (eventuallyEqSet_univ.mpr hpath)).trans measure_univ
  rw [genericWholeLaw, ProbabilityMeasure.toMeasure_map]
  exact hone.ge.trans (Measure.le_map_apply hmeas.aemeasurable _)

/-- On one full-measure event of extended environments, under every endpoint law of every
generic polymer family, the speed converges in the extended reals for almost every path,
as in `chi6` of KM-PROVE-MAIN-EXTENDED-SPEED-2. -/
theorem generic_polymer_extended_speed_exists_provider.{u}
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
          {X | ∃ v : EReal, is_realized_generic_speed X v} = 1 := by
  exact generic_polymer_extended_speed_exists_provider_of_deps
    generic_ratio_martingale_convergence_provider
    stationary_extension_green_marginal M P hP ν hν

end KPZErgodicity

end
