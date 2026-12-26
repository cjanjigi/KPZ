module

public import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
public import KPZErgodicity.Main.Provider.GenericSpeed.DeterministicExtendedSlopesAux
public import KPZErgodicity.AppendixC.Provider.Extension.ExtensionErgodic
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedEventsTailMeasurable
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUnique
public import KPZErgodicity.Main.GenericPolymer.MeasurableFamily
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericPolymerExtendedSpeedExists
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerTailNullIff
public import KPZErgodicity.Main.GenericSpeed.TailBusemannThresholdsWired
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import HermiteSobolev.Gaussian.CanonicalLaw
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import GreensCDRP.Topology.CICM.Coordinates

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology NNReal
/-- For the slope limits in `la-pm`, continuity extends rational convergence to the full positive tail. -/
private theorem tendsto_rat_atTop_iff {f : ℝ → EReal} {a : EReal}
    (hf : ∀ x > 0, ContinuousAt f x) :
    Tendsto (fun q : ℚ => f q) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) := by
  refine ⟨fun h => tendsto_order.mpr ⟨?_, ?_⟩, fun h => h.comp ?_⟩
  · intro b hb
    obtain ⟨c, hbc, hca⟩ := EReal.exists_rat_btwn_of_lt hb
    obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 _ hca)
    refine eventually_atTop.mpr ⟨max (q₀ : ℝ) 0 + 1, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith [le_max_right (q₀ : ℝ) 0]
    have hxq : (q₀ : ℝ) < x := by linarith [le_max_left (q₀ : ℝ) 0]
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
    have hnear := (tendsto_order.mp hu).1 _ hxq
    have hc : ((c : ℝ) : EReal) ≤ f x := ge_of_tendsto ((hf x hx0).tendsto.comp hu)
      (hnear.mono fun n hn => (hq₀ (u n) (Rat.cast_le.mp hn.le)).le)
    exact hbc.trans_le hc
  · intro b hb
    obtain ⟨c, hac, hcb⟩ := EReal.exists_rat_btwn_of_lt hb
    obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 _ hac)
    refine eventually_atTop.mpr ⟨max (q₀ : ℝ) 0 + 1, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith [le_max_right (q₀ : ℝ) 0]
    have hxq : (q₀ : ℝ) < x := by linarith [le_max_left (q₀ : ℝ) 0]
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
    have hnear := (tendsto_order.mp hu).1 _ hxq
    have hc : f x ≤ ((c : ℝ) : EReal) := le_of_tendsto ((hf x hx0).tendsto.comp hu)
      (hnear.mono fun n hn => (hq₀ (u n) (Rat.cast_le.mp hn.le)).le)
    exact hc.trans_lt hcb
  · exact tendsto_ratCast_atTop_iff.mpr tendsto_id
/-- Reflection converts the left-tail limit in `la-pm` to a right-tail limit. -/
private theorem tendsto_negative_atTop_iff {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {a : α} :
    Tendsto (fun x => f (-x)) atTop (𝓝 a) ↔ Tendsto f atBot (𝓝 a) := by
  refine ⟨fun h => ?_, fun h => h.comp tendsto_neg_atTop_atBot⟩
  simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atBot_atTop
/-- The right-tail limit event in `la-pm` is measurable by rational coordinate tests. -/
private theorem measurableSet_limit_atTop {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → EReal} (hm : ∀ x > 0, Measurable (fun a => f a x))
    (hf : ∀ a x, 0 < x → ContinuousAt (f a) x) (l : EReal) :
    MeasurableSet {a | Tendsto (f a) atTop (𝓝 l)} := by
  have htest :
      {a | Tendsto (f a) atTop (𝓝 l)} =
        {a | Tendsto (fun q : ℚ => if 0 < q then f a q else 0) atTop (𝓝 l)} := by
    ext a
    have he : (fun q : ℚ => f a q) =ᶠ[atTop] (fun q : ℚ => if 0 < q then f a q else 0) :=
      (eventually_gt_atTop 0).mono fun q hq => (ite_eq_left hq).symm
    exact (tendsto_rat_atTop_iff (hf a)).symm.trans (tendsto_congr' he)
  rw [htest]
  exact measurableSet_tendsto _ fun q => by
    by_cases hq : 0 < q
    · simpa only [ite_eq_left hq] using hm q (Rat.cast_pos.mpr hq)
    · simp only [ite_eq_right hq]
      exact measurable_const
/-- The left-tail limit event in `la-pm` is measurable by reflection. -/
private theorem measurableSet_limit_atBot {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → EReal} (hm : ∀ x < 0, Measurable (fun a => f a x))
    (hf : ∀ a x, x < 0 → ContinuousAt (f a) x) (l : EReal) :
    MeasurableSet {a | Tendsto (f a) atBot (𝓝 l)} := by
  have he : {a | Tendsto (f a) atBot (𝓝 l)} =
      {a | Tendsto (fun x => f a (-x)) atTop (𝓝 l)} :=
    Set.ext fun _ => tendsto_negative_atTop_iff.symm
  rw [he]
  exact measurableSet_limit_atTop (fun x hx => hm (-x) (neg_neg_of_pos hx))
    (fun a x hx => (hf a (-x) (neg_neg_of_pos hx)).comp continuous_neg.continuousAt) l
private theorem spatial_slope_tendsto (f : State) (L : Filter ℝ)
    (hL : ∀ᶠ x in L, x ≠ 0) (l : EReal) :
    Tendsto (fun x : SpatialSlopePoint => (stationaryLogSlope f x : EReal))
      (Filter.comap Subtype.val L) (𝓝 l) ↔
    Tendsto (fun x : ℝ => ((Real.log (f.1.1 x) / x : ℝ) : EReal)) L (𝓝 l) := by
  change Tendsto ((fun x : ℝ => ((Real.log (f.1.1 x) / x : ℝ) : EReal)) ∘ Subtype.val)
    (Filter.comap Subtype.val L) (𝓝 l) ↔ _
  exact tendsto_comap'_iff (by rw [Subtype.range_coe_subtype]; exact hL)
private theorem profile_log_slope_continuous {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (hpos : 0 < f x)
    (hx : x ≠ 0) : ContinuousAt (fun y => ((Real.log (f y) / y : ℝ) : EReal)) x :=
  continuous_coe_real_ereal.continuousAt.comp
    ((hf.continuousAt.log hpos.ne').div continuousAt_id hx)
private theorem measurable_state_profile : Measurable (fun f : State => f.1.1) := by
  have hm : Measurable (fun f : Profile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable
  have hsub : Measurable (Subtype.val : State → Profile) := continuous_subtype_val.measurable
  exact measurable_pi_iff.mpr fun x =>
    ((continuous_eval_const x).measurable.comp hm).comp hsub
private theorem stationary_slope_measurable (l : EReal) :
    MeasurableSet {f : State | has_stationary_left_slope f l} ∧
    MeasurableSet {f : State | has_stationary_right_slope f l} := by
  have hm (x : ℝ) : Measurable (fun f : State => ((Real.log (f.1.1 x) / x : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp (((measurable_pi_apply x).comp
      measurable_state_profile).log.div_const x)
  have hc (f : State) (x : ℝ) (hx : x ≠ 0) :
      ContinuousAt (fun y => ((Real.log (f.1.1 y) / y : ℝ) : EReal)) x :=
    profile_log_slope_continuous f.1.2.1 x (f.1.2.2.1 x) hx
  constructor
  · convert measurableSet_limit_atBot (fun x _ => hm x) (fun f x hx => hc f x hx.ne) l using 1
    exact Set.ext fun f => spatial_slope_tendsto f _ ((eventually_lt_atBot 0).mono fun _ h => h.ne) l
  · convert measurableSet_limit_atTop (fun x _ => hm x) (fun f x hx => hc f x hx.ne') l using 1
    exact Set.ext fun f => spatial_slope_tendsto f _ ((eventually_gt_atTop 0).mono fun _ h => h.ne') l
/-- The anchored spatial growth error in `bus:exp'` yields a slope limit on either tail. -/
private theorem shape_to_slope (b : ContinuousCocycle) (lam : ℝ)
    (h : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (Filter.comap (fun x : SpatialSlopePoint => |x.1|) atTop) (𝓝 0))
    (L : Filter ℝ) (hL : ∀ᶠ x in L, x ≠ 0) (habs : Tendsto (fun x : ℝ => |x|) L atTop) :
    Tendsto (fun x : ℝ => b ((0,0),(0,x)) / x) L (𝓝 lam) := by
  let L' : Filter SpatialSlopePoint := Filter.comap Subtype.val L
  have hval : Tendsto (fun x : SpatialSlopePoint => x.1) L' L := tendsto_comap
  have he := h.mono_left (tendsto_comap_iff.mpr (habs.comp hval))
  have he' : Tendsto (fun x : SpatialSlopePoint => |b ((0,0),(0,x.1)) / x.1 - lam|)
      L' (𝓝 0) := by
    have ht := ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤) |>.tendsto.comp he
    rw [ENNReal.toReal_zero] at ht
    refine ht.congr fun x => ?_
    dsimp [busemannAnchoredSpatialGrowthError]
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc
      _ = |(b ((0,0),(0,x.1)) - lam * x.1) / x.1| := by rw [abs_div, div_eq_inv_mul]
      _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ x.2]
  apply (tendsto_comap'_iff (i := (Subtype.val : SpatialSlopePoint → ℝ))
    (by rw [Subtype.range_coe_subtype]; exact hL)).mp
  exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa only [Real.dist_eq, Function.comp_def] using he')
/-- The countable Green readout in `UUdef` gives a measurable Busemann coordinate. -/
private theorem measurable_generic_busemann_coordinate
    {F : CountableGreenReadout → SignedCocycle}
    (hF : @Measurable _ _ inferInstance signedCocycleSigma F) (lam : ℝ) :
    Measurable (fun γ : Gamma => genericBusemannReadout F γ lam .minus) := by
  have hm : Measurable (fun γ : Gamma => genericCountableGreenReadout γ) :=
    measurable_pi_iff.mpr fun q => (continuous_eval_const
      (⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
        (show (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) from Rat.cast_lt.mpr q.2)⟩ :
          GreensCDRP.strictTimeOrderedQuadruples)).measurable.comp
        measurable_fst
  have he : @Measurable _ _ signedCocycleSigma _ (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (by
      unfold signedCocycleSigma
      exact le_iSup_of_le lam (le_iSup_of_le BusemannSign.minus le_rfl))
  exact he.comp (hF.comp hm)

/-- The Green marginal in `UUdef` transfers the anchored Busemann slopes of `bus:exp'` through the same readout. -/
theorem generic_busemann_slope_transfer
    {ν : Measure Gamma} {μ : Measure HermiteSobolev.HDual}
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    {F : CountableGreenReadout → SignedCocycle}
    (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
    (hlaw : Measure.map Prod.fst ν =
      Measure.map (fun ω => GreensCDRP.sheGreen (Z ω) 1) μ)
    (hZ : AEMeasurable Z μ) (lam : ℝ)
    (hg : ∀ᵐ ω ∂HermiteSobolev.completedMeasure μ,
      Tendsto (busemannAnchoredSpatialGrowthError (F (countableGreenReadout (Z ω)) lam .minus) lam 0)
        (Filter.comap (fun x : SpatialSlopePoint => |x.1|) atTop) (𝓝 0)) :
    ∀ᵐ γ ∂ν, (Tendsto (fun x : ℝ => genericBusemannReadout F γ lam .minus ((0,0),(0,x)) / x)
      atBot (𝓝 lam)) ∧
      (Tendsto (fun x : ℝ => genericBusemannReadout F γ lam .minus ((0,0),(0,x)) / x)
        atTop (𝓝 lam)) := by
  let H : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → ContinuousCocycle :=
    fun z => genericBusemannReadout F (z, 0) lam .minus
  have hH : Measurable H := (measurable_generic_busemann_coordinate hF lam).comp
    (measurable_id.prodMk measurable_const)
  let A (L : Filter ℝ) : Set ContinuousCocycle :=
    {b | Tendsto (fun x : ℝ => ((b ((0,0),(0,x)) / x : ℝ) : EReal)) L (𝓝 (lam : EReal))}
  have hm (x : ℝ) : Measurable (fun b : ContinuousCocycle =>
      ((b ((0,0),(0,x)) / x : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp ((continuous_eval_const ((0,0),(0,x))).measurable.div_const x)
  have hc (b : ContinuousCocycle) (x : ℝ) (hx : x ≠ 0) :
      ContinuousAt (fun y => ((b ((0,0),(0,y)) / y : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp
      ((b.continuous.comp (by fun_prop)).continuousAt.div continuousAt_id hx)
  have hA : MeasurableSet (A atBot ∩ A atTop) :=
    (measurableSet_limit_atBot (fun x _ => hm x) (fun b x hx => hc b x hx.ne) _).inter
      (measurableSet_limit_atTop (fun x _ => hm x) (fun b x hx => hc b x hx.ne') _)
  -- Universal Green law transfers the same countable Busemann readout.
  have hpush : Measure.map (H ∘ Prod.fst) ν =
      Measure.map (H ∘ fun ω => GreensCDRP.sheGreen (Z ω) 1) μ := by
    rw [← AEMeasurable.map_map_of_aemeasurable hH.aemeasurable measurable_fst.aemeasurable, hlaw,
      AEMeasurable.map_map_of_aemeasurable hH.aemeasurable
        (show AEMeasurable (fun ω => GreensCDRP.sheGreen (Z ω) 1) μ from
          measurable_physicalGreen.comp_aemeasurable hZ)]
  -- The anchored growth error yields both canonical slope limits.
  have ha : ∀ᵐ ω ∂μ, (H ∘ fun ω => GreensCDRP.sheGreen (Z ω) 1) ω ∈ A atBot ∩ A atTop := by
    change ∀ᵐ ω ∂HermiteSobolev.completedMeasure μ, _
    filter_upwards [hg] with ω h
    have hbot := shape_to_slope _ lam h atBot
      ((eventually_lt_atBot 0).mono fun _ hr => hr.ne) tendsto_abs_atBot_atTop
    have htop := shape_to_slope _ lam h atTop
      ((eventually_gt_atTop 0).mono fun _ hr => hr.ne') tendsto_abs_atTop_atTop
    exact ⟨EReal.tendsto_coe.mpr hbot, EReal.tendsto_coe.mpr htop⟩
  -- Transfer the measurable pair of limits along the common Green law.
  have hb : ∀ᵐ b ∂Measure.map (H ∘ fun ω => GreensCDRP.sheGreen (Z ω) 1) μ,
      b ∈ A atBot ∩ A atTop :=
    (ae_map_iff (hH.comp_aemeasurable (measurable_physicalGreen.comp_aemeasurable hZ)) hA).mpr ha
  rw [← hpush] at hb
  filter_upwards [ae_of_ae_map (hH.comp measurable_fst).aemeasurable hb] with γ hγ
  exact ⟨EReal.tendsto_coe.mp hγ.1, EReal.tendsto_coe.mp hγ.2⟩

/-- The slope comparisons in `conf1` and `conf4` absorb a constant logarithmic term. -/
theorem slope_comparison {L : Filter ℝ} [NeBot L] {a b : ℝ → ℝ} {lam k : ℝ}
    (ha : Tendsto (fun x => (a x / x)) L (𝓝 lam))
    (hi : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0)) :
    ((∀ᶠ x in L, (a x + k) / x ≤ b x / x) → (lam : EReal) ≤
      liminf (fun x => ((b x / x : ℝ) : EReal)) L) ∧
    ((∀ᶠ x in L, b x / x ≤ (a x + k) / x) →
      limsup (fun x => ((b x / x : ℝ) : EReal)) L ≤ (lam : EReal)) := by
  have hlim : Tendsto (fun x => (a x + k) / x) L (𝓝 lam) := by
    simpa only [add_mul, div_eq_mul_inv, mul_zero, add_zero] using ha.add (hi.const_mul k)
  have hcoe := EReal.tendsto_coe.mpr hlim
  exact ⟨fun h => hcoe.liminf_eq ▸ liminf_le_liminf (h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx),
    fun h => hcoe.limsup_eq ▸ limsup_le_limsup (h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx)⟩
/-- The positive-mass exponential comparison in `conf1` and `conf4` in logarithmic form. -/
theorem exp_mul_le_exp_iff {a b p : ℝ} (hp : 0 < p) :
    Real.exp a * p ≤ Real.exp b ↔ a + Real.log p ≤ b := by
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
private theorem measureReal_eq_one_of_union {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {A B : Set α}
    (hAB : μ (A ∪ B) = 1) (hA : μ A = 0) : μ.real B = 1 := by
  have h := measure_union_le (μ := μ) A B
  rw [hAB, hA, zero_add] at h
  rw [measureReal_def, le_antisymm prob_le_one h, ENNReal.toReal_one]
private theorem transfer_profile_bounds {ν : Measure Gamma} (P : Measure State)
    {L : Filter ℝ} (d : ℝ) (hd : Tendsto (fun x : ℚ => d * (x : ℝ)) atTop L)
    (hmap : Measure.map (fun γ => genericProfile γ 0) ν = Measure.map (fun f : State => f.1.1) P)
    (q : ℚ)
    (h :
      (∀ᵐ γ ∂ν, ((q : ℝ) : EReal) ≤ liminf
        (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) L) ∨
      (∀ᵐ γ ∂ν, limsup
        (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) L ≤ ((q : ℝ) : EReal))) :
    (∀ᵐ f ∂P, ((q : ℝ) : EReal) ≤ liminf
      (fun x : ℚ => ((Real.log (f.1.1 (d * x)) / (d * x) : ℝ) : EReal)) atTop) ∨
    (∀ᵐ f ∂P, limsup
      (fun x : ℚ => ((Real.log (f.1.1 (d * x)) / (d * x) : ℝ) : EReal)) atTop ≤ ((q : ℝ) : EReal)) := by
  -- Use rational spatial tests to transport each bound via the profile marginal.
  have hm (x : ℚ) : Measurable (fun f : ℝ → ℝ =>
      ((Real.log (f (d * x)) / (d * x) : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp ((measurable_pi_apply (d * x)).log.div_const _)
  have hg : Measurable (fun γ : Gamma => genericProfile γ 0) :=
    measurable_pi_iff.mpr fun x =>
      ((continuous_eval_const (0, 0, 0, x)).measurable.comp measurable_snd).exp
  have hp {A : Set (ℝ → ℝ)} (hA : MeasurableSet A) (he : ∀ᵐ γ ∂ν, genericProfile γ 0 ∈ A) :
      ∀ᵐ f ∂P, f.1.1 ∈ A := by
    have ha := (ae_map_iff hg.aemeasurable hA).mpr he
    rw [hmap] at ha
    exact ae_of_ae_map measurable_state_profile.aemeasurable ha
  rcases h with hl | hu
  · left
    apply hp (measurableSet_le measurable_const
      (Measurable.liminf' hm atTop_hasCountableBasis_of_archimedean fun _ => Set.to_countable _))
    filter_upwards [hl] with γ hγ
    have hh := hγ.trans (hd.liminf_le_liminf_comp
      (u := fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)))
    simpa only [Set.mem_ofPred_eq, genericProfile, Real.log_exp, Function.comp_def] using hh
  · right
    apply hp (measurableSet_le
      (Measurable.limsup' hm atTop_hasCountableBasis_of_archimedean fun _ => Set.to_countable _)
      measurable_const)
    filter_upwards [hu] with γ hγ
    have hh := (hd.limsup_comp_le_limsup
      (u := fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal))).trans hγ
    simpa only [Set.mem_ofPred_eq, genericProfile, Real.log_exp, Function.comp_def] using hh

universe u
set_option linter.unusedVariables false in
/-- The unique pair of extended stationary slopes in la-pm. Uses
generic_polymer_exists_unique_provider (KM-PROVE-MAIN-GENERIC-EXISTS),
exists_measurable_generic_polymer_family (KM-PROVE-MAIN-GENERIC-MEAS),
generic_polymer_extended_speed_exists_provider (KM-PROVE-MAIN-GENERIC-EXTENDED-SPEED),
generic_polymer_tail_null_iff_provider (KM-PROVE-MAIN-GENERIC-TAIL-NULL),
generic_speed_tail_busemann_bounds (KM-PROVE-MAIN-SPEED-THRESHOLDS),
busemann_anchored_spatial_growth_provider (KM-PROVE-MAIN-SPATIAL-GROWTH, imported directly),
stationary_extension_green_marginal (KM-PROVE-MAIN-GREEN-MARGINAL),
stationary_extension_properties_provider (KM-PROVE-MAIN-EXTENSION), and
generic_speed_events_tail_measurable_provider (KM-PROVE-MAIN-SPEED-TAIL-MEAS, imported directly). -/
theorem deterministic_extended_slopes_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (h_generic_exists : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
        (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
          Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
          (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X)
    (h_generic_meas : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ (E : Set AppendixCExtension.Gamma), MeasurableSet E ∧ ν E = 1 ∧
        ∃ Q : E → GenericPolymerFamily,
          (∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) ∧
          ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)))
    (h_generic_extended_speed : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
            {X | ∃ v : EReal, is_realized_generic_speed X v} = 1)
    (h_generic_tail_null : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
            ∀ s x t y : ℝ,
              ((genericWholeLaw s (Q s x)).toMeasure G = 0 ↔
                (genericWholeLaw t (Q t y)).toMeasure G = 0))
    (h_speed_thresholds : ∀ (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann Pnoise.1 W Z B)
      (F : CountableGreenReadout → SignedCocycle)
      (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
      (hread : ∀ ω, B ω = F (countableGreenReadout (Z ω)))
      {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
      (lam : ℝ),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
        ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ t x : ℝ,
            let a := Real.exp (genericBusemannReadout F γ lam .minus ((t,0),(t,x)))
            let b := Real.exp (genericCocycle γ t 0 t x)
            let lower := fun y : ℝ =>
              (genericWholeLaw t (Q t y)).toMeasure.real (genericLowerSpeedEvent lam)
            let upper := fun y : ℝ =>
              (genericWholeLaw t (Q t y)).toMeasure.real (genericUpperSpeedEvent lam)
            (x < 0 → a * lower 0 ≤ b ∧ b * upper x ≤ a * upper 0) ∧
            (0 < x → a * upper 0 ≤ b ∧ b * lower x ≤ a * lower 0))
    (h_green_marginal : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
        Measurable G ∧
        (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
          G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
        Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
          Measure.map G M.probability)
    (h_extension : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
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
        Measure.map (fun f : AppendixCExtension.State => f.1.1) P) :
    ∃! slopes : EReal × EReal,
      is_deterministic_extended_slopes P slopes.1 slopes.2 := by
  -- Choose the common ergodic extension and the measurable polymer family.
  obtain ⟨_, ⟨ν, hν, _⟩, hinv⟩ := exists_unique_extension_provider M P hP.1
  let : IsProbabilityMeasure ν := hν.1
  have herg := extension_ergodic_provider M P hP ν hν
  obtain ⟨E, hE, hEone, Q, hQ, hQm⟩ := h_generic_meas M P hP ν hν
  have hEae := (mem_ae_iff_prob_eq_one hE).mpr hEone
  obtain ⟨U, hU, hUone, huniq⟩ := h_generic_exists M P hP ν hν
  have hUae : ∀ᵐ γ ∂ν, γ ∈ U := (mem_ae_iff_prob_eq_one hU).mpr hUone
  have huniqAE := hUae.mono fun γ hγ => (huniq γ hγ).1
  obtain ⟨V, hV, hVone, hspeed⟩ := h_generic_extended_speed M P hP ν hν
  have hVae : ∀ᵐ γ ∂ν, γ ∈ V := (mem_ae_iff_prob_eq_one hV).mpr hVone
  have hspeedAE := hVae.mono hspeed
  obtain ⟨N, hN, hNone, hnull⟩ := h_generic_tail_null M P hP ν hν
  have hNae : ∀ᵐ γ ∂ν, γ ∈ N := (mem_ae_iff_prob_eq_one hN).mpr hNone
  have hnullAE := hNae.mono hnull
  have hroot : Measurable (fun γ : E => genericWholeLaw 0 (Q γ 0 0)) :=
    (hQm 0).comp (measurable_id.prodMk measurable_const)
  -- Construct the original-noise Busemann field on one canonical realization.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let Pnoise : HermiteSobolev.CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure Pnoise.1 := hμ.1
  obtain ⟨W, hW, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι Pnoise
  have hw := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider Pnoise.1 W).mp hW
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ Pnoise.1 W hw
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Pnoise W hw hrecall Z hZ
  obtain ⟨F, hF, hread⟩ := hB.2.2.1
  have hgrowth := busemann_anchored_spatial_growth_provider ι Pnoise W hw hrecall Z hZ B hB
  obtain ⟨_, _, hG, hgreen⟩ := h_green_marginal M P ν hν
  have hGreenLaw := physicalGreen_map_eq_of_extension_marginal M hG hgreen hw hZ
  -- Tail ergodicity and the four comparisons give each rational alternative.
  have hcuts (q : ℚ) :
      ((∀ᵐ γ ∂ν, ((q : ℝ) : EReal) ≤ liminf
          (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atBot) ∨
        (∀ᵐ γ ∂ν, limsup
          (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atBot ≤ ((q : ℝ) : EReal))) ∧
      ((∀ᵐ γ ∂ν, ((q : ℝ) : EReal) ≤ liminf
          (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atTop) ∨
        (∀ᵐ γ ∂ν, limsup
          (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atTop ≤ ((q : ℝ) : EReal))) := by
    let lam : ℝ := q
    have hg := generic_busemann_slope_transfer Z hF hGreenLaw hZ.1.aemeasurable lam
      (hgrowth.mono fun ω hω => by rw [← hread ω]; exact hω 0 lam .minus)
    obtain ⟨T, hT, hTone, hb⟩ :=
      h_speed_thresholds ι Pnoise W hw hrecall Z hZ B hB F hF hread M P hP ν hν lam
    have hTae : ∀ᵐ γ ∂ν, γ ∈ T := (mem_ae_iff_prob_eq_one hT).mpr hTone
    have hbAE := hTae.mono hb
    have hzeroone := generic_speed_threshold_zero_one (hinv ν hν) herg
      hE hEae Q hQ hroot huniqAE hspeedAE hnullAE lam
    have htail := generic_speed_events_tail_measurable_provider lam
    constructor
    · rcases hzeroone (genericLowerSpeedEvent lam) (Or.inl rfl) htail.1 with hz | hpos
      · left
        filter_upwards [hEae, hz, hnullAE, hspeedAE, hg, hbAE] with γ hγ h0 hn hs hshape hbound
        let R := Q ⟨γ, hγ⟩
        have hR : is_generic_polymer_family γ R := hQ ⟨γ, hγ⟩
        have hfull (y : ℝ) : (genericWholeLaw 0 (R 0 y)).toMeasure.real
            (genericUpperSpeedEvent lam) = 1 := by
          have hzero := (hn R hR _ htail.1 0 0 0 y).mp (h0 R hR)
          exact measureReal_eq_one_of_union (generic_speed_threshold_cover _ lam (hs R hR 0 y)) hzero
        -- The upper speed event has full mass at every root in the left-side inequality.
        apply (slope_comparison (k := 0) hshape.1 tendsto_inv_atBot_zero).1
        filter_upwards [eventually_lt_atBot 0] with x hx
        have hle := ((hbound R hR 0 x).1 hx).2
        dsimp only at hle
        rw [hfull x, hfull 0, mul_one, mul_one] at hle
        rw [add_zero]
        exact div_le_div_of_nonpos_of_le hx.le (Real.exp_le_exp.mp hle)
      · right
        filter_upwards [hEae, hpos, hg, hbAE] with γ hγ hp hshape hbound
        let R := Q ⟨γ, hγ⟩
        have hR : is_generic_polymer_family γ R := hQ ⟨γ, hγ⟩
        have hp' : 0 < (genericWholeLaw 0 (R 0 0)).toMeasure.real (genericLowerSpeedEvent lam) :=
          ENNReal.toReal_pos (hp R hR) (measure_ne_top _ _)
        -- The positive lower-tail probability contributes a constant logarithm.
        apply (slope_comparison (k := Real.log ((genericWholeLaw 0 (R 0 0)).toMeasure.real
          (genericLowerSpeedEvent lam))) hshape.1 tendsto_inv_atBot_zero).2
        filter_upwards [eventually_lt_atBot 0] with x hx
        exact div_le_div_of_nonpos_of_le hx.le (exp_mul_le_exp_iff hp' |>.mp
          (((hbound R hR 0 x).1 hx).1))
    · rcases hzeroone (genericUpperSpeedEvent lam) (Or.inr rfl) htail.2 with hz | hpos
      · right
        filter_upwards [hEae, hz, hnullAE, hspeedAE, hg, hbAE] with γ hγ h0 hn hs hshape hbound
        let R := Q ⟨γ, hγ⟩
        have hR : is_generic_polymer_family γ R := hQ ⟨γ, hγ⟩
        have hfull (y : ℝ) : (genericWholeLaw 0 (R 0 y)).toMeasure.real
            (genericLowerSpeedEvent lam) = 1 := by
          have hzero := (hn R hR _ htail.2 0 0 0 y).mp (h0 R hR)
          exact measureReal_eq_one_of_union
            (by rw [Set.union_comm]; exact generic_speed_threshold_cover _ lam (hs R hR 0 y)) hzero
        -- The reflected inequality uses full lower-tail mass at both roots.
        apply (slope_comparison (k := 0) hshape.2 tendsto_inv_atTop_zero).2
        filter_upwards [eventually_gt_atTop 0] with x hx
        have hle := ((hbound R hR 0 x).2 hx).2
        dsimp only at hle
        rw [hfull x, hfull 0, mul_one, mul_one] at hle
        rw [add_zero]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mp hle) hx.le
      · left
        filter_upwards [hEae, hpos, hg, hbAE] with γ hγ hp hshape hbound
        let R := Q ⟨γ, hγ⟩
        have hR : is_generic_polymer_family γ R := hQ ⟨γ, hγ⟩
        have hp' : 0 < (genericWholeLaw 0 (R 0 0)).toMeasure.real (genericUpperSpeedEvent lam) :=
          ENNReal.toReal_pos (hp R hR) (measure_ne_top _ _)
        apply (slope_comparison (k := Real.log ((genericWholeLaw 0 (R 0 0)).toMeasure.real
          (genericUpperSpeedEvent lam))) hshape.2 tendsto_inv_atTop_zero).1
        filter_upwards [eventually_gt_atTop 0] with x hx
        exact div_le_div_of_nonneg_right (exp_mul_le_exp_iff hp' |>.mp
          (((hbound R hR 0 x).2 hx).1)) hx.le
  -- Transfer the inequalities to the stationary profiles before taking the common cuts.
  have hprofile := (h_extension M P hP ν hν).2 0
  have hcast : Tendsto (fun x : ℚ => (x : ℝ)) atTop atTop :=
    tendsto_ratCast_atTop_iff.mpr tendsto_id
  have hnegcast : Tendsto (fun x : ℚ => -1 * (x : ℝ)) atTop atBot :=
    by simpa only [neg_one_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp hcast
  have hposcast : Tendsto (fun x : ℚ => 1 * (x : ℝ)) atTop atTop :=
    by simpa only [one_mul] using hcast
  obtain ⟨am, ham⟩ := tendsto_ae_of_rational_slope_bounds (L := (atTop : Filter ℚ)) _
    (fun q => transfer_profile_bounds P (-1) hnegcast hprofile q (hcuts q).1)
  obtain ⟨ap, hap⟩ := tendsto_ae_of_rational_slope_bounds (L := (atTop : Filter ℚ)) _
    (fun q => transfer_profile_bounds P 1 hposcast hprofile q (hcuts q).2)
  have hc (d : ℝ) (hd : d ≠ 0) (f : State) (x : ℝ) (hx : 0 < x) :
      ContinuousAt (fun y => ((Real.log (f.1.1 (d * y)) / (d * y) : ℝ) : EReal)) x :=
    (profile_log_slope_continuous f.1.2.1 (d * x) (f.1.2.2.1 _)
      (mul_ne_zero hd hx.ne')).comp (continuous_const.mul continuous_id).continuousAt
  have hlt : ∀ᵐ f ∂P, has_stationary_left_slope f am := ham.mono fun f hf => by
    have hre := (tendsto_rat_atTop_iff (hc (-1) (by norm_num) f)).mp hf
    exact (spatial_slope_tendsto f _ ((eventually_lt_atBot 0).mono fun _ h => h.ne) _).mpr
      (tendsto_negative_atTop_iff.mp (by simpa only [neg_one_mul] using hre))
  have hrt : ∀ᵐ f ∂P, has_stationary_right_slope f ap := hap.mono fun f hf => by
    have hre := (tendsto_rat_atTop_iff (hc 1 one_ne_zero f)).mp hf
    exact (spatial_slope_tendsto f _ ((eventually_gt_atTop 0).mono fun _ h => h.ne') _).mpr
      (by simpa only [one_mul] using hre)
  -- A sample in the common full-measure set identifies any two candidate pairs.
  refine ⟨(am, ap), ⟨(mem_ae_iff_prob_eq_one (stationary_slope_measurable ap).2).mp hrt,
    (mem_ae_iff_prob_eq_one (stationary_slope_measurable am).1).mp hlt⟩, ?_⟩
  rintro ⟨bm, bp⟩ ⟨hbp, hbm⟩
  have hbm' : ∀ᵐ f ∂P, has_stationary_left_slope f bm := (mem_ae_iff_prob_eq_one (stationary_slope_measurable bm).1).mpr hbm
  have hbp' : ∀ᵐ f ∂P, has_stationary_right_slope f bp := (mem_ae_iff_prob_eq_one (stationary_slope_measurable bp).2).mpr hbp
  obtain ⟨f, hfLeft, hfRight, hbLeft, hbRight⟩ := (hlt.and (hrt.and (hbm'.and hbp'))).exists
  have hneg := (eventually_lt_atBot (0 : ℝ)).mono fun _ h => h.ne
  have hpos := (eventually_gt_atTop (0 : ℝ)).mono fun _ h => h.ne'
  exact Prod.ext
    (tendsto_nhds_unique ((spatial_slope_tendsto f _ hneg bm).mp hbLeft)
      ((spatial_slope_tendsto f _ hneg am).mp hfLeft))
    (tendsto_nhds_unique ((spatial_slope_tendsto f _ hpos bp).mp hbRight)
      ((spatial_slope_tendsto f _ hpos ap).mp hfRight))

/-- For the ergodic stationary law `P`, `la-pm` gives a unique deterministic
pair of possibly infinite left and right limits of `log f(x) / x`, shared by
`P`-almost every profile. -/
theorem deterministic_extended_slopes_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P) :
    ∃! slopes : EReal × EReal,
      is_deterministic_extended_slopes P slopes.1 slopes.2 := by
  exact deterministic_extended_slopes_provider_of_deps M P hP
    generic_polymer_exists_unique_provider
    exists_measurable_generic_polymer_family
    generic_polymer_extended_speed_exists_provider
    generic_polymer_tail_null_iff_provider
    generic_speed_tail_busemann_bounds
    stationary_extension_green_marginal
    stationary_extension_properties_provider
end KPZErgodicity
end
