module

public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedEssentialEndpointsAux
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedMixture
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedEssentialSup
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedEssentialInf
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericSpeedLiminf
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.GenericSpeed.SpatialSlopePoint
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.GreenReconstruction.SignedSpatialMonotonicity
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedLawProperties
public import KPZErgodicity.Main.GenericSpeed.SpeedBetweenStationarySlopes
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedMixtureBounds
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import GreensCDRP.CanonicalNoise.Identification
public import HermiteSobolev.Space.ProbabilitySpaceModel
public import GreensCDRP.Setting.Provider.RnFieldRegular

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter AppendixCExtension
open SpeedEndpointReflection
open scoped ENNReal Topology

universe u

private theorem reflect_whole (Q : GenericPolymerFamily)
    (t y : ℝ) :
    (genericWholeLaw t ((Q t (-y)).map (fun X => -X))).toMeasure =
      Measure.map (fun X : C(ℝ, ℝ) => -X) (genericWholeLaw t (Q t (-y))).toMeasure := by
  have hw : Measurable (genericWholePath t) := (ContinuousMap.continuous_precomp _).measurable
  simp only [genericWholeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hw measurable_neg, Measure.map_map measurable_neg hw]
  rfl

private theorem realized_speed_reflect_readout (X : C(ℝ, ℝ)) {v : EReal}
    (h : is_realized_generic_speed X v) :
    -genericSpeedLimsup (-X) = -(-genericSpeedLimsup X) := by
  let : (backwardPolymerTimeFilter 0).NeBot := by
    apply Filter.comap_neBot_iff_frequently.mpr
    apply Eventually.frequently
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
    exact ⟨⟨r, hr.le, hr⟩, rfl⟩
  have hL : genericSpeedLimsup X = v := Tendsto.limsup_eq h
  have hI : genericSpeedLiminf X = v := Tendsto.liminf_eq h
  have he :
      (fun r : BackwardPolymerTime 0 => (((-X) r.1 / r.1 : ℝ) : EReal)) =
        -(fun r : BackwardPolymerTime 0 => ((X r.1 / r.1 : ℝ) : EReal)) := by
    funext r
    simp [neg_div]
  have hneg : genericSpeedLimsup (-X) = -v := by
    unfold genericSpeedLimsup
    rw [he, EReal.limsup_neg]
    exact congrArg Neg.neg hI
  rw [hneg, hL]

/-- On realized speeds the reflected upper endpoint is the negative of the lower endpoint in `bb556`. -/
private theorem reflect_speed_essential_endpoint (Q : GenericPolymerFamily)
    (hm : AEMeasurable (fun X => -genericSpeedLimsup X) (genericWholeLaw 0 (Q 0 0)).toMeasure)
    (hmR : AEMeasurable (fun X => -genericSpeedLimsup X)
      (genericWholeLaw 0 (reflectFamily Q 0 0)).toMeasure)
    (hlim : ∀ᵐ X ∂(genericWholeLaw 0 (Q 0 0)).toMeasure, ∃ v : ℝ,
      is_realized_generic_speed X (v : EReal)) :
    genericSpeedEssentialSup 0 (reflectFamily Q 0 0) = -genericSpeedEssentialInf 0 (Q 0 0) := by
  have hW : (genericWholeLaw 0 (reflectFamily Q 0 0)).toMeasure =
      Measure.map (fun X : C(ℝ, ℝ) => -X) (genericWholeLaw 0 (Q 0 0)).toMeasure := by
    simpa only [reflectFamily, neg_zero] using reflect_whole Q 0 0
  have hPush : genericSpeedPushforward 0 (reflectFamily Q 0 0) =
      Measure.map (fun v : EReal => -v) (genericSpeedPushforward 0 (Q 0 0)) := by
    rw [hW] at hmR
    unfold genericSpeedPushforward
    rw [hW, AEMeasurable.map_map_of_aemeasurable hmR measurable_neg.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hm]
    apply Measure.map_congr
    filter_upwards [hlim] with X hX
    obtain ⟨v, hv⟩ := hX
    exact realized_speed_reflect_readout X hv
  rw [genericSpeedEssentialSup, hPush]
  change essSup id (Measure.map (Neg.neg : EReal → EReal) (genericSpeedPushforward 0 (Q 0 0))) = _
  rw [essSup_map_measure_of_measurable measurable_id
    (measurable_neg : Measurable (Neg.neg : EReal → EReal)).aemeasurable]
  exact EReal.limsup_neg (v := id)

private def positiveIntegerPoint (n : ℕ) : SpatialSlopePoint :=
  ⟨(n : ℝ) + 1, by positivity⟩

private theorem positiveIntegerPoint_tendsto :
    Tendsto positiveIntegerPoint atTop (comap (Subtype.val : SpatialSlopePoint → ℝ) atTop) :=
  tendsto_comap_iff.mpr ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

private theorem busemann_integer_slope (b : ContinuousCocycle) (lam : ℝ)
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : SpatialSlopePoint => |x.1|) atTop) (𝓝 0)) :
    Tendsto (fun n : ℕ => b ((0,0),(0,(n : ℝ) + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 lam) := by
  have ht : Tendsto positiveIntegerPoint atTop (comap (fun x : SpatialSlopePoint => |x.1|) atTop) := by
    apply tendsto_comap_iff.mpr
    exact ((tendsto_comap_iff.mp positiveIntegerPoint_tendsto).congr fun n =>
      (abs_of_pos (by change (0 : ℝ) < (n : ℝ) + 1; positivity)).symm)
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hgrowth.comp ht)
  have hdiff : Tendsto (fun n : ℕ => b ((0,0),(0,(n : ℝ) + 1)) / ((n : ℝ) + 1) - lam)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simp only [Function.comp_def, ENNReal.toReal_zero] at he
    refine he.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [busemannAnchoredSpatialGrowthError, positiveIntegerPoint, abs_of_pos hn]
    rw [ENNReal.toReal_ofReal (by positivity), ← div_eq_inv_mul]
    change |b ((0,0),(0,(n : ℝ) + 1)) - lam * ((n : ℝ) + 1)| / ((n : ℝ) + 1) =
      |b ((0,0),(0,(n : ℝ) + 1)) / ((n : ℝ) + 1) - lam|
    calc
      _ = |(b ((0,0),(0,(n : ℝ) + 1)) - lam * ((n : ℝ) + 1)) / ((n : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos hn]
      _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ hn.ne']
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const lam

-- The two same-time slope sequences have the same law by the restart at zero.
private theorem origin_slope_sequence_law
    {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (ν : Measure Gamma) (hν : IsExtension M P ν) :
    Measure.map (fun γ : Gamma => fun n : ℕ =>
      (genericCocycle γ 0 0 0 (positiveIntegerPoint n).1 / (positiveIntegerPoint n).1 : ℝ)) ν =
    Measure.map (fun f : State => fun n : ℕ => stationaryLogSlope f (positiveIntegerPoint n)) P := by
  let read (γ : GammaS 0) (n : ℕ) :=
    γ.2 ⟨(0,0,0,(positiveIntegerPoint n).1), le_rfl, le_rfl⟩ / (positiveIntegerPoint n).1
  have hread : Measurable read := measurable_pi_iff.mpr fun _ =>
    ((ContinuousMap.measurable_eval _).comp measurable_snd).div_const _
  let := (sample_probability_provider M).2.1
  let V (f : State) (n : ℕ) := stationaryLogSlope f (positiveIntegerPoint n)
  have hV : Measurable V := measurable_pi_iff.mpr fun n => by
    have hmeas := ((continuous_profile_value_provider.measurable.comp
      ((continuous_subtype_val.measurable : Measurable (fun f : State => f.1)).prodMk
        (measurable_const (a := (positiveIntegerPoint n).1)))))
    exact hmeas.log.div_const _
  have heq : read ∘ jointS M 0 = V ∘ (Prod.snd : Sample M × State → State) := by
    ext p n
    change (Real.log (physicalSolution M 0 ⟨0, le_rfl⟩ p.1.1 p.2.1
      (positiveIntegerPoint n).1).toReal -
      Real.log (physicalSolution M 0 ⟨0, le_rfl⟩ p.1.1 p.2.1 0).toReal) /
      (positiveIntegerPoint n).1 = _
    simp only [physicalSolution, lt_irrefl, dite_false, ENNReal.toReal_ofReal
      (p.2.1.2.2.1 _).le, p.2.2, ENNReal.ofReal_one, ENNReal.toReal_one, Real.log_one, sub_zero, Function.comp_apply, V,
      stationaryLogSlope]
  change Measure.map (read ∘ restrictS 0) ν = Measure.map V P
  rw [← Measure.map_map hread (continuous_restrictS 0).measurable, hν.2 0, pS,
    Measure.map_map hread ((readouts_measurable_provider M).1 0).1, heq,
    ← Measure.map_map hV measurable_snd, measurePreserving_snd.map_eq]

private theorem origin_slope_ae {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (ν : Measure Gamma) (hν : IsExtension M P ν) :
    ∀ᵐ γ ∂ν, ∀ lp : EReal, P {f | has_stationary_right_slope f lp} = 1 →
      Tendsto (fun n : ℕ =>
        ((genericCocycle γ 0 0 0 ((n : ℝ) + 1) / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 lp) := by
  let T (lp : EReal) : Set (ℕ → ℝ) :=
    {v | Tendsto (fun n => (v n : EReal)) atTop (𝓝 lp)}
  have hT (lp : EReal) : MeasurableSet (T lp) :=
    measurableSet_tendsto (𝓝 lp) fun _ => EReal.measurableEmbedding_coe.measurable.comp (measurable_pi_apply _)
  have hFull (lp : EReal) (hlp : P {f | has_stationary_right_slope f lp} = 1) :
      Measure.map (fun f : State => fun n => stationaryLogSlope f (positiveIntegerPoint n)) P
        (T lp) = 1 := by
    have hV : Measurable (fun f : State => fun n => stationaryLogSlope f (positiveIntegerPoint n)) :=
      measurable_pi_iff.mpr fun n => by
        exact (continuous_profile_value_provider.measurable.comp
          ((continuous_subtype_val.measurable : Measurable (fun f : State => f.1)).prodMk
            (measurable_const (a := (positiveIntegerPoint n).1)))).log.div_const _
    rw [Measure.map_apply hV (hT lp)]
    refine le_antisymm (prob_le_one) (hlp ▸ measure_mono ?_)
    intro f hf
    exact hf.comp positiveIntegerPoint_tendsto
  -- Fix a deterministic slope if one is specified, then use uniqueness of the sequence limit.
  by_cases hex : ∃ lp : EReal, P {f | has_stationary_right_slope f lp} = 1
  · obtain ⟨lp, hlp⟩ := hex
    let V (γ : Gamma) (n : ℕ) :=
      genericCocycle γ 0 0 0 (positiveIntegerPoint n).1 / (positiveIntegerPoint n).1
    have hV : Measurable V := measurable_pi_iff.mpr fun _ =>
      ((ContinuousMap.measurable_eval _).comp measurable_snd).div_const _
    let : IsProbabilityMeasure ν := hν.1
    have hνfull (a : EReal) (ha : P {f | has_stationary_right_slope f a} = 1) :
        ∀ᵐ γ ∂ν, V γ ∈ T a := by
      apply (mem_ae_iff_prob_eq_one ((hT a).preimage hV)).mpr
      rw [← Measure.map_apply hV (hT a), origin_slope_sequence_law M P ν hν]
      exact hFull a ha
    have huniq (a : EReal) (ha : P {f | has_stationary_right_slope f a} = 1) : a = lp := by
      have hadd : ∀ᵐ γ ∂ν, V γ ∈ T a ∧ V γ ∈ T lp := (hνfull a ha).and (hνfull lp hlp)
      obtain ⟨γ, hγa, hγlp⟩ := hadd.exists
      exact tendsto_nhds_unique hγa hγlp
    filter_upwards [hνfull lp hlp] with γ hγ a ha
    rw [huniq a ha]
    exact hγ
  · exact ae_of_all _ fun _ a ha => (hex ⟨a,ha⟩).elim

-- Disintegrating the graph of the readout transfers the same noise witness
-- for all slopes, including the random flank of the realized speed law.
private theorem green_readout_witness_ae
    (μ : Measure HermiteSobolev.HDual) [IsProbabilityMeasure μ]
    (read : HermiteSobolev.HDual → CountableGreenReadout) (hread : Measurable read)
    (p : HermiteSobolev.HDual → Prop) (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ r ∂μ.map read, ∃ ω, read ω = r ∧ p ω := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  let K := condDistrib id read μ
  obtain ⟨N, hNp, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hgraph : ∀ᵐ z ∂(μ.map read) ⊗ₘ K, read z.2 = z.1 ∧ z.2 ∈ Nᶜ := by
    rw [compProd_map_condDistrib hread.aemeasurable measurable_id.aemeasurable]
    apply (ae_map_iff (hread.prodMk measurable_id).aemeasurable
      ((measurableSet_eq_fun (hread.comp measurable_snd) measurable_fst).inter
        (measurable_snd hNm.compl))).mpr
    have hNae : Nᶜ ∈ ae μ := mem_ae_iff.mpr (by rwa [compl_compl])
    change ∀ᵐ ω ∂μ, ω ∈ Nᶜ at hNae
    filter_upwards [hNae] with ω hω
    exact ⟨rfl, hω⟩
  have hK := Measure.ae_ae_of_ae_compProd hgraph
  filter_upwards [hK] with r hr
  let : IsProbabilityMeasure (K r) := (inferInstance : IsMarkovKernel K).isProbabilityMeasure r
  obtain ⟨ω, heq, hω⟩ := hr.exists
  exact ⟨ω, heq, not_not.mp fun hn => hω (hNp hn)⟩

private theorem readout_map_eq {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω)
    (ν : Measure Gamma) (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (hG : Measurable G)
    (hGval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : Gamma => γ.1) ν = Measure.map G M.probability)
    {ι : HermiteSobolev.Inclusion} (Pnoise : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z) :
    Measure.map genericCountableGreenReadout ν =
      Measure.map (fun ω => countableGreenReadout (Z ω)) Pnoise.1 := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : IsProbabilityMeasure Pnoise.1 := Pnoise.property.1
  let R (g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) : CountableGreenReadout :=
    fun q => g ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
      by change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ); exact Rat.cast_lt.mpr q.2⟩
  have hR : Measurable R := Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have hread : Measurable countableGreenReadout := by
    apply Measurable.of_eval
    intro q
    let p : ↥GreensCDRP.timeOrderedQuadruples × ℝ :=
      (⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
        (Rat.cast_lt.mpr q.2 : (q.1.1.1 : ℝ) < q.1.2.1).le⟩, 1)
    exact (ContinuousMap.measurable_eval (Y := ℝ) p).const_mul _
  have heq : R ∘ G = countableGreenReadout ∘ M.green := by
    funext ω q
    exact hGval ω _
  -- Read the same physical Green coordinates in the two white-noise realizations.
  change Measure.map (R ∘ Prod.fst) ν = _
  rw [← Measure.map_map hR measurable_fst, hlaw, Measure.map_map hR hG, heq]
  exact ((normalizedGreenField_identDistrib_of_whiteNoise M.probability Pnoise.1
    M.noise W M.whiteNoise hW M.green Z M.rnField hZ).comp hread).map_eq

private theorem speed_support_le (Q : BackwardPolymerLaw 0) (lm lp : EReal)
    (hm : AEMeasurable (fun X => -genericSpeedLimsup X) (genericWholeLaw 0 Q).toMeasure)
    (hbound : (genericWholeLaw 0 Q).toMeasure
      {X | ∃ v : EReal, is_realized_generic_speed X v ∧ -lp ≤ v ∧ v ≤ -lm} = 1) :
    genericSpeedEssentialSup 0 Q ≤ lp := by
  have hrealized : ∀ᵐ X ∂(genericWholeLaw 0 Q).toMeasure, -genericSpeedLimsup X ≤ lp := by
    -- The measurable upper bound contains the entire mass-one realized-speed set.
    have hset : MeasurableSet (Set.Iic lp) := measurableSet_Iic
    have hmass : (genericSpeedPushforward 0 Q) (Set.Iic lp) = 1 := by
      rw [genericSpeedPushforward, Measure.map_apply_of_aemeasurable hm hset]
      apply le_antisymm prob_le_one
      have hne : (backwardPolymerTimeFilter 0).NeBot := by
        apply Filter.comap_neBot_iff_frequently.mpr
        apply Eventually.frequently
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
        exact ⟨⟨r, hr.le, hr⟩, rfl⟩
      have hsub : {X | ∃ v : EReal, is_realized_generic_speed X v ∧ -lp ≤ v ∧ v ≤ -lm} ⊆
          (fun X => -genericSpeedLimsup X) ⁻¹' Set.Iic lp := by
        rintro X ⟨v, hv, hlo, _⟩
        change -genericSpeedLimsup X ≤ lp
        rw [show genericSpeedLimsup X = v from hv.limsup_eq]
        exact EReal.neg_le_of_neg_le hlo
      exact hbound ▸ measure_mono hsub
    let : IsProbabilityMeasure (genericSpeedPushforward 0 Q) :=
      (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    exact ae_of_ae_map hm ((mem_ae_iff_prob_eq_one hset).mpr hmass)
  unfold genericSpeedEssentialSup genericSpeedPushforward
  exact essSup_le_of_ae_le lp ((ae_map_iff hm measurableSet_Iic).mpr hrealized)

private theorem right_slope_eq_essential_sup
    (Q : BackwardPolymerLaw 0) (b : SignedCocycle) (γ : Gamma) (lp : EReal)
    [IsProbabilityMeasure (genericSpeedLaw 0 Q)]
    (hinf : genericSpeedPushforward 0 Q {⊥, ⊤} = 0)
    (hsupport : genericSpeedEssentialSup 0 Q ≤ lp)
    (hGeneric : Tendsto (fun n : ℕ =>
      ((genericCocycle γ 0 0 0 ((n : ℝ) + 1) / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 lp))
    (hBusemann : ∀ (a : ℝ) (sig : BusemannSign), Tendsto
      (fun n : ℕ => b a sig ((0,0),(0,(n : ℝ) + 1)) / ((n : ℝ) + 1)) atTop (𝓝 a))
    (hmono : ∀ (n : ℕ) (a c : ℝ), a < c →
      b a .minus ((0,0),(0,(n : ℝ) + 1)) ≤ b c .minus ((0,0),(0,(n : ℝ) + 1)) ∧
      b a .plus ((0,0),(0,(n : ℝ) + 1)) ≤ b c .plus ((0,0),(0,(n : ℝ) + 1)))
    (hMix : ∀ (n : ℕ),
      genericSpeedMixture 0 Q b .minus 0 ((n : ℝ) + 1) ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ 0 0 0 ((n : ℝ) + 1))) ∧
      ENNReal.ofReal (Real.exp (genericCocycle γ 0 0 0 ((n : ℝ) + 1))) ≤
        genericSpeedMixture 0 Q b .plus 0 ((n : ℝ) + 1)) :
    lp = genericSpeedEssentialSup 0 Q := by
  let μ := genericSpeedLaw 0 Q
  let η := genericSpeedPushforward 0 Q
  let s := genericSpeedEssentialSup 0 Q
  have hMap : Measure.map Real.toEReal μ = η := by
    rw [show μ = η.comap Real.toEReal from rfl, EReal.measurableEmbedding_coe.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    change Set.range Real.toEReal ∈ ae η
    rw [mem_ae_iff, EReal.range_coe_eq_Ioo]
    have heq : (Set.Ioo (⊥ : EReal) ⊤)ᶜ = {⊥, ⊤} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, le_bot_iff, top_le_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [heq]
    exact hinf
  have hTail (a : ℝ) : μ (Set.Ioi a) = η (Set.Ioi (a : EReal)) := by
    rw [← hMap, EReal.measurableEmbedding_coe.map_apply]
    congr 1
    ext x
    exact EReal.coe_lt_coe_iff.symm
  -- A positive tail mass costs only a constant in the logarithmic lower bound.
  have hLower (a : ℝ) (ha : (a : EReal) < s) : (a : EReal) ≤ lp := by
    have hm : μ (Set.Ioi a) ≠ 0 := by
      rw [hTail]
      intro hzero
      have hb : ∀ᵐ z ∂η, z ≤ (a : EReal) := ae_iff.mpr (by simp_rw [not_le]; exact hzero)
      exact ha.not_ge (essSup_le_of_ae_le _ hb)
    have hmass : μ (Set.Ioi a) = ENNReal.ofReal (μ.real (Set.Ioi a)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hpos : 0 < μ.real (Set.Ioi a) := ENNReal.toReal_pos hm (measure_ne_top _ _)
    have hcompare (n : ℕ) :
        b a .minus ((0,0),(0,(n : ℝ) + 1)) + Real.log (μ.real (Set.Ioi a)) ≤
          genericCocycle γ 0 0 0 ((n : ℝ) + 1) := by
      let w := busemannMixtureWeight b .minus 0 0 ((n : ℝ) + 1)
      have hw : w a * μ (Set.Ioi a) ≤ ENNReal.ofReal
          (Real.exp (genericCocycle γ 0 0 0 ((n : ℝ) + 1))) := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_Ioi (fun c hc =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmono n a c hc).1))).trans
          ((setLIntegral_le_lintegral (Set.Ioi a) w).trans (hMix n).1)
      have h := hw
      rw [hmass] at h
      change ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (μ.real (Set.Ioi a)) ≤ _ at h
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_log hpos, ← Real.exp_add] at h
      exact Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)
    have hc : Tendsto (fun n : ℕ => Real.log (μ.real (Set.Ioi a)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_comap_iff.mp positiveIntegerPoint_tendsto)
    have hlim := (hBusemann a .minus).add hc
    rw [add_zero] at hlim
    exact le_of_tendsto_of_tendsto' (EReal.tendsto_coe.mpr hlim) hGeneric fun n => by
      apply EReal.coe_le_coe_iff.mpr
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hcompare n) (by positivity)
  -- A deterministic flank above the support bounds the entire upper mixture.
  have hUpper (a : ℝ) (ha : s < (a : EReal)) : lp ≤ (a : EReal) := by
    have hle : ∀ᵐ z ∂η, z ≤ s := ae_le_essSup (f := fun z : EReal => z)
    have hlt : ∀ᵐ c ∂μ, c < a := by
      rw [← hMap] at hle
      exact (ae_of_ae_map EReal.measurableEmbedding_coe.measurable.aemeasurable hle).mono fun c hc =>
        EReal.coe_lt_coe_iff.mp (hc.trans_lt ha)
    have hcompare (n : ℕ) :
        genericCocycle γ 0 0 0 ((n : ℝ) + 1) ≤ b a .plus ((0,0),(0,(n : ℝ) + 1)) := by
      let w := busemannMixtureWeight b .plus 0 0 ((n : ℝ) + 1)
      have hw : genericSpeedMixture 0 Q b .plus 0 ((n : ℝ) + 1) ≤ w a := by
        calc
          _ ≤ ∫⁻ _, w a ∂μ := lintegral_mono_ae (hlt.mono fun c hc =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmono n c a hc).2))
          _ = w a := lintegral_const _ |>.trans (by simp [μ])
      exact Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
        ((hMix n).2.trans hw))
    exact le_of_tendsto_of_tendsto' hGeneric (EReal.tendsto_coe.mpr (hBusemann a .plus))
      fun n => EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (hcompare n) (by positivity))
  by_cases htop : s = ⊤
  · change lp = s
    rw [htop]
    apply top_unique
    by_contra! h
    obtain ⟨a, hlpa, hat⟩ := EReal.exists_between_coe_real h
    exact hlpa.not_ge (hLower a (htop.symm ▸ hat))
  · refine le_antisymm ?_ hsupport
    by_contra! h
    obtain ⟨a, hsa, halp⟩ := EReal.exists_between_coe_real h
    exact halp.not_ge (hUpper a hsa)

set_option linter.unusedVariables false in
/-- The deterministic slopes are the essential endpoints of the negated speed law
(`bb556`). This core assumes `generic_speed_law_properties_provider` from
`KM-PROVE-MAIN-SPEED-LAW`, `generic_speed_between_stationary_slopes` from
`KM-PROVE-MAIN-SPEED-SLOPE-BOUNDS`, `generic_speed_mixture_bounds_provider` from
`KM-PROVE-MAIN-MIXTURE`, and `stationary_extension_green_marginal` from
`KM-PROVE-MAIN-GREEN-MARGINAL`. -/
theorem generic_speed_essential_endpoints_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_generic_speed_law_properties_provider : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
          AEMeasurable (fun X => -genericSpeedLimsup X)
            (genericWholeLaw t (Q t x)).toMeasure ∧
          (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
            ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
              -genericSpeedLimsup X = (-v : ℝ)) ∧
          genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
          IsProbabilityMeasure (genericSpeedLaw t (Q t x)))
    (h_generic_speed_between_stationary_slopes : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
        ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
            (genericWholeLaw 0 (Q 0 0)).toMeasure
              {X | ∃ v : EReal, is_realized_generic_speed X v ∧
                -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1)
    (h_generic_speed_mixture_bounds_provider : ∀ (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann Pnoise.1 W Z B)
      {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ F : CountableGreenReadout → SignedCocycle,
        @Measurable _ _ inferInstance signedCocycleSigma F ∧
        (∀ ω, B ω = F (countableGreenReadout (Z ω))) ∧
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            (∀ (t x y : ℝ), x < y → ∀ sig : BusemannSign,
              Measurable (busemannMixtureWeight (genericBusemannReadout F γ) sig t x y)) ∧
            (∀ (t x y : ℝ), x < y →
              genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y ≤
                ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
              ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
                genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .plus x y) ∧
            ∀ (t x y : ℝ), x < y →
              Integrable (fun lam => Real.exp
                (genericBusemannReadout F γ lam .minus ((t,x),(t,y))))
                (genericSpeedLaw t (Q t x)) ∧
              genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y < ⊤)
    (h_stationary_extension_green_marginal : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
        Measurable G ∧
        (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
          G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
        Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
          Measure.map G M.probability) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          lamPlus = genericSpeedEssentialSup 0 (Q 0 0) ∧
          lamMinus = genericSpeedEssentialInf 0 (Q 0 0) := by
  classical
  -- Use a canonical Busemann reconstruction and keep the mixture's factor F.
  obtain ⟨ι, _, _, Pnoise, W, _, hWnoise, hrecall, _, _, _⟩ :=
    HermiteSobolev.exists_probability_space_model_provider
  let : IsProbabilityMeasure Pnoise.1 := Pnoise.property.1
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux Pnoise.1 W).mp hWnoise
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ Pnoise.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Pnoise W hW hrecall Z hZ
  have hgrowth := busemann_anchored_spatial_growth_provider ι Pnoise W hW hrecall Z hZ B hB
  have hmono := original_noise_busemann_spatial_slope_monotonicity Pnoise.1 W hW Z hZ B hB
  have hread : Measurable (fun ω => countableGreenReadout (Z ω)) := by
    apply Measurable.of_eval
    intro q
    change Measurable (fun ω => GreensCDRP.heat ((q.1.2.1 : ℝ) - q.1.1.1)
      ((q.1.2.2 : ℝ) - q.1.1.2) * Z ω
        (⟨_, (Rat.cast_lt.mpr q.2 : (q.1.1.1 : ℝ) < q.1.2.1).le⟩, 1))
    exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ.1)
  have hwitness := green_readout_witness_ae Pnoise.1 _ hread _
    ((Measure.ae_completion Pnoise.1) ▸ (hgrowth.and hmono))
  have upper (P' : Measure State) [IsProbabilityMeasure P']
      (hP' : is_ergodic_initial M P') (ν' : Measure Gamma) (hν' : IsExtension M P' ν') :
      ∀ᵐ γ ∂ν', ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lm lp : EReal, is_deterministic_extended_slopes P' lm lp →
          lp = genericSpeedEssentialSup 0 (Q 0 0) := by
    let : IsProbabilityMeasure ν' := hν'.1
    obtain ⟨G, hG, hGval, hGmap⟩ := h_stationary_extension_green_marginal M P' ν' hν'
    obtain ⟨F, _, hFB, U, hmU, hpU, hU⟩ :=
      h_generic_speed_mixture_bounds_provider ι Pnoise W hW hrecall Z hZ B hB M P' hP' ν' hν'
    obtain ⟨D, hmD, hpD, hD⟩ := h_generic_speed_law_properties_provider M P' hP' ν' hν'
    obtain ⟨S, hmS, hpS, hS⟩ := h_generic_speed_between_stationary_slopes M P' hP' ν' hν'
    -- The Green marginal transfers growth and monotonicity for this same F.
    have hMap := readout_map_eq M ν' G hG hGval hGmap Pnoise W hW Z hZ
    have hread' : Measurable genericCountableGreenReadout :=
      measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).comp measurable_fst
    have hw' := ae_of_ae_map hread'.aemeasurable (hMap.symm ▸ hwitness)
    filter_upwards [hw', origin_slope_ae M P' ν' hν', (mem_ae_iff_prob_eq_one hmU).mpr hpU,
      (mem_ae_iff_prob_eq_one hmD).mpr hpD, (mem_ae_iff_prob_eq_one hmS).mpr hpS]
      with γ hγw hγs hγU hγD hγS
    intro Q hQ lm lp hs
    obtain ⟨ω, heq, hωg, hωmono⟩ := hγw
    have hb : genericBusemannReadout F γ = B ω := by
      rw [hFB ω, genericBusemannReadout, heq]
    obtain ⟨hmeas, _, hinf, hprob⟩ := hD γ hγD Q hQ 0 0
    let : IsProbabilityMeasure (genericSpeedLaw 0 (Q 0 0)) := hprob
    have hsupport := speed_support_le (Q 0 0) lm lp hmeas (hS γ hγS Q hQ lm lp hs)
    -- Use the two mixture inequalities at the fixed root and positive integer locations.
    apply right_slope_eq_essential_sup (Q 0 0) (B ω) γ lp hinf hsupport (hγs lp hs.1)
    · exact fun a sig => busemann_integer_slope _ a (hωg 0 a sig)
    · intro n a c hac
      have h := hωmono 0 0 ((n : ℝ) + 1) a c (by positivity) hac
      exact ⟨h.1.trans h.2.1, h.2.1.trans h.2.2.1⟩
    · intro n
      simpa only [hb] using (hU γ hγU Q hQ).2.1 0 0 ((n : ℝ) + 1) (by positivity)
  -- Transport the initial law, the extension, and the polymer family together.
  let : IsProbabilityMeasure ν := hν.1
  let P' := Measure.map reflectState P
  let ν' := Measure.map reflectEnv ν
  have hP' := reflected_ergodic_initial M P hP
  have hν' := reflected_extension M P ν hν
  let : IsProbabilityMeasure P' := inferInstance
  let : IsProbabilityMeasure ν' := hν'.1
  obtain ⟨D, hmD, hpD, hD⟩ := h_generic_speed_law_properties_provider M P hP ν hν
  obtain ⟨D', hmD', hpD', hD'⟩ := h_generic_speed_law_properties_provider M P' hP' ν' hν'
  have hevent : ∀ᵐ γ ∂ν, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
      ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
        lamPlus = genericSpeedEssentialSup 0 (Q 0 0) ∧
        lamMinus = genericSpeedEssentialInf 0 (Q 0 0) := by
    filter_upwards [upper P hP ν hν,
      ae_of_ae_map measurable_reflectEnv.aemeasurable (upper P' hP' ν' hν'),
      (mem_ae_iff_prob_eq_one hmD).mpr hpD,
      ae_of_ae_map measurable_reflectEnv.aemeasurable ((mem_ae_iff_prob_eq_one hmD').mpr hpD')]
      with γ hγ hγ' hγD hγD'
    intro Q hQ lm lp hs
    refine ⟨hγ Q hQ lm lp hs, ?_⟩
    have hQr := reflect_family γ Q hQ
    have hUpper := hγ' (reflectFamily Q) hQr (-lp) (-lm) (reflected_slopes P lm lp hs)
    have hD0 := hD γ hγD Q hQ 0 0
    have hD0' := hD' (reflectEnv γ) hγD' (reflectFamily Q) hQr 0 0
    have hlim : ∀ᵐ X ∂(genericWholeLaw 0 (Q 0 0)).toMeasure,
        ∃ v : ℝ, is_realized_generic_speed X (v : EReal) :=
      hD0.2.1.mono fun _ ⟨v, hv, _⟩ => ⟨v, hv⟩
    rw [reflect_speed_essential_endpoint Q hD0.1 hD0'.1 hlim] at hUpper
    exact neg_injective hUpper
  obtain ⟨N, hsub, hmN, hpN⟩ := exists_measurable_superset_of_null (ae_iff.mp hevent)
  exact ⟨Nᶜ, hmN.compl, (prob_compl_eq_zero_iff hmN.compl).mp (by simpa using hpN),
    fun _ hγ => not_not.mp fun hn => hγ (hsub hn)⟩

/-- The deterministic slopes are the essential speed endpoints, as in `bb556`. -/
theorem generic_speed_essential_endpoints_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          lamPlus = genericSpeedEssentialSup 0 (Q 0 0) ∧
          lamMinus = genericSpeedEssentialInf 0 (Q 0 0) := by
  exact generic_speed_essential_endpoints_provider_of_deps
    (h_generic_speed_law_properties_provider := @generic_speed_law_properties_provider)
    (h_generic_speed_between_stationary_slopes := @generic_speed_between_stationary_slopes)
    (h_generic_speed_mixture_bounds_provider := generic_speed_mixture_bounds_provider)
    (h_stationary_extension_green_marginal := @stationary_extension_green_marginal)
    M P hP ν hν

end KPZErgodicity

end
