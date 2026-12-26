module

public import KPZHorizon.SHE.BusemannStaticRatioScaling
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticBusemannLimit
public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.SHE.Final.BusemannPropertyScalingAux
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimitFixedSlope
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.StrictEdges.BusemannStrictEdges
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimits
public import KPZHorizon.HorizonJumps.BusemannExceptionalEvent
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftJointLaw
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannReflectionJointLaw
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannSpatialProfile
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEdgeSlopes

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity KPZErgodicity.AppendixC PathLaws.Queues
open scoped Topology

namespace KPZHorizon

-- The unit estimate in KM `eq:buslim2` is stated on boxes of terminal pairs.
private theorem stationary_line_limit_on_compact
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (d : equalSignDomain b) (g : ℝ → AppendixC.PositiveReal)
    (hline : is_line_busemann_limit z b d (AppendixC.stationaryDatum g)) :
    ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K → ∀ eps : ℝ, 0 < eps →
      ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ∀ q ∈ K, ∃ v : ℝ,
        (∃ (hrs : r < q.1.1) (hrt : r < q.2.1),
          let num := fun x => (g x : ℝ) *
            GreensCDRP.sheGreen z 1 ⟨(r,x,q.2.1,q.2.2), hrt⟩
          let den := fun x => (g x : ℝ) *
            GreensCDRP.sheGreen z 1 ⟨(r,x,q.1.1,q.1.2), hrs⟩
          Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
            v = (∫ x, num x) / (∫ x, den x)) ∧
        |v - Real.exp (unsignedBusemann b d q)| < eps := by
  intro K hK eps heps
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨R, hR, hratio⟩ := hline C eps hC heps
  refine ⟨R, fun r hr q hq => ?_⟩
  have hbox : q ∈ ratioEndpointBox C := by
    simpa only [ratioEndpointBox, Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, and_assoc] using hbound q hq
  obtain ⟨v, ⟨hrs, hrt, hnum, hden, hv⟩, hclose⟩ :=
    hratio ⟨r, hr.trans hR.le⟩ hr q hbox
  -- The stationary datum drops the time argument and integrates over all of ℝ.
  refine ⟨v, ⟨hrs, hrt, ?_⟩, hclose⟩
  simp only [AppendixC.positive_finite_integral, integrableOn_univ, setIntegral_univ,
    AppendixC.stationaryDatum, AppendixC.green] at hnum hden hv
  simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using
    And.intro hnum.1 (And.intro hden.1 (And.intro hnum.2 (And.intro hden.2 hv)))

/-- H `itm:conv` and KH-E31 and KH-E33. The guarded static limit in
`static_busemann_limits` rescales by `she_static_ratio_unit_temperature_limit`. -/
theorem she_scaled_busemann_static_limit
    (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature)
    (b : SignedCocycle) (lam : ℝ) (hlam : lam / β.1 ^ 2 ∈ equalSignDomain b)
    (hunit : ∀ g ∈ staticInitialDataClass (lam / β.1 ^ 2),
      is_line_busemann_limit z b ⟨lam / β.1 ^ 2, hlam⟩ (AppendixC.stationaryDatum g))
    (f : ℝ → AppendixC.PositiveReal) (hf : f ∈ sheStaticInitialDataClass lam) :
    is_she_static_busemann_limit (sheUnitTemperatureGreen z β.1 β.2)
      (sheScaledBusemann β b lam .plus) f := by
  have hratio := she_static_ratio_unit_temperature_limit z β.1 β.2
    (unsignedBusemann b ⟨lam / β.1 ^ 2, hlam⟩) lam f hf
    (fun g hg K' hK' eps' heps' => by
      exact stationary_line_limit_on_compact z b ⟨lam / β.1 ^ 2, hlam⟩ g
        (hunit g hg) K' hK' eps' heps')
  -- The ratio theorem supplies the guarded integrals and scaled endpoint value.
  intro K hK eps heps
  obtain ⟨R, hR⟩ := hratio K hK eps heps
  refine ⟨R, fun r hr q hq => ?_⟩
  obtain ⟨v, hv, hclose⟩ := hR r hr q hq
  refine ⟨v, hv, ?_⟩
  have hsign : b (lam / β.1 ^ 2) .minus = b (lam / β.1 ^ 2) .plus := hlam
  simpa only [unsignedBusemann, sheScaledBusemann, ContinuousMap.coe_mk,
    Function.comp_apply, hsign] using hclose

/-- H `eqn:buselim`, `fixed_not` and `Zbeq` (KH-E3): the fixed-direction conclusion follows from
`point_busemann_limit_fixed_slope_provider` under positive dilation. -/
private theorem she_scaled_busemann_fixed_slope
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (β : PositiveTemperature) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      sheScaledBusemann β (B ω) lam .minus = sheScaledBusemann β (B ω) lam .plus ∧
      is_she_point_busemann_limit (sheUnitTemperatureGreen (Z ω) β.1 β.2)
        (sheScaledBusemann β (B ω) lam .plus) lam := by
  obtain ⟨E, hEm, hEone, hpoint⟩ :=
    point_busemann_limit_fixed_slope_provider ι P W hW hrecall Z hZ B hB (lam / β.1 ^ 2)
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hE : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  filter_upwards [hE] with ω hω
  obtain ⟨hlam, hp⟩ := hpoint ω hω
  constructor
  · ext q
    exact congrArg (fun f : ContinuousCocycle => f
      ((β.1 ^ 4 * q.1.1, β.1 ^ 2 * q.1.2),
       (β.1 ^ 4 * q.2.1, β.1 ^ 2 * q.2.2))) hlam
  · exact she_scaled_point_limit (Z ω) β (B ω) lam hlam hp

-- H `itm:SHEBusemont`: the dilated endpoints range over the entire plane.
private theorem mem_exceptionalSlopes_sheScaledBusemann
    (β : PositiveTemperature) (b : SignedCocycle) (lam : ℝ) :
    lam ∈ exceptionalSlopes (sheScaledBusemann β b) ↔
      lam / β.1 ^ 2 ∈ exceptionalSlopes b := by
  have ha : 0 < β.1 ^ 2 := pow_pos β.2 2
  have hc : 0 < β.1 ^ 4 := pow_pos β.2 4
  constructor
  · rintro ⟨s, x, t, y, hne⟩
    exact ⟨β.1 ^ 4 * s, β.1 ^ 2 * x, β.1 ^ 4 * t, β.1 ^ 2 * y, hne⟩
  · rintro ⟨s, x, t, y, hne⟩
    refine ⟨s / β.1 ^ 4, x / β.1 ^ 2, t / β.1 ^ 4, y / β.1 ^ 2, ?_⟩
    dsimp only [sheScaledBusemann, ContinuousMap.coe_mk]
    rwa [mul_div_cancel₀ s hc.ne', mul_div_cancel₀ x ha.ne',
      mul_div_cancel₀ t hc.ne', mul_div_cancel₀ y ha.ne']

/-- H `eqn:buselim`, `Zbeq` and `thm:SHEbuse`. Transport the
fixed-direction and common events of `point_busemann_limit_fixed_slope`,
`point_busemann_limits`, `busemann_strict_edges`,
`original_busemann_properties` and `static_busemann_limits`. -/
theorem she_scaled_busemann_events
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) :
    let b := fun ω => sheScaledBusemann β (B ω)
    let G := fun ω => sheUnitTemperatureGreen (Z ω) β.1 β.2
    (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      b ω lam .minus = b ω lam .plus ∧ is_she_point_busemann_limit (G ω) (b ω lam .plus) lam) ∧
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
    (∀ lam : ℝ, lam ∉ exceptionalSlopes (b ω) →
      is_she_point_busemann_limit (G ω)
        (b ω lam .plus) lam) ∧
    (∀ (lam : ℝ) (sig : BusemannSign),
      Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => b ω lam sig q)) ∧
    ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
      b ω alpha .minus ((t,x),(t,y)) ≤ b ω alpha .plus ((t,x),(t,y)) ∧
      b ω alpha .plus ((t,x),(t,y)) < b ω lam .minus ((t,x),(t,y)) ∧
      b ω lam .minus ((t,x),(t,y)) ≤ b ω lam .plus ((t,x),(t,y))) ∧
     (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (b ω) →
      b ω lam .minus ((t,x),(t,y)) < b ω lam .plus ((t,x),(t,y))) ∧
     ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (b ω) = exceptionalEdgeSlopes (b ω) a) ∧
    (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
      b ω lam sig ((r,x),(s,y)) + b ω lam sig ((s,y),(t,z)) =
        b ω lam sig ((r,x),(t,z))) ∧
    (∀ (s x t y lam : ℝ) (sig : BusemannSign),
      Tendsto (fun alpha : ℝ => b ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
        (𝓝 (b ω lam .minus ((s,x),(t,y)))) ∧
      Tendsto (fun alpha : ℝ => b ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
        (𝓝 (b ω lam .plus ((s,x),(t,y))))) ∧
    (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
      let g := sheBusemannRecoveryIntegrand (G ω)
        (b ω lam sig) s x r t y hrt
      Integrable g ∧ Real.exp (b ω lam sig ((s,x),(t,y))) = ∫ z, g z) ∧
    ∀ lam : ℝ, lam ∉ exceptionalSlopes (b ω) →
      ∀ f ∈ sheStaticInitialDataClass lam,
        is_she_static_busemann_limit (G ω)
          (b ω lam .plus) f := by
  refine ⟨she_scaled_busemann_fixed_slope ι P W hW hrecall Z hZ B hB β, ?_⟩
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Intersect the four unit-temperature events before choosing any directions or profiles.
  obtain ⟨Epoint, hEpointm, hEpoint, hpoint⟩ :=
    point_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Eedge, hEedgem, hEedge, hedge⟩ :=
    busemann_strict_edges_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Eprop, hEpropm, hEprop, hprop⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  obtain ⟨Estatic, hEstaticm, hEstatic, hstatic⟩ :=
    static_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  filter_upwards [(mem_ae_iff_prob_eq_one hEpointm).2 hEpoint,
    (mem_ae_iff_prob_eq_one hEedgem).2 hEedge, (mem_ae_iff_prob_eq_one hEpropm).2 hEprop,
    (mem_ae_iff_prob_eq_one hEstaticm).2 hEstatic] with ω hp he hb hs
  obtain ⟨hjump, hstrict⟩ := hedge ω he
  obtain ⟨_, horder, hadd, hlim, hrec⟩ := hprop ω hb
  have ha : 0 < β.1 ^ 2 := pow_pos β.2 2
  have hnonexceptional (lam : ℝ) (hlam : lam ∉ exceptionalSlopes (sheScaledBusemann β (B ω))) :
      lam / β.1 ^ 2 ∉ exceptionalSlopes (B ω) :=
    fun h => hlam ((mem_exceptionalSlopes_sheScaledBusemann β (B ω) lam).2 h)
  -- The rescaled cocycles are continuous by construction (`itm:SHEBusecont`).
  have hcontinuous (lam : ℝ) (sig : BusemannSign) := (sheScaledBusemann β (B ω) lam sig).continuous
  refine ⟨?_, hcontinuous, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- Point limits at nonexceptional directions use the common cone-limit event.
    intro lam hlam
    obtain ⟨hequal, hlimit⟩ := (hpoint ω hp).2 _ (hnonexceptional lam hlam)
    exact she_scaled_point_limit (Z ω) β (B ω) lam hequal hlimit
  · -- Positive scaling preserves the strict middle inequality and the two weak ones.
    intro t x y alpha lam hxy hal
    have hxy' := mul_lt_mul_of_pos_left hxy ha
    have hal' := (div_lt_div_iff_of_pos_right ha).2 hal
    have hweak := horder (β.1 ^ 4 * t) _ _ _ _ hxy' hal'
    exact ⟨hweak.1, hstrict (β.1 ^ 4 * t) _ _ _ _ hxy' hal', hweak.2.2.1⟩
  · -- On an exceptional direction, strict-edge separation makes the weak jump strict.
    intro t x y lam hxy hlam
    have hxy' := mul_lt_mul_of_pos_left hxy ha
    have hle := (horder (β.1 ^ 4 * t) _ _ (lam / β.1 ^ 2) (lam / β.1 ^ 2 + 1)
      hxy' (lt_add_of_pos_right _ zero_lt_one)).1
    have hne := hjump _ ((mem_exceptionalSlopes_sheScaledBusemann β (B ω) lam).1 hlam)
      (β.1 ^ 4 * t) _ _ hxy'.ne
    exact lt_of_le_of_ne hle hne
  · -- Every nonzero edge stays nonzero, even when it points to a negative endpoint.
    intro a
    ext lam
    constructor
    · intro hlam
      have hne : β.1 ^ 2 * (0 : ℝ) ≠ β.1 ^ 2 * a.1 := fun hh =>
        a.2 (mul_right_injective₀ ha.ne' hh).symm
      exact hjump _ ((mem_exceptionalSlopes_sheScaledBusemann β (B ω) lam).1 hlam) _ _ _ hne
    · intro hlam
      exact ⟨0, 0, 0, a.1, hlam⟩
  · -- The shared intermediate endpoint undergoes the same dilation in both summands.
    intro r x s y t z lam sig
    exact hadd (lam / β.1 ^ 2) sig (β.1 ^ 4 * r) (β.1 ^ 2 * x)
      (β.1 ^ 4 * s) (β.1 ^ 2 * y) (β.1 ^ 4 * t) (β.1 ^ 2 * z)
  · -- Dividing by a positive number takes each punctured side to the same side.
    intro s x t y lam sig
    have hcont : Continuous (fun alpha : ℝ => alpha / β.1 ^ 2) := continuous_id.div_const _
    have hleft : Tendsto (fun alpha : ℝ => alpha / β.1 ^ 2) (𝓝[<] lam)
        (𝓝[<] (lam / β.1 ^ 2)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (fun _ h => (div_lt_div_iff_of_pos_right ha).2 h)⟩
    have hright : Tendsto (fun alpha : ℝ => alpha / β.1 ^ 2) (𝓝[>] lam)
        (𝓝[>] (lam / β.1 ^ 2)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (fun _ h => (div_lt_div_iff_of_pos_right ha).2 h)⟩
    have hunit := hlim (β.1 ^ 4 * s) (β.1 ^ 2 * x) (β.1 ^ 4 * t) (β.1 ^ 2 * y)
      (lam / β.1 ^ 2) sig
    exact ⟨hunit.1.comp hleft, hunit.2.comp hright⟩
  · -- Spatial substitution carries both the recovery integral and its integrability.
    intro t r s x y lam sig hrt
    have hunit := hrec (β.1 ^ 4 * r) (β.1 ^ 4 * t) (β.1 ^ 4 * s) (β.1 ^ 2 * x)
      (β.1 ^ 2 * y) (lam / β.1 ^ 2) sig (mul_lt_mul_of_pos_left hrt (pow_pos β.2 4))
    exact she_scaled_busemann_recovery (Z ω) β (B ω) s x r t y lam sig hrt
      ⟨hunit.1, hunit.2.2⟩
  · -- Apply the full-class static limit on the same event as the point and path clauses.
    intro lam hlam f hf
    obtain ⟨hequal, hlimit⟩ := hstatic ω hs _ (hnonexceptional lam hlam)
    exact she_scaled_busemann_static_limit (Z ω) β (B ω) lam hequal hlimit f hf

-- The signed field sigma-algebra is generated by the continuous cocycle coordinates.
private theorem measurable_sheScaledBusemann (β : PositiveTemperature) :
    @Measurable _ _ signedCocycleSigma signedCocycleSigma (sheScaledBusemann β) := by
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  apply Measurable.of_comap_le
  simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
  refine iSup_le fun lam => iSup_le fun sig => ?_
  have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b (lam / β.1 ^ 2) sig) :=
    Measurable.of_comap_le (le_iSup_of_le (lam / β.1 ^ 2) (le_iSup_of_le sig le_rfl))
  let D : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((β.1 ^ 4 * q.1.1, β.1 ^ 2 * q.1.2), (β.1 ^ 4 * q.2.1, β.1 ^ 2 * q.2.2)),
      by fun_prop⟩
  rw [MeasurableSpace.comap_comp]
  exact ((ContinuousMap.continuous_precomp D).measurable.comp hev).comap_le

-- H `itm:BuseBM`: read the pinned profile from the unit spatial-increment law.
private theorem unit_busemann_spatial_profile_brownian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : Ω → SignedCocycle)
    (t lam : ℝ) (BM : Measure C(ℝ, ℝ))
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0)
    (hunit : IdentDistrib (fun ω => signedSpatialIncrements (B ω) lam .plus t)
      (fun f => brownianSpatialIncrements f lam) μ BM) :
    PathLaws.is_two_sided_brownian_with_drift
      (fun ω => sheBusemannSpatialProfile (B ω) t lam) μ 1 lam := by
  let Q : C(ℝ, ℝ × ℝ) := ⟨fun y => (0, y), by fun_prop⟩
  have hprofile : IdentDistrib (fun ω => sheBusemannSpatialProfile (B ω) t lam)
      (fun f => (brownianSpatialIncrements f lam).comp Q) μ BM :=
    hunit.comp (ContinuousMap.continuous_precomp Q).measurable
  have hzero := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider
    BM (fun f => f) 1 0 hBM).2
  have hpin : (fun f => (brownianSpatialIncrements f lam).comp Q) =ᵐ[BM]
      (fun f => PathLaws.affineBrownianPath 1 lam f) := by
    filter_upwards [hzero] with f hf
    ext y
    change f y - f 0 + lam * (y - 0) = 1 * f y + lam * y
    rw [hf, sub_zero, sub_zero, one_mul]
  have hstd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun f => f)).2 hBM
  have hdrift := PathLaws.is_two_sided_brownian_with_drift_affine_provider
    BM (fun f => f) hstd 1 lam one_ne_zero
  have hlaw := hprofile.trans (IdentDistrib.of_ae_eq hprofile.aemeasurable_snd hpin)
  exact PathLaws.brownian_drift_of_identDistrib (by simpa only [one_pow] using hdrift) hlaw.symm

/-- H `itm:BuseBM`, `itm:SHEbuseshift`, `itm:SHEBusereflect` and `itm:SHEBusedichot`
follow by scaling the laws of `original_busemann_properties_provider`,
`busemann_shift_joint_law_provider` and `busemann_reflection_joint_law_provider`,
and the dichotomy in `busemann_exceptional_empty_or_countable_dense_ae`. -/
theorem she_scaled_busemann_laws
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) :
    let b := fun ω => sheScaledBusemann β (B ω)
    let p := HermiteSobolev.completedMeasure P.1
    (∀ t lam : ℝ,
      @PathLaws.is_two_sided_brownian_with_drift _ (HermiteSobolev.completedSigma P.1)
        (fun ω => sheBusemannSpatialProfile (b ω) t lam) p (β.1 ^ 2) lam) ∧
    (∀ r z : ℝ,
      @IdentDistrib _ _ SignedCocycle
        (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
        signedCocycleSigma b (fun ω => signedCocycleShift r z (b ω)) p p) ∧
    (@IdentDistrib _ _ SignedCocycle
      (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
      signedCocycleSigma b (fun ω => signedCocycleReflection (b ω)) p p) ∧
    ((∀ᵐ ω ∂p, exceptionalSlopes (b ω) = ∅) ∨
      ∀ᵐ ω ∂p, (exceptionalSlopes (b ω)).Countable ∧ Dense (exceptionalSlopes (b ω))) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  have ha : 0 < β.1 ^ 2 := pow_pos β.2 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Scale the unit Brownian profile by the spatial factor, with amplitude one.
    intro t lam
    obtain ⟨BM, ⟨_, hBM⟩, _⟩ :=
      PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one
    have hinc := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.1
      (β.1 ^ 4 * t) (lam / β.1 ^ 2) .plus BM hBM
    have hunit := unit_busemann_spatial_profile_brownian _ B _ _ BM hBM hinc
    have hscaled := PathLaws.is_two_sided_brownian_with_drift_rescale_provider
      (HermiteSobolev.completedMeasure P.1) _ 1 (lam / β.1 ^ 2) hunit
      (β.1 ^ 2) 1 ha.ne' one_ne_zero
    have hprofile (ω : HermiteSobolev.HDual) :
        PathLaws.rescaleBrownianPath (β.1 ^ 2) 1
          (sheBusemannSpatialProfile (B ω) (β.1 ^ 4 * t) (lam / β.1 ^ 2)) =
        sheBusemannSpatialProfile (sheScaledBusemann β (B ω)) t lam := by
      ext y
      change 1 * B ω (lam / β.1 ^ 2) .plus ((β.1 ^ 4 * t, 0), (β.1 ^ 4 * t, β.1 ^ 2 * y)) =
        B ω (lam / β.1 ^ 2) .plus ((β.1 ^ 4 * t, β.1 ^ 2 * 0), (β.1 ^ 4 * t, β.1 ^ 2 * y))
      rw [one_mul, mul_zero]
    simpa only [one_pow, one_mul, mul_one, abs_of_pos ha, mul_div_cancel₀ lam ha.ne', hprofile]
      using hscaled
  · -- Push the joint law through scaling. A shift scales in both time and space.
    intro r z
    have hshift := busemann_shift_joint_law_provider ι P W hW hrecall Z hZ B hB
      (β.1 ^ 4 * r) (β.1 ^ 2 * z)
    have heq (c : SignedCocycle) :
        sheScaledBusemann β (signedCocycleShift (β.1 ^ 4 * r) (β.1 ^ 2 * z) c) =
          signedCocycleShift r z (sheScaledBusemann β c) := by
      funext lam sig
      ext q
      simp only [sheScaledBusemann, signedCocycleShift, ContinuousMap.coe_mk, mul_add]
    simpa only [Function.comp_def, heq] using
      (hshift.comp (measurable_sheScaledBusemann β)).symm
  · -- Reflection commutes with the dilation of positions and slopes and still swaps signs.
    have hreflect := busemann_reflection_joint_law_provider ι P W hW hrecall Z hZ B hB
    have heq (c : SignedCocycle) :
        sheScaledBusemann β (signedCocycleReflection c) =
          signedCocycleReflection (sheScaledBusemann β c) := by
      funext lam sig
      ext q
      simp only [sheScaledBusemann, signedCocycleReflection, ContinuousMap.coe_mk, neg_div, mul_neg]
    simpa only [Function.comp_def, heq] using
      (hreflect.comp (measurable_sheScaledBusemann β)).symm
  · -- The exceptional set is the image by a homeomorphism of the slope line.
    let D := Homeomorph.mulLeft₀ (β.1 ^ 2) ha.ne'
    have himage (ω : HermiteSobolev.HDual) :
        exceptionalSlopes (sheScaledBusemann β (B ω)) = D '' exceptionalSlopes (B ω) := by
      ext lam
      rw [mem_exceptionalSlopes_sheScaledBusemann]
      constructor
      · intro hlam
        exact ⟨lam / β.1 ^ 2, hlam, mul_div_cancel₀ lam ha.ne'⟩
      · rintro ⟨mu, hmu, hmul⟩
        change β.1 ^ 2 * mu = lam at hmul
        rwa [← hmul, mul_div_cancel_left₀ mu ha.ne']
    obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
    let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
    obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι U
    let R : HermiteSobolev.TestActions ι U := ⟨r, hr⟩
    rcases busemann_exceptional_empty_or_countable_dense_ae ι U R P W hW hrecall Z hZ B hB
      with hempty | hcd
    · left
      filter_upwards [hempty] with ω hω
      rw [himage ω, hω, Set.image_empty]
    · right
      filter_upwards [hcd] with ω hω
      rw [himage ω]
      exact ⟨hω.1.image D, D.isDenseEmbedding.dense_image.mpr hω.2⟩

end KPZHorizon

end
