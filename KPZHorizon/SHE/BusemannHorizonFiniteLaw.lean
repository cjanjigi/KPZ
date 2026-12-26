module

public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.SHE.BusemannStaticRatioScaling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter PathLaws.Queues KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- The box estimate in KM `eq:buslim2` gives the guarded unit-temperature
estimate on each compact set of terminal pairs in H `itm:conv`. -/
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
  -- A compact set of terminal pairs lies in one of the KM boxes.
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨R, hR, hratio⟩ := hline C eps hC heps
  refine ⟨R, fun r hr q hq => ?_⟩
  have hbox : q ∈ ratioEndpointBox C := by
    simpa only [ratioEndpointBox, Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, and_assoc] using hbound q hq
  obtain ⟨v, ⟨hrs, hrt, hnum, hden, hv⟩, hclose⟩ :=
    hratio ⟨r, (hr.trans hR.le)⟩ hr q hbox
  -- Stationarity removes the time argument of the datum and the integral is over ℝ.
  refine ⟨v, ⟨hrs, hrt, ?_⟩, hclose⟩
  simp only [AppendixC.positive_finite_integral, integrableOn_univ, setIntegral_univ,
    AppendixC.stationaryDatum, AppendixC.green] at hnum hden hv
  simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using
    And.intro hnum.1 (And.intro hden.1 (And.intro hnum.2 (And.intro hden.2 hv)))

/-- H `thm:SHE_Buse_unique` identifies the exponential tuple, giving the
finite height law in `cor:SHEBuse=KPZH` (KH-E34). This core uses
`horizon_exponential_static_data` from KH-PROVE-LAST-STATIC-DATA,
`horizon_past_ratio_finite_law` from KH-PROVE-LAST-PAST-LAW, and
`static_busemann_limits_provider` from KM-SEAL-STATIC-BUSEMANN-LIMITS. -/
theorem busemann_horizon_finite_height_law_of_deps
    (h_horizon_exponential_static_data :
      ∀ (β : PositiveTemperature) (μ : Measure HorizonPath) (_hμ : is_kpz_horizon_law β μ)
        (k : ℕ) (lam : OrderedDrifts k),
        ∀ᵐ F ∂μ, ∀ i : Fin k,
          (fun x => (⟨Real.exp (β.1 * F.1 (lam.1 i) x), Real.exp_pos _⟩ :
            AppendixC.PositiveReal)) ∈ staticInitialDataClass (β.1 * lam.1 i))
    (h_horizon_past_ratio_finite_law :
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
        (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ),
        ∃ V : ℕ → (Ω × HorizonPath) → Fin k → Fin m → ℝ,
          (∀ n, IdentDistrib (V n)
            (fun F i j => horizonExpProjection β lam.1 F (y j) i) (P.prod μ) μ) ∧
          (∀ᵐ p ∂(P.prod μ), ∀ (n : ℕ) (i : Fin k) (j : Fin m),
            ∃ hr : -((n : ℝ) + 1) < 0,
              let G := sheUnitTemperatureGreen (Z p.1) β.1 β.2
              let num := fun x : ℝ =>
                horizonExpProjection β lam.1 p.2 x i *
                  G ⟨(-((n : ℝ) + 1), x, 0, y j), hr⟩
              let den := fun x : ℝ =>
                horizonExpProjection β lam.1 p.2 x i *
                  G ⟨(-((n : ℝ) + 1), x, 0, 0), hr⟩
              Integrable num ∧ Integrable den ∧
                0 < (∫ x, num x) ∧ 0 < (∫ x, den x) ∧
                V n p i j = (∫ x, num x) / (∫ x, den x)))
    (h_static_busemann_limits_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (_hW : GreensCDRP.IsWhiteNoise P.1 W)
        (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (_hB : is_original_noise_busemann P.1 W Z B),
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          HermiteSobolev.completedMeasure P.1 E = 1 ∧
          ∀ ω ∈ E, ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
            ∃ hlam : lam ∈ equalSignDomain (B ω),
              ∀ g ∈ staticInitialDataClass lam,
                is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ) :
    @IdentDistrib HermiteSobolev.HDual HorizonPath (Fin k → Fin m → ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
      (fun ω i j => B ω (lam.1 i / β.1) .plus
        ((0, 0), (0, β.1 ^ 2 * y j)) / β.1)
      (fun F i j => F.1 (lam.1 i) (y j))
      (HermiteSobolev.completedMeasure P.1) μ := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure μ := hμ.1
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩

  -- The universe-polymorphic past law applies to a measurable lift of the completed space.
  let e : HermiteSobolev.HDual ≃ᵐ ULift.{_} HermiteSobolev.HDual :=
    MeasurableEquiv.ulift.symm
  let Pl := Pc.map e
  have he : MeasurePreserving e Pc Pl := ⟨e.measurable, rfl⟩
  let : IsProbabilityMeasure Pl := inferInstance
  have he' := he.symm e
  obtain ⟨U, hUlaw, hUratio⟩ := h_horizon_past_ratio_finite_law Pl
    (fun h ω => W h (e.symm ω)) (GreensCDRP.isWhiteNoise_comp_measurePreserving he' hWc)
    (Z ∘ e.symm) (GreensCDRP.isNormalizedGreenField_comp_measurePreserving he' hZc)
    β μ hμ k lam m y
  -- Pull the same ratio witnesses and their laws back to the independent product.
  let ep := Prod.map e (id : HorizonPath → HorizonPath)
  let Q := Pc.prod μ
  have hep : MeasurePreserving ep Q (Pl.prod μ) := by
    refine ⟨e.measurable.prodMap measurable_id, ?_⟩
    simpa only [Pl, Measure.map_id] using
      (Measure.map_prod_map Pc μ e.measurable measurable_id).symm
  let V := fun n => U n ∘ ep
  let hexp := fun (F : HorizonPath) (i : Fin k) (j : Fin m) =>
    horizonExpProjection β lam.1 F (y j) i
  have hVlaw (n : ℕ) : IdentDistrib (V n) hexp Q μ := by
    have hH : HasLaw hexp (μ.map hexp) μ := ⟨(hUlaw n).aemeasurable_snd, rfl⟩
    exact (((hUlaw n).symm.hasLaw hH).comp hep.hasLaw).identDistrib hH
  have hVratio := hep.quasiMeasurePreserving.ae hUratio

  -- Intersect the static-data, KM limit, and fixed-slope events on this product.
  obtain ⟨E, hE, hEmass, hstatic⟩ :=
    h_static_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  have hEae : ∀ᵐ ω ∂Pc, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hEmass)
  have hsign : ∀ᵐ ω ∂Pc, ∀ i : Fin k, lam.1 i / β.1 ∈ equalSignDomain (B ω) :=
    ae_all_iff.mpr fun i =>
      original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB (lam.1 i / β.1)
  let bexp := fun (ω : HermiteSobolev.HDual) (i : Fin k) (j : Fin m) =>
    Real.exp (B ω (lam.1 i / β.1) .plus ((0, 0), (0, β.1 ^ 2 * y j)))
  have htendsto : ∀ᵐ p ∂Q, Tendsto (fun n => V n p) atTop (𝓝 (bexp p.1)) := by
    filter_upwards [hVratio, (Measure.quasiMeasurePreserving_fst (μ := Pc) (ν := μ)).ae hEae,
      (Measure.quasiMeasurePreserving_fst (μ := Pc) (ν := μ)).ae hsign,
      (Measure.quasiMeasurePreserving_snd (μ := Pc) (ν := μ)).ae
        (h_horizon_exponential_static_data β μ hμ k lam)] with p hp hpE hpSign hpData
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    -- The static slope divides by β² under dilation, and both signs agree there.
    let f : ℝ → AppendixC.PositiveReal := fun x =>
      ⟨Real.exp (β.1 * p.2.1 (lam.1 i) x), Real.exp_pos _⟩
    have hf : f ∈ staticInitialDataClass (β.1 * lam.1 i) := hpData i
    have hslope : β.1 * lam.1 i / β.1 ^ 2 = lam.1 i / β.1 := by
      field_simp [β.2.ne']
    have hnonexceptional : lam.1 i / β.1 ∉ exceptionalSlopes (B p.1) := by
      rintro ⟨s, x, t, w, hne⟩
      exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, w))) (hpSign i))
    obtain ⟨hd, hlimit⟩ := hstatic p.1 hpE (lam.1 i / β.1) hnonexceptional
    let d : equalSignDomain (B p.1) := ⟨lam.1 i / β.1, hd⟩
    -- The ratio scaling uses `she_static_initial_data_scale_impl` for the dilated datum.
    have hscaled := she_static_ratio_unit_temperature_limit (Z p.1) β.1 β.2
      (unsignedBusemann (B p.1) d) (β.1 * lam.1 i) f hf
      (fun g hg => stationary_line_limit_on_compact (Z p.1) (B p.1) d g
        (hlimit g (hslope ▸ hg)))
    -- Use the scaled estimate at the selected pair of terminal points.
    let q : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, y j))
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨R, hR⟩ := hscaled {q} isCompact_singleton eps heps
    have htime : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    filter_upwards [htime.eventually (eventually_le_atBot R)] with n hn
    obtain ⟨v, ⟨_, _, _, _, _, _, hv⟩, hclose⟩ :=
      hR _ hn q (Set.mem_singleton q)
    obtain ⟨_, _, _, _, _, hV⟩ := hp n i j
    -- Both ratios have the same integrands and the unsigned limit is the plus value.
    have hvalue : v = V n p i j := hv.trans hV.symm
    rw [hvalue] at hclose
    have hsignEq : B p.1 (lam.1 i / β.1) .minus = B p.1 (lam.1 i / β.1) .plus := hd
    simpa only [q, mul_zero, unsignedBusemann, d, hsignEq, bexp, Real.dist_eq] using hclose

  -- The joint laws of the past ratios are constant, and the a.s. limit gives
  -- a second weak limit on the same mesh.
  have hbexp : Measurable bexp := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hb : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (lam.1 i / β.1) .plus) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le _ (le_iSup_of_le _ le_rfl))
    exact Real.continuous_exp.measurable.comp
      ((ContinuousMap.measurable_eval ((0, 0), (0, β.1 ^ 2 * y j))).comp (hb.comp hB.1))
  have hbexpProd : Measurable (bexp ∘ (Prod.fst : _ × HorizonPath → _)) :=
    hbexp.comp measurable_fst
  have hweak := tendstoInDistribution_of_ae_tendsto
    (fun n => (hVlaw n).aemeasurable_fst) hbexpProd.aemeasurable htendsto
  have hconstant : TendstoInDistribution V atTop hexp (fun _ => Q) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun n => (hVlaw 0).trans (hVlaw n).symm) (hVlaw 0)
  have hprodLaw : IdentDistrib (bexp ∘ Prod.fst) hexp Q μ :=
    ⟨hbexpProd.aemeasurable, (hVlaw 0).aemeasurable_snd,
      tendstoInDistribution_unique V hweak hconstant⟩
  -- The first marginal is the original completed KM measure.
  have hfst : MeasurePreserving (Prod.fst : _ × HorizonPath → _) Q Pc :=
    measurePreserving_fst
  have hbexpLaw : IdentDistrib bexp hexp Pc μ := by
    refine ⟨hbexp.aemeasurable, hprodLaw.aemeasurable_snd, ?_⟩
    rw [← hfst.map_eq, Measure.map_map hbexp hfst.measurable]
    exact hprodLaw.map_eq

  -- Apply the coordinatewise logarithm and divide by the positive temperature.
  let height : (Fin k → Fin m → ℝ) → Fin k → Fin m → ℝ :=
    fun a i j => Real.log (a i j) / β.1
  have hheight : Measurable height :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (Real.measurable_log.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))).div_const _
  have hlogB : height ∘ bexp = fun ω i j => B ω (lam.1 i / β.1) .plus
      ((0, 0), (0, β.1 ^ 2 * y j)) / β.1 := by
    funext ω i j
    exact congrArg (· / β.1) (Real.log_exp _)
  have hlogH : height ∘ hexp = fun F i j => F.1 (lam.1 i) (y j) := by
    funext F i j
    change Real.log (Real.exp (β.1 * F.1 (lam.1 i) (y j))) / β.1 = _
    rw [Real.log_exp, mul_div_cancel_left₀ _ β.2.ne']
  simpa only [hlogB, hlogH] using hbexpLaw.comp hheight

end KPZHorizon

end
