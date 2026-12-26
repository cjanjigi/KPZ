module

public import KPZHorizon.SHE.Final.InvariantDensityPullbackAux
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheBusemannDensityTuple
public import KPZHorizon.SHE.BusemannStaticRatioScaling
public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticBusemannLimit
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZHorizon.SHE.StaticInitialDataAdmissibility
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZHorizon.OCY.ScalingReadouts
public import KPZHorizon.Provider.SHE.Green.SheGreenShiftInvariant
public import KPZHorizon.Provider.SHE.Green.SheGreenUnitTemperatureLaw
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimits

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology

namespace KPZHorizon

local notation "FutureDomain" => KPZErgodicity.BrownianFutureGreenDomain 0

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

local instance : LocallyCompactSpace FutureDomain :=
  (show IsClosed {p : ↥GreensCDRP.strictTimeOrderedQuadruples | (0 : ℝ) ≤ p.1.1} from
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

private def futureEndpoints : C(FutureDomain, ↥GreensCDRP.strictTimeOrderedQuadruples) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def pastEndpoints (t : ℝ) : C(FutureDomain, ↥GreensCDRP.strictTimeOrderedQuadruples) :=
  (⟨fun p : ↥GreensCDRP.strictTimeOrderedQuadruples =>
    ⟨(p.1.1 + -t, p.1.2.1 + 0, p.1.2.2.1 + -t, p.1.2.2.2 + 0),
    add_lt_add_of_lt_of_le p.2 (le_refl (-t))⟩, Continuous.subtype_mk (by fun_prop) _⟩ :
    C(↥GreensCDRP.strictTimeOrderedQuadruples, ↥GreensCDRP.strictTimeOrderedQuadruples)).comp futureEndpoints

private theorem pastEndpoints_apply (t x y : ℝ) (ht : 0 < t) :
    pastEndpoints t ⟨⟨(0, x, t, y), ht⟩, le_rfl⟩ =
      ⟨(-t, x, 0, y), neg_lt_zero.mpr ht⟩ := by
  apply Subtype.ext
  simp only [pastEndpoints, futureEndpoints, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    zero_add, add_zero, add_neg_cancel]

private theorem measurable_sheGreen_map (β : ℝ) :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction => GreensCDRP.sheGreen z β) :=
  ContinuousMap.measurable_iff_eval.mpr fun q =>
    (measurable_she_green_readout id measurable_id β).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z => (q, z)))

private theorem measurable_sheUnitTemperatureGreen_map (β : PositiveTemperature) :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction =>
      sheUnitTemperatureGreen z β.1 β.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  let q : ↥GreensCDRP.strictTimeOrderedQuadruples :=
    ⟨(β.1 ^ 4 * p.1.1, β.1 ^ 2 * p.1.2.1, β.1 ^ 4 * p.1.2.2.1,
      β.1 ^ 2 * p.1.2.2.2), mul_lt_mul_of_pos_left p.2 (pow_pos β.2 4)⟩
  exact measurable_const.mul ((ContinuousMap.measurable_eval q).comp (measurable_sheGreen_map 1))

private theorem forward_past_green_product_law
    {Ω Ω₀ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (W₀ : GreensCDRP.SpaceTimeNoise Ω₀) (hW₀ : GreensCDRP.IsWhiteNoise P₀ W₀)
    (Z₀ : GreensCDRP.NormalizedGreenField Ω₀)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P₀ W₀ Z₀)
    (β : PositiveTemperature) (G : Ω → A) (hG : Measurable G)
    (hindep : Indep (MeasurableSpace.comap G inferInstance)
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ) (t : ℝ) :
    IdentDistrib
      (fun ω => (G ω, (GreensCDRP.sheGreen (Z ω) β.1).comp futureEndpoints))
      (fun p : Ω₀ × A =>
        (p.2, (sheUnitTemperatureGreen (Z₀ p.1) β.1 β.2).comp (pastEndpoints t)))
      μ (P₀.prod (μ.map G)) := by
  let H := fun ω => (GreensCDRP.sheGreen (Z ω) β.1).comp futureEndpoints
  let H₀ := fun ω => (sheUnitTemperatureGreen (Z₀ ω) β.1 β.2).comp (pastEndpoints t)
  let r := fun K : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => K.comp futureEndpoints
  let rₜ := fun K : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => K.comp (pastEndpoints t)
  have hr : Measurable r := ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval (futureEndpoints p)
  have hrₜ : Measurable rₜ := ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval (pastEndpoints t p)
  -- Change noise models, translate time, and use the unit-temperature representative.
  have hcross := (normalizedGreenField_identDistrib_of_whiteNoise
    μ P₀ W W₀ hW hW₀ Z Z₀ hZ hZ₀).comp (measurable_sheGreen_map β.1)
  have hshift := (she_green_shift_invariant_provider P₀ W₀ hW₀ Z₀ hZ₀ β.1 β.2 (-t) 0).comp hr
  have hscale := (she_green_unit_temperature_law_provider P₀ W₀ hW₀ Z₀ hZ₀ β.1 β.2).comp hrₜ
  have hgreen : IdentDistrib H H₀ μ P₀ := (hcross.comp hr).trans (hshift.trans hscale)
  have hH := hr.comp ((measurable_sheGreen_map β.1).comp hZ.1)
  have hH₀ : Measurable H₀ := hrₜ.comp ((measurable_sheUnitTemperatureGreen_map β).comp hZ₀.1)
  -- Independence factors the actual joint law, and the reference pair is a product readout.
  have hprod := initial_tuple_future_she_green_product_law μ W hW Z hZ β.1 G hG hindep
  have hf : Measurable (Prod.map H₀ (id : A → A)) := hH₀.prodMap measurable_id
  refine ⟨(hG.prodMk hH).aemeasurable,
    (measurable_snd.prodMk (hH₀.comp measurable_fst)).aemeasurable, ?_⟩
  change μ.map (fun ω => (G ω, H ω)) =
    (P₀.prod (μ.map G)).map (Prod.swap ∘ Prod.map H₀ id)
  calc
    _ = (μ.map G).prod (μ.map H) := hprod
    _ = (μ.map G).prod (P₀.map H₀) := by rw [hgreen.map_eq]
    _ = ((P₀.map H₀).prod (μ.map G)).map Prod.swap :=
      (Measure.measurePreserving_swap (μ := P₀.map H₀) (ν := μ.map G)).map_eq.symm
    _ = _ := by rw [← Measure.map_map measurable_swap hf,
      ← Measure.map_prod_map _ _ hH₀ measurable_id, Measure.map_id]

private theorem continuous_green_integrand {D : Type*} [TopologicalSpace D]
    [LocallyCompactSpace D] {k : ℕ} {q : ℝ → D} (hq : Continuous q) (i : Fin k) :
    Continuous (fun p : (C(ℝ, Fin k → ℝ) × C(D, ℝ)) × ℝ =>
      p.1.1 p.2 i * p.1.2 (q p.2)) := by
  fun_prop

private theorem exists_scaled_past_mass
    (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature)
    (t : Set.Ioi (0 : ℝ)) (f : ℝ → AppendixC.PositiveReal)
    (h : ∃ U : C(Set.Ioi (β.1 ^ 4 * -t.1) × ℝ, ℝ), ∀ p,
      GreensCDRP.she_solution_value z 1 (β.1 ^ 4 * -t.1) p.1.1 p.2 p.1.2
        (fun x => (f (x / β.1 ^ 2) : ℝ)) (U p)) :
    ∃ M : C(ℝ, ℝ), ∀ y : ℝ,
      let g := fun x : ℝ => (f x : ℝ) * sheUnitTemperatureGreen z β.1 β.2
        ⟨(-t.1, x, 0, y), neg_lt_zero.mpr t.2⟩
      Integrable g ∧ 0 < M y ∧ M y = ∫ x, g x := by
  obtain ⟨U, hU⟩ := h
  have ht : β.1 ^ 4 * -t.1 < 0 := mul_neg_of_pos_of_neg (pow_pos β.2 4) (neg_lt_zero.mpr t.2)
  let q : ℝ → Set.Ioi (β.1 ^ 4 * -t.1) × ℝ := fun y => (⟨0, ht⟩, β.1 ^ 2 * y)
  refine ⟨⟨fun y => U (q y), U.continuous.comp (by fun_prop)⟩, fun y => ?_⟩
  -- Spatial change of variables sends both the mass and its guard to the unit model.
  have hscaled := she_static_mass_unit_temperature_scale z β.1 β.2
    (-t.1) 0 y (neg_lt_zero.mpr t.2) f
  have hu := hU (q y)
  have hint := hu.2.2.2.1
  have hvalue := hu.2.2.2.2.2.2
  change Integrable (fun x => GreensCDRP.greenFunction z 1 (β.1 ^ 4 * -t.1) x 0
    (β.1 ^ 2 * y) ht * (f (x / β.1 ^ 2) : ℝ)) at hint
  change U (q y) = ∫ x, GreensCDRP.greenFunction z 1 (β.1 ^ 4 * -t.1) x 0
    (β.1 ^ 2 * y) ht * (f (x / β.1 ^ 2) : ℝ) at hvalue
  have hint' : Integrable (fun x => (f (x / β.1 ^ 2) : ℝ) *
      GreensCDRP.sheGreen z 1 ⟨(β.1 ^ 4 * -t.1, x, 0, β.1 ^ 2 * y), ht⟩) := by
    simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hint
  refine ⟨hscaled.1.mpr (by simpa only [mul_zero] using hint'), hu.2.2.2.2.1, ?_⟩
  rw [hscaled.2 (by simpa only [mul_zero] using hint')]
  simpa only [GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_zero, mul_comm] using hvalue

set_option linter.unusedVariables false in
/-- H `eqn:Buse_invar` and `SHEbusehoriz` give the preceding recovery and
stationarity context. This helper supplies the common product construction
for the backward convergence and forward law comparison in KH-E34, using
`itm:conv`, `itm:SHEBuseP0` and `itm:Zshift` from H `thm:SHE_Buse_unique`.
The backward ratios use one independent copy of the initial tuple at every
time. Assumes `she_scaled_busemann_static_limit` from
KH-PROVE-FINAL-BUSE-TRANSPORT. -/
theorem exists_invariant_density_pullback_of_deps
    (h_she_scaled_busemann_static_limit :
      ∀ (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature)
        (b : SignedCocycle) (lam : ℝ) (hlam : lam / β.1 ^ 2 ∈ equalSignDomain b)
        (hunit : ∀ g ∈ staticInitialDataClass (lam / β.1 ^ 2),
          is_line_busemann_limit z b ⟨lam / β.1 ^ 2, hlam⟩ (AppendixC.stationaryDatum g))
        (f : ℝ → AppendixC.PositiveReal) (hf : f ∈ sheStaticInitialDataClass lam),
          is_she_static_busemann_limit (sheUnitTemperatureGreen z β.1 β.2)
            (sheScaledBusemann β b lam .plus) f)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (G : Ω → C(ℝ, Fin k → ℝ)) (hG : Measurable G)
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      ∃ f ∈ staticInitialDataClass (lam i), ∀ x : ℝ, G ω x i = (f x : ℝ))
    (hindep : Indep (MeasurableSpace.comap G inferInstance)
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W₀ (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W₀ Z₀ B) :
    let isRatio (K : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
        (f : C(ℝ, Fin k → ℝ)) (s t : ℝ) (hst : s < t) (u : C(ℝ, Fin k → ℝ)) :=
      ∀ (y : ℝ) (i : Fin k),
        let num := fun x : ℝ => f x i * K ⟨(s, x, t, y), hst⟩
        let den := fun x : ℝ => f x i * K ⟨(s, x, t, 0), hst⟩
        Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
          u y i = (∫ x, num x) / (∫ x, den x)
    let S := NullMeasurableSpace HermiteSobolev.HDual P.1 × C(ℝ, Fin k → ℝ)
    let P₀ : Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) :=
      HermiteSobolev.completedMeasure P.1
    let Q : Measure S := P₀.prod (μ.map G)
    ∃ V : Set.Ioi (0 : ℝ) → S → C(ℝ, Fin k → ℝ),
      (∀ t, AEMeasurable (V t) Q) ∧
      (∀ᵐ p ∂Q, ∀ t : Set.Ioi (0 : ℝ),
        isRatio (sheUnitTemperatureGreen (Z₀ p.1) β.1 β.2)
          p.2 (-t.1) 0 (neg_lt_zero.mpr t.2) (V t p)) ∧
      (∀ (t : Set.Ioi (0 : ℝ)) (U : Ω → C(ℝ, Fin k → ℝ)),
        AEMeasurable U μ →
        (∀ᵐ ω ∂μ, isRatio (GreensCDRP.sheGreen (Z ω) β.1) (G ω) 0 t.1 t.2 (U ω)) →
          IdentDistrib U (V t) μ Q) ∧
      ∀ᵐ p ∂Q, Tendsto
        (fun n : ℕ => V ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one⟩ p)
        atTop
        (𝓝 (sheBusemannDensityTuple β lam (B p.1))) := by
  classical
  dsimp only
  -- Work on the completed noise space with an independent copy of the whole tuple.
  let P₀ : Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) :=
    HermiteSobolev.completedMeasure P.1
  let ν := μ.map G
  let Q := P₀.prod ν
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure P₀ := ⟨measure_univ (μ := P.1)⟩
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map G))
  have hWc := GreensCDRP.isWhiteNoise_completion hW₀
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ₀
  let K := fun ω : NullMeasurableSpace HermiteSobolev.HDual P.1 =>
    sheUnitTemperatureGreen (Z₀ ω) β.1 β.2
  have hK : Measurable K := (measurable_sheUnitTemperatureGreen_map β).comp hZc.1
  have hdata := (Measure.quasiMeasurePreserving_snd (μ := P₀) (ν := ν)).ae
    (ae_static_initial_tuple_map hG lam hclass)
  have hsol := (Measure.quasiMeasurePreserving_fst (μ := P₀) (ν := ν)).ae
    (GreensCDRP.she_solution_from_data_exists_general P₀ W₀ hWc Z₀ hZc)
  -- On this single event solve the unit-temperature SHE for each backward start time.
  have hmass : ∀ᵐ p ∂Q, ∀ (t : Set.Ioi (0 : ℝ)) (i : Fin k),
      ∃ M : C(ℝ, ℝ), ∀ y : ℝ,
        let g := fun x : ℝ => p.2 x i * K p.1 ⟨(-t.1, x, 0, y), neg_lt_zero.mpr t.2⟩
        Integrable g ∧ 0 < M y ∧ M y = ∫ x, g x := by
    filter_upwards [hdata, hsol] with p hp hs
    intro t i
    obtain ⟨f, hf, heq⟩ := hp i
    have hscaled := she_static_initial_data_scale_impl β (lam i) f hf
    have hU := (hs _ (she_initial_data_of_mem_static_initial_data_class hscaled)
      1 zero_lt_one (β.1 ^ 4 * -t.1)).exists
    simpa only [heq] using exists_scaled_past_mass (Z₀ p.1) β t f hU
  -- Normalize the continuous masses by their positive values at zero.
  let mass (t : Set.Ioi (0 : ℝ)) (p : _ × C(ℝ, Fin k → ℝ)) (i : Fin k) (M : C(ℝ, ℝ)) :=
    ∀ y : ℝ, let g := fun x : ℝ => p.2 x i * K p.1 ⟨(-t.1, x, 0, y), neg_lt_zero.mpr t.2⟩
      Integrable g ∧ 0 < M y ∧ M y = ∫ x, g x
  let A (t : Set.Ioi (0 : ℝ)) (p : _ × C(ℝ, Fin k → ℝ)) (i : Fin k) : C(ℝ, ℝ) :=
    if h : ∃ M, mass t p i M then Classical.choose h else 0
  let V (t : Set.Ioi (0 : ℝ)) (p : _ × C(ℝ, Fin k → ℝ)) : C(ℝ, Fin k → ℝ) :=
    ⟨fun y i => A t p i y / A t p i 0, continuous_pi fun i =>
      (A t p i).continuous.div_const _⟩
  have hA : ∀ᵐ p ∂Q, ∀ t i, mass t p i (A t p i) := by
    filter_upwards [hmass] with p hp
    intro t i
    have hi : ∃ M, mass t p i M := hp t i
    simpa only [A, dite_eq_left hi] using Classical.choose_spec hi
  have hV : ∀ᵐ p ∂Q, ∀ (t : Set.Ioi (0 : ℝ)) (y : ℝ) (i : Fin k),
      let num := fun x : ℝ => p.2 x i * K p.1 ⟨(-t.1, x, 0, y), neg_lt_zero.mpr t.2⟩
      let den := fun x : ℝ => p.2 x i * K p.1 ⟨(-t.1, x, 0, 0), neg_lt_zero.mpr t.2⟩
      Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
        V t p y i = (∫ x, num x) / (∫ x, den x) := by
    filter_upwards [hA] with p hp
    intro t y i
    obtain ⟨hnum, hnumpos, hnum_eq⟩ := hp t i y
    obtain ⟨hden, hdenpos, hden_eq⟩ := hp t i 0
    exact ⟨hnum, hden, hnum_eq ▸ hnumpos, hden_eq ▸ hdenpos,
      congrArg₂ (· / ·) hnum_eq hden_eq⟩
  -- At each lag, the integral formula makes the continuous path a.e. measurable.
  have hVm (t : Set.Ioi (0 : ℝ)) : AEMeasurable (V t) Q := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro y
    apply aemeasurable_pi_iff.mpr
    intro i
    have hm (b : ℝ) : StronglyMeasurable
        (fun p : ((NullMeasurableSpace HermiteSobolev.HDual P.1) × C(ℝ, Fin k → ℝ)) × ℝ =>
          p.1.2 p.2 i * K p.1.1 ⟨(-t.1, p.2, 0, b), neg_lt_zero.mpr t.2⟩) := by
      have h := continuous_green_integrand
        (q := fun x => (⟨(-t.1, x, 0, b), neg_lt_zero.mpr t.2⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples))
        (by fun_prop) i
      exact (h.measurable.comp
        ((measurable_snd.prodMk (hK.comp measurable_fst)).prodMap measurable_id)).stronglyMeasurable
    refine (((hm y).integral_prod_right' (ν := volume)).measurable.div
      ((hm 0).integral_prod_right' (ν := volume)).measurable).aemeasurable.congr ?_
    exact hV.mono fun p hp => (hp t y i).2.2.2.2.symm
  refine ⟨V, hVm, hV, ?_, ?_⟩
  · intro t U hU hratio
    -- Identify each finite evaluation law by applying the same integral formula to both pairs.
    apply PathLaws.identDistrib_continuous_of_fin_eval hU (hVm t)
    intro n y
    let q (x b : ℝ) : FutureDomain := ⟨⟨(0, x, t.1, b), t.2⟩, le_rfl⟩
    let integrand (p : C(ℝ, Fin k → ℝ) × C(FutureDomain, ℝ)) (b : ℝ) (i : Fin k) (x : ℝ) :=
      p.1 x i * p.2 (q x b)
    have hm (b : ℝ) (i : Fin k) : StronglyMeasurable
        (fun p : (C(ℝ, Fin k → ℝ) × C(FutureDomain, ℝ)) × ℝ => integrand p.1 b i p.2) := by
      have hc := continuous_green_integrand (q := fun x => q x b) (by dsimp [q]; fun_prop) i
      exact hc.measurable.stronglyMeasurable
    let readout := fun p j (i : Fin k) =>
      let num := integrand p (y j) i
      let den := integrand p 0 i
      if Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x then
        (∫ x, num x) / (∫ x, den x)
      else 0
    have hreadout : Measurable readout := by
      refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
      have hnum := ((hm (y j) i).integral_prod_right' (ν := volume)).measurable
      have hden := ((hm 0 i).integral_prod_right' (ν := volume)).measurable
      exact (hnum.div hden).ite
        ((measurableSet_integrable (μ := volume) (hm (y j) i)).inter
          ((measurableSet_integrable (μ := volume) (hm 0 i)).inter
            ((measurableSet_lt measurable_const hnum).inter
              (measurableSet_lt measurable_const hden)))) measurable_const
    have hlaw := (forward_past_green_product_law μ W hW Z hZ P₀ W₀ hWc Z₀ hZc
      β G hG hindep t.1).comp hreadout
    refine (IdentDistrib.of_ae_eq hlaw.aemeasurable_fst (hratio.mono fun ω hω => ?_)).symm.trans
      (hlaw.trans (IdentDistrib.of_ae_eq hlaw.aemeasurable_snd (hV.mono fun p hp => ?_)))
    · funext j i
      obtain ⟨hnum, hden, hnumpos, hdenpos, hval⟩ := hω (y j) i
      simp only [Function.comp_apply, readout, integrand, ContinuousMap.comp_apply,
        futureEndpoints, ContinuousMap.coe_mk, q]
      rw [ite_eq_left ⟨hnum, hden, hnumpos, hdenpos⟩]
      exact hval.symm
    · funext j i
      have hq (x b : ℝ) : pastEndpoints t.1 (q x b) =
          ⟨(-t.1, x, 0, b), neg_lt_zero.mpr t.2⟩ := pastEndpoints_apply t.1 x b t.2
      obtain ⟨hnum, hden, hnumpos, hdenpos, hval⟩ := hp t (y j) i
      simp only [Function.comp_apply, readout, integrand, ContinuousMap.comp_apply, hq]
      rw [ite_eq_left ⟨hnum, hden, hnumpos, hdenpos⟩]
      exact hval.symm
  · -- Intersect the full-class static limit and the fixed-direction sign events.
    obtain ⟨E, hEm, hEone, hstatic⟩ := static_busemann_limits_provider ι P W₀ hW₀
      hrecall Z₀ hZ₀ B hB
    have hE : ∀ᵐ ω ∂P₀, ω ∈ E := ae_iff.mpr ((prob_compl_eq_zero_iff (μ := P₀) hEm).mpr hEone)
    have hsign : ∀ᵐ ω ∂P₀, ∀ i : Fin k, lam i / β.1 ^ 2 ∈ equalSignDomain (B ω) :=
      ae_all_iff.mpr fun i =>
        original_noise_busemann_fixed_slope_sign_eq ι P W₀ hW₀ hrecall Z₀ hZ₀ B hB
          (lam i / β.1 ^ 2)
    have hfst := Measure.quasiMeasurePreserving_fst (μ := P₀) (ν := ν)
    filter_upwards [hV, hdata, hfst.ae hE, hfst.ae hsign] with p hp hpd hpE hpSign
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K₀ hK₀
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eps heps
    -- Compact-uniform estimates for the finitely many coordinates share a time threshold.
    have htime : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hcoord (i : Fin k) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K₀,
        dist (V ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one⟩ p y i)
          (sheBusemannDensityTuple β lam (B p.1) y i) < eps := by
      obtain ⟨f, hf, hf_eq⟩ := hpd i
      have hnonexceptional : lam i / β.1 ^ 2 ∉ exceptionalSlopes (B p.1) := by
        rintro ⟨s, x, t, y, hne⟩
        exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) (hpSign i))
      obtain ⟨hd, hlimit⟩ := hstatic p.1 hpE (lam i / β.1 ^ 2) hnonexceptional
      have hscaled := h_she_scaled_busemann_static_limit (Z₀ p.1) β (B p.1)
        (lam i) hd hlimit f hf
      let q (y : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, y))
      obtain ⟨R, hR⟩ := hscaled (q '' K₀) (hK₀.image (by fun_prop)) eps heps
      filter_upwards [htime.eventually (eventually_le_atBot R)] with n hn
      intro y hy
      obtain ⟨v, ⟨_, _, _, _, _, _, hv⟩, hclose⟩ := hR _ hn (q y) ⟨y, hy, rfl⟩
      have hvalue := (hp ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one⟩
        y i).2.2.2.2
      simp only [hf_eq] at hvalue
      rw [hv.trans hvalue.symm] at hclose
      simpa only [q, Real.dist_eq, sheBusemannDensityTuple,
        sheScaledBusemann, ContinuousMap.coe_mk, mul_zero] using hclose
    filter_upwards [eventually_all.mpr hcoord] with n hn
    intro y hy
    refine (dist_pi_lt_iff heps).mpr fun i => ?_
    rw [dist_comm]
    exact hn i y hy

end KPZHorizon

end
