module

public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZHorizon.OCY.ScalingReadouts
public import KPZHorizon.Provider.SHE.Green.SheGreenShiftInvariant
public import KPZHorizon.Provider.SHE.Green.SheGreenUnitTemperatureLaw
public import KPZHorizon.Provider.SHE.HorizonInvariant.SheHorizonInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

private theorem measurableSet_she_integrable_pos {k : ℕ}
    (t : ℝ) (ht : 0 < t) (b : ℝ) (i : Fin k) :
    MeasurableSet {q : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × C(ℝ, Fin k → ℝ) |
      Integrable (fun x => q.1 ⟨(0, x, t, b), ht⟩ * q.2 x i) ∧
        0 < ∫ x, q.1 ⟨(0, x, t, b), ht⟩ * q.2 x i} := by
  have hc : Continuous (fun p :
      (C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × C(ℝ, Fin k → ℝ)) × ℝ =>
      p.1.1 ⟨(0, p.2, t, b), ht⟩ * p.1.2 p.2 i) := by
    fun_prop
  have hm := hc.measurable.stronglyMeasurable
  exact (measurableSet_integrable (μ := volume) hm).inter
    (measurableSet_lt measurable_const (hm.integral_prod_right' (ν := volume)).measurable)

private theorem horizon_past_ratio_finite_law_at {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ)
    (t : ℝ) (ht : 0 < t) :
    ∃ V : (Ω × HorizonPath) → Fin k → Fin m → ℝ,
      IdentDistrib V (fun F i j => horizonExpProjection β lam.1 F (y j) i) (P.prod μ) μ ∧
      (∀ᵐ p ∂(P.prod μ), ∀ (i : Fin k) (j : Fin m),
        ∃ hr : -t < 0,
          let G := sheUnitTemperatureGreen (Z p.1) β.1 β.2
          let num := fun x : ℝ => horizonExpProjection β lam.1 p.2 x i *
            G ⟨(-t, x, 0, y j), hr⟩
          let den := fun x : ℝ => horizonExpProjection β lam.1 p.2 x i *
            G ⟨(-t, x, 0, 0), hr⟩
          Integrable num ∧ Integrable den ∧
            0 < (∫ x, num x) ∧ 0 < (∫ x, den x) ∧
            V p i j = (∫ x, num x) / (∫ x, den x)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let R := P.prod μ
  let f := horizonExpProjection β lam.1
  let g := fun ω => GreensCDRP.sheGreen (Z ω) β.1
  let G := fun ω => sheUnitTemperatureGreen (Z ω) β.1 β.2
  have mf : Measurable f := measurable_horizonExpProjection β lam.1
  have mg : Measurable g := ContinuousMap.measurable_iff_eval.mpr fun p =>
    (measurable_she_green_readout Z hZ.1 β.1).comp (f := fun ω : Ω => (p, ω))
      (measurable_const.prodMk measurable_id)
  -- Apply H 4.2 to the lifted noise and the independent horizon coordinate.
  have hsnd : MeasurePreserving Prod.snd R μ := measurePreserving_snd
  obtain ⟨S, _, _, PS, _, hPSmap, U, _, hU, hUlaw⟩ :=
    she_horizon_invariant_provider R β μ hμ Prod.snd measurable_snd hsnd.map_eq
      (fun h p => W h p.1)
      (GreensCDRP.isWhiteNoise_comp_measurePreserving measurePreserving_fst hW)
      (fun p => Z p.1) (GreensCDRP.isNormalizedGreenField_prod_fst μ hZ)
      (indepFun_prod mg measurable_id).symm t ht k lam
  -- Shift the whole Green field by -t, then use the unit-temperature Green law.
  let shift : C(↥GreensCDRP.strictTimeOrderedQuadruples, ↥GreensCDRP.strictTimeOrderedQuadruples) :=
    ⟨fun p => ⟨(p.1.1 + -t, p.1.2.1 + 0, p.1.2.2.1 + -t, p.1.2.2.2 + 0),
      add_lt_add_of_lt_of_le p.2 (le_refl (-t))⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have mshift : Measurable (fun K : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) =>
      K.comp shift) :=
    ContinuousMap.measurable_iff_eval.mpr fun p => ContinuousMap.measurable_eval (shift p)
  let gPast := fun ω => (G ω).comp shift
  have hgreen : IdentDistrib g gPast P P :=
    (she_green_shift_invariant_provider P W hW Z hZ β.1 β.2 (-t) 0).trans
      ((she_green_unit_temperature_law_provider P W hW Z hZ β.1 β.2).comp mshift)
  have mG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    let q : ↥GreensCDRP.strictTimeOrderedQuadruples :=
      ⟨(β.1 ^ 4 * p.1.1, β.1 ^ 2 * p.1.2.1, β.1 ^ 4 * p.1.2.2.1,
        β.1 ^ 2 * p.1.2.2.2), mul_lt_mul_of_pos_left p.2 (pow_pos β.2 4)⟩
    change Measurable (fun ω => β.1 ^ 2 * GreensCDRP.sheGreen (Z ω) 1 q)
    exact measurable_const.mul ((measurable_she_green_readout Z hZ.1 1).comp
      (f := fun ω : Ω => (q, ω)) (measurable_const.prodMk measurable_id))
  -- The unchanged horizon factor makes this a joint law with the same datum.
  have mgPast : Measurable gPast := mshift.comp mG
  let A := fun p : Ω × HorizonPath => (g p.1, f p.2)
  let B := fun p : Ω × HorizonPath => (gPast p.1, f p.2)
  have mA : Measurable A := (mg.comp measurable_fst).prodMk (mf.comp measurable_snd)
  have mB : Measurable B := (mgPast.comp measurable_fst).prodMk (mf.comp measurable_snd)
  have hpair : IdentDistrib (A ∘ (Subtype.val : S → Ω × HorizonPath)) B PS R := by
    refine ⟨(mA.comp measurable_subtype_coe).aemeasurable, mB.aemeasurable, ?_⟩
    rw [← Measure.map_map mA measurable_subtype_coe, hPSmap]
    change (P.prod μ).map (Prod.map g f) = (P.prod μ).map (Prod.map gPast f)
    rw [← Measure.map_prod_map P μ mg mf, ← Measure.map_prod_map P μ mgPast mf, hgreen.map_eq]
  -- Use the accepted normalized boundary readout to identify the finite law.
  let evaluate := fun u : C(ℝ, Fin k → ℝ) => fun i : Fin k => fun j : Fin m => u (y j) i
  have meval : Measurable evaluate := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval (y j))
  let readout := normalizedSheFiniteEvaluation (k := k) t ht y
  have hreadout : readout ∘ A ∘ (Subtype.val : S → Ω × HorizonPath) = evaluate ∘ U := by
    funext p i j
    exact ((normalized_she_boundary_integral_formula _ β t ht _ _ (hU p)).2.2 (y j) i).symm
  have hlaw := hpair.comp (measurable_normalizedSheFiniteEvaluation (k := k) t ht y)
  change IdentDistrib (readout ∘ A ∘ (Subtype.val : S → Ω × HorizonPath))
    (readout ∘ B) PS R at hlaw
  rw [hreadout] at hlaw
  refine ⟨readout ∘ B, hlaw.symm.trans (hUlaw.comp meval), ?_⟩
  -- Transfer the integrability and positive mass of each literal integral.
  have hgood (i : Fin k) (b : ℝ) : ∀ᵐ p ∂ R,
      Integrable (fun x => (B p).1 ⟨(0, x, t, b), ht⟩ * (B p).2 x i) ∧
      0 < ∫ x, (B p).1 ⟨(0, x, t, b), ht⟩ * (B p).2 x i := by
    apply hpair.ae_snd (measurableSet_she_integrable_pos t ht b i)
    apply Filter.Eventually.of_forall
    intro p
    obtain ⟨a, ha, _, _⟩ := hU p
    have hvalue := ha i b
    refine ⟨hvalue.2.2.2.1, ?_⟩
    change 0 < ∫ x, GreensCDRP.greenFunction (Z p.1.1) β.1 0 x t b ht * f p.1.2 x i
    rw [← hvalue.2.2.2.2.2.2]
    exact hvalue.2.2.2.2.1
  have hmesh := ae_all_iff.mpr (fun i : Fin k =>
    ae_all_iff.mpr (fun j : Fin m => hgood i (y j)))
  have hzero := ae_all_iff.mpr (fun i : Fin k => hgood i 0)
  -- Shift (0, t) to (-t, 0) with both spatial endpoints unchanged.
  have hr : -t < 0 := neg_lt_zero.mpr ht
  have hshift (p : Ω × HorizonPath) (x b : ℝ) :
      (B p).1 ⟨(0, x, t, b), ht⟩ = G p.1 ⟨(-t, x, 0, b), hr⟩ := by
    change G p.1 (shift ⟨(0, x, t, b), ht⟩) = _
    apply congrArg (G p.1)
    apply Subtype.ext
    simp only [shift, ContinuousMap.coe_mk, zero_add, add_zero, add_neg_cancel]
  have hintegrand (p : Ω × HorizonPath) (i : Fin k) (x b : ℝ) :
      (B p).1 ⟨(0, x, t, b), ht⟩ * (B p).2 x i =
        f p.2 x i * G p.1 ⟨(-t, x, 0, b), hr⟩ :=
    (congrArg (· * f p.2 x i) (hshift p x b)).trans (mul_comm _ _)
  filter_upwards [hmesh, hzero] with p hp hp₀
  intro i j
  have hnum := hp i j
  have hden := hp₀ i
  simp only [hintegrand] at hnum hden
  refine ⟨hr, hnum.1, hden.1, hnum.2, hden.2, ?_⟩
  change ((∫ x, (B p).1 ⟨(0, x, t, y j), ht⟩ * (B p).2 x i) /
    (∫ x, (B p).1 ⟨(0, x, t, 0), ht⟩ * (B p).2 x i)) = _
  simp only [hintegrand, f, G]

/-- The past Green ratios of independent horizon data have the stationary
exponential law on each finite spatial mesh. This is the time-shift step of H
`thm:SHE_Buse_unique` (KH-E34), using `thm:SHEinvar`, `itm:Zshift` and the
Green part of `Zbeq` (`Zeq`). -/
theorem horizon_past_ratio_finite_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ) :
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
            V n p i j = (∫ x, num x) / (∫ x, den x)) := by
  -- Intersect the full events for all positive integer lags on the same product.
  have ht (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  choose V hlaw hformula using fun (n : ℕ) =>
    horizon_past_ratio_finite_law_at P W hW Z hZ β μ hμ k lam m y ((n : ℝ) + 1) (ht n)
  exact ⟨V, hlaw, ae_all_iff.mpr hformula⟩

end KPZHorizon

end
