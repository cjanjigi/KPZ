module

public import PathLaws.LastPassage.BrownianOrderedBridgeWeakPinTwoTimeDensity
public import PathLaws.LastPassage.BrownianOrderedBridgeCentralMixture
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Order.CompletePartialOrder

/-! Weak-pin interior order in the setting of Dauvergne–Virág §2 and Definition 2.2.
The central-mixture and Portmanteau argument is supplied by this formalization. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws

/-- L¹ distance controls bounded tests of nonnegative densities, by
`integral_withDensity_eq_integral_toReal_smul` and `abs_integral_le_integral_abs`. -/
theorem abs_integral_withDensity_sub_le_l1 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p q g : α → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hg : Measurable g) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hpn : ∀ z, 0 ≤ p z) (hqn : ∀ z, 0 ≤ q z) (hg1 : ∀ z, |g z| ≤ 1) :
    |(∫ z, g z ∂μ.withDensity (fun z => ENNReal.ofReal (p z))) -
      (∫ z, g z ∂μ.withDensity (fun z => ENNReal.ofReal (q z)))| ≤
      ∫ z, |p z - q z| ∂μ := by
  have hmul (r : α → ℝ) (hr : Measurable r) (hri : Integrable r μ) :
      Integrable (fun z => r z * g z) μ := by
    apply hri.abs.mono' (hr.mul hg).aestronglyMeasurable
    filter_upwards [] with z
    change |r z * g z| ≤ |r z|
    rw [abs_mul]
    calc
      |r z| * |g z| ≤ |r z| * 1 := mul_le_mul_of_nonneg_left (hg1 z) (abs_nonneg _)
      _ = |r z| := mul_one _
  have hdiff : Integrable (fun z => (p z - q z) * g z) μ := by
    convert (hmul p hp hpi).sub (hmul q hq hqi) using 1
    ext z
    change (p z - q z) * g z = p z * g z - q z * g z
    ring
  have hbound : ∀ z, |(p z - q z) * g z| ≤ |p z - q z| := by
    intro z
    rw [abs_mul]
    calc
      |p z - q z| * |g z| ≤ |p z - q z| * 1 :=
        mul_le_mul_of_nonneg_left (hg1 z) (abs_nonneg _)
      _ = |p z - q z| := mul_one _
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (hpn _), ENNReal.toReal_ofReal (hqn _), smul_eq_mul]
  rw [← integral_sub (hmul p hp hpi) (hmul q hq hqi)]
  calc
    |∫ z, (p z * g z - q z * g z) ∂μ| = |∫ z, (p z - q z) * g z ∂μ| := by
      congr 2; ext z; ring
    _ ≤ ∫ z, |(p z - q z) * g z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, |p z - q z| ∂μ := integral_mono_ae hdiff.abs (hpi.sub hqi).abs
      (Filter.Eventually.of_forall hbound)

/-- Uniform lower bounds on pairwise gaps define a closed path event, by
`isClosed_le` and continuity of evaluation. -/
theorem isClosed_uniform_ordered_gaps {n : ℕ} {T : ℝ≥0} (δ : ℝ) :
    IsClosed {X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun u => ?_
  exact isClosed_le continuous_const
    (((continuous_eval_const u).comp (continuous_apply j)).sub
      ((continuous_eval_const u).comp (continuous_apply i)))


namespace DL

/-- The closed-gap test for the physical central kernel in
`map_orderedBrownianBridgeKernel_centralRestriction` extends measurably by zero.
Its values lie in the unit interval by `orderedBrownianBridgeKernel_isMarkov`. -/
theorem exists_measurable_central_gap_probability {n : ℕ} {s t : ℝ≥0}
    (hst : s < t) (δ : ℝ) :
    ∃ g : (Fin 2 → Fin n → ℝ) → ℝ, Measurable g ∧
      (∀ x y : BrownianChamber n,
        g ![x.1, y.1] = (orderedBrownianBridgeKernel (t - s)
          (NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)) x.1 y
          {X | ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u}).toReal) ∧
      (∀ z, ¬ (StrictMono (z 0) ∧ StrictMono (z 1)) → g z = 0) ∧
      (∀ z, 0 ≤ g z ∧ g z ≤ 1) := by
  let e := Prod.map (Subtype.val : BrownianChamber n → Fin n → ℝ)
    (Subtype.val : BrownianChamber n → Fin n → ℝ)
  let hd : (0 : ℝ) < (t - s : ℝ≥0) := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)
  let A : Set (Fin n → C(Set.Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ)) :=
    {X | ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u}
  let K := fun p : BrownianChamber n × BrownianChamber n =>
    (orderedBrownianBridgeKernel (t - s) hd p.1.1 p.2 : Measure _)
  let f := fun p => (K p A).toReal
  let g := Function.extend e f (fun _ => (0 : ℝ))
  -- Evaluation on the closed event is measurable in both strict pins.
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n)).prodMap
      (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n))
  have hK : Measurable K :=
    LastPassage.AiryBridgeRepresentationLaw.measurable_orderedBrownianBridgeKernel_endpoints
      (t - s) hd
  have hf : Measurable f :=
    ((Measure.measurable_coe (isClosed_uniform_ordered_gaps (n := n) (T := t - s)
      δ).measurableSet).comp hK).ennreal_toReal
  -- Record both formulas for the extension before proving its range bound.
  have hon (p : BrownianChamber n × BrownianChamber n) : g (e p) = f p :=
    he.injective.extend_apply f (fun _ => 0) p
  have hoff (z : (Fin n → ℝ) × (Fin n → ℝ))
      (hz : ¬ (StrictMono z.1 ∧ StrictMono z.2)) : g z = 0 := by
    apply Function.extend_apply' f (fun _ => 0) z
    rintro ⟨p, rfl⟩
    exact hz ⟨p.1.2, p.2.2⟩
  have hg : Measurable g := he.measurable_extend hf measurable_const
  -- Use the density theorem’s indexing of the observed pins by Fin 2.
  refine ⟨g ∘ MeasurableEquiv.finTwoArrow, hg.comp MeasurableEquiv.finTwoArrow.measurable,
    fun x y => hon (x, y), fun z hz => hoff (z 0, z 1) hz, ?_⟩
  suffices ∀ z : (Fin n → ℝ) × (Fin n → ℝ), 0 ≤ g z ∧ g z ≤ 1 from
    fun z => this (z 0, z 1)
  intro z
  by_cases hz : StrictMono z.1 ∧ StrictMono z.2
  · -- On the chambers, the Markov property bounds the mass of the event.
    let p : BrownianChamber n × BrownianChamber n := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    have hval : g z = f p := hon p
    have : IsProbabilityMeasure (K p) :=
      (orderedBrownianBridgeKernel_isMarkov (t - s) hd p.1.1 p.1.2).isProbabilityMeasure p.2
    have hmass : K p A ≤ 1 := prob_le_one
    rw [hval]
    exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hmass⟩
  · rw [hoff z hz]
    exact ⟨le_rfl, zero_le_one⟩

private theorem central_gap_bind_integral {n : ℕ} {s t : ℝ≥0} (hst : s < t) (δ : ℝ)
    (e : BrownianChamber n × BrownianChamber n → Fin 2 → Fin n → ℝ)
    (he : Measurable e) (g : (Fin 2 → Fin n → ℝ) → ℝ) (hg : Measurable g)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    (μ : Measure (BrownianChamber n × BrownianChamber n)) [IsProbabilityMeasure μ]
    (hval : ∀ p, g (e p) = (orderedBrownianBridgeKernel (t - s)
      (NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)) p.1.1 p.2
      {X | ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u}).toReal) :
    let A := {X : Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ) |
      ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u}
    let K := fun p : BrownianChamber n × BrownianChamber n =>
      (orderedBrownianBridgeKernel (t - s)
        (NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)) p.1.1 p.2 : Measure _)
    Integrable g (μ.map e) ∧ ((μ.bind K) A).toReal = ∫ z, g z ∂μ.map e := by
  intro A K
  have hA : MeasurableSet A := (isClosed_uniform_ordered_gaps δ).measurableSet
  have hK : Measurable K :=
    LastPassage.AiryBridgeRepresentationLaw.measurable_orderedBrownianBridgeKernel_endpoints
      _ _
  have hμe : IsProbabilityMeasure (μ.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hi : Integrable g (μ.map e) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]; exact (hb z).2)
  refine ⟨hi, ?_⟩
  -- Bind evaluates the event by averaging its kernel probability over the strict pins.
  rw [Measure.bind_apply hA hK.aemeasurable]
  have htest (p : BrownianChamber n × BrownianChamber n) :
      K p A = ENNReal.ofReal (g (e p)) := by
    have : IsProbabilityMeasure (K p) :=
      (orderedBrownianBridgeKernel_isMarkov _ _ p.1.1 p.1.2).isProbabilityMeasure p.2
    rw [hval p, ENNReal.ofReal_toReal (measure_ne_top (K p) A)]
  simp_rw [htest]
  -- Push the test to the raw pin space before converting to a real integral.
  rw [← lintegral_map hg.ennreal_ofReal he,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (hb z).1),
    ENNReal.toReal_ofReal (integral_nonneg fun z => (hb z).1)]

local notation "G[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => gaussianPDFReal (x i) s (z j)))
local notation "D[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => iteratedDeriv (pinTieOrder x i)
    (fun u => gaussianPDFReal u s (z j)) (x i)))
local notation "pin[" ε ";" x "]" => (fun i => x i + ε * (i : ℝ))
local notation "power[" ε ";" x "]" => (ε ^ (∑ i, pinTieOrder x i))
local notation "Chamber[" n "]" =>
  Set.ofPred (fun z : Fin 2 → Fin n → ℝ => StrictMono (z 0) ∧ StrictMono (z 1))
local notation "W[" ε ";" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z =>
    (G[s; pin[ε; x]; z 0] / power[ε; x]) * G[q; z 0; z 1] *
      (G[r; pin[ε; y]; z 1] / power[ε; y]))
local notation "L[" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z => D[s; x; z 0] * G[q; z 0; z 1] * D[r; y; z 1])

/-- The fixed closed-gap probability converges to that of the strict-pin mixture.
This uses `map_orderedBrownianBridgeKernel_centralRestriction` and
`orderedBrownianBridgeKernel_weak_pin_two_time_density` at the same physical clocks. -/
theorem tendsto_centralRestriction_gap_probability {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε₀ : Tendsto ε atTop (𝓝 0)) (δ : ℝ) :
    let L := L[s; t - s; T - t; x; y]
    let e := fun p : BrownianChamber n × BrownianChamber n => ![p.1.1, p.2.1]
    let ν := volume.withDensity (fun z => ENNReal.ofReal (L z / ∫ w, L w))
    let K := fun p : BrownianChamber n × BrownianChamber n =>
      (orderedBrownianBridgeKernel (t - s)
        (NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)) p.1.1 p.2 : Measure _)
    let A := {X : Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ) |
      ∀ i j, i < j → ∀ u, δ ≤ X j u - X i u}
    Integrable L ∧ 0 < (∫ w, L w) ∧ IsProbabilityMeasure ((ν.comap e).bind K) ∧
    Tendsto (fun k => (((orderedBrownianBridgeKernel T hT (pin[ε k; x])
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩).map
        (centralBridgeRestriction hst.le htT.le)) A).toReal)
      atTop (𝓝 ((((ν.comap e).bind K) A).toReal)) := by
  intro L e ν K A
  let W := fun a : ℝ => W[a; s; t - s; T - t; x; y]
  let ρ := fun z => L z / ∫ w, L w
  let p := fun a z => W a z / ∫ w, W a w
  let νa := fun a => volume.withDensity (fun z => ENNReal.ofReal (p a z))
  obtain ⟨hL, hM, hLaw, _, hρ, hρn, hmass, hsupp, _, hL1⟩ :=
    orderedBrownianBridgeKernel_weak_pin_two_time_density T s t hT hs hst htT x y hx hy
  obtain ⟨g, hg, hval, _, hb⟩ := exists_measurable_central_gap_probability (n := n) hst δ
  have habs (z : Fin 2 → Fin n → ℝ) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (hb z).1]
    exact (hb z).2
  let c := Prod.map (Subtype.val : BrownianChamber n → Fin n → ℝ)
    (Subtype.val : BrownianChamber n → Fin n → ℝ)
  have hc : MeasurableEmbedding c :=
    (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n)).prodMap
      (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n))
  have he : MeasurableEmbedding e :=
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding.comp hc
  -- The normalization and strict support pass to the comap along the pin inclusion.
  have hrange : range e = Chamber[n] := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1.2, a.2.2⟩
    · intro hz
      refine ⟨(⟨z 0, hz.1⟩, ⟨z 1, hz.2⟩), ?_⟩
      funext i
      fin_cases i <;> rfl
  have hmap : (ν.comap e).map e = ν := by
    rw [he.map_comap, hrange]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hν : IsProbabilityMeasure ν := ⟨hmass⟩
  have hμ : IsProbabilityMeasure (ν.comap e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mp (by rw [hmap]; exact hν)
  have hK : Measurable K :=
    LastPassage.AiryBridgeRepresentationLaw.measurable_orderedBrownianBridgeKernel_endpoints _ _
  have hmix : IsProbabilityMeasure ((ν.comap e).bind K) :=
    isProbabilityMeasure_bind hK.aemeasurable (ae_of_all _ fun a =>
      (orderedBrownianBridgeKernel_isMarkov _ _ a.1.1 a.1.2).isProbabilityMeasure a.2)
  have hlim : (((ν.comap e).bind K) A).toReal = ∫ z, g z ∂ν := by
    have h := (central_gap_bind_integral hst δ e he.measurable g hg hb (ν.comap e)
      (fun a => hval a.1 a.2)).2
    rwa [hmap] at h
  -- For each spaced bridge, the central mixture uses exactly its joint observation law.
  have happ (k : ℕ) :
      (((orderedBrownianBridgeKernel T hT (pin[ε k; x])
        ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩).map
          (centralBridgeRestriction hst.le htT.le)) A).toReal =
        ∫ z, g z ∂νa (ε k) := by
    let a : BrownianChamber n := ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
    let b : BrownianChamber n := ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩
    let μ := orderedBridgeCentralPinLaw T s t hT hst.le htT.le a b
    have : IsProbabilityMeasure μ :=
      orderedBridgeCentralPinLaw_isProbabilityMeasure hT hst.le htT.le a b
    have hraw : μ.map e = νa (ε k) := by
      change μ.map (MeasurableEquiv.finTwoArrow.symm ∘ c) = _
      rw [← Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable hc.measurable]
      change (μ.map (Prod.map Subtype.val Subtype.val)).map _ = _
      rw [map_orderedBridgeCentralPinLaw hT hst.le htT.le a b]
      let u : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, (hst.trans htT).le⟩
      let v : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.coe_nonneg, htT.le⟩
      let E := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        (fun i => X i u, fun i => X i v)
      have hE : Measurable E :=
        ((continuous_pi fun i => (continuous_eval_const u).comp
          (continuous_apply i)).prodMk (continuous_pi fun i =>
            (continuous_eval_const v).comp (continuous_apply i))).measurable
      change ((orderedBrownianBridgeKernel T hT a.1 b).map E).map
        MeasurableEquiv.finTwoArrow.symm = _
      rw [Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable hE]
      exact (hLaw (ε k) (hε k)).2.2
    rw [map_orderedBrownianBridgeKernel_centralRestriction hT
      (NNReal.coe_pos.mpr hs) hst htT a b]
    have h := (central_gap_bind_integral hst δ e he.measurable g hg hb μ
      (fun u => hval u.1 u.2)).2
    rwa [hraw] at h
  -- All three Gaussian determinants are nonnegative on the ascending chamber.
  have hpn (a : ℝ) (ha : 0 < a) (z : Fin 2 → Fin n → ℝ) : 0 ≤ p a z := by
    refine div_nonneg ?_ (hLaw a ha).2.1.le
    change 0 ≤ W[a; s; t - s; T - t; x; y] z
    by_cases hz : z ∈ Chamber[n]
    · rw [indicator_of_mem hz]
      exact mul_nonneg (mul_nonneg
        (div_nonneg (brownian_chamber_det_pos s (NNReal.coe_pos.mpr hs) _ _
          (strictMono_rank_spacing hx ha) hz.1).le (pow_nonneg ha.le _))
        (brownian_chamber_det_pos (t - s) (NNReal.coe_pos.mpr (tsub_pos_of_lt hst))
          _ _ hz.1 hz.2).le)
        (div_nonneg (brownian_chamber_det_pos (T - t)
          (NNReal.coe_pos.mpr (tsub_pos_of_lt htT)) _ _
          (strictMono_rank_spacing hy ha) hz.2).le (pow_nonneg ha.le _))
    · rw [indicator_of_notMem hz]
  have hεright : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε₀, Eventually.of_forall hε⟩
  refine ⟨hL, hM, hmix, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- The same bounded test works at every spacing and at the confluent density.
  apply squeeze_zero (fun _ => norm_nonneg _) _ (hL1.comp hεright)
  intro k
  rw [happ k, hlim, Real.norm_eq_abs]
  exact abs_integral_withDensity_sub_le_l1 volume (p (ε k)) ρ g
    ((measurable_spaced_two_time_weight s (t - s) (T - t) x y (ε k)).div_const _)
    ((measurable_confluent_two_time_weight s (t - s) (T - t) x y).div_const _) hg
    ((hLaw (ε k) (hε k)).1.div_const _) hρ (hpn (ε k) (hε k)) hρn habs

private theorem strict_order_eq_iUnion_gap {n : ℕ} {U : ℝ≥0} :
    {X : Fin n → C(Icc (0 : ℝ) (U : ℝ), ℝ) | ∀ u, StrictMono (fun i => X i u)} =
    ⋃ k : ℕ, {X | ∀ i j, i < j → ∀ u, 1 / ((k : ℝ) + 1) ≤ X j u - X i u} := by
  ext X
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · intro hX
    -- Every ordered pair has a positive minimum gap on the compact interval.
    have hpair (i j : Fin n) : ∀ᶠ k : ℕ in atTop,
        i < j → ∀ u, 1 / ((k : ℝ) + 1) ≤ X j u - X i u := by
      by_cases hij : i < j
      · have hcont : Continuous (fun u => X j u - X i u) :=
          (X j).continuous.sub (X i).continuous
        have hne : (univ : Set (Icc (0 : ℝ) (U : ℝ))).Nonempty :=
          ⟨⟨0, le_rfl, U.coe_nonneg⟩, mem_univ _⟩
        obtain ⟨v, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
        have hv : 0 < X j v - X i v := sub_pos.mpr (hX v hij)
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (eventually_lt_nhds hv)] with k hk
        exact fun _ u => hk.le.trans (hmin (mem_univ u))
      · exact Eventually.of_forall fun _ h => (hij h).elim
    -- Finitely many pairs admit one common threshold, including vacuous order.
    exact (eventually_all.mpr fun i => eventually_all.mpr fun j => hpair i j).exists
  · rintro ⟨k, hk⟩ u i j hij
    exact sub_pos.mp ((show 0 < 1 / ((k : ℝ) + 1) by positivity).trans_le (hk i j hij u))

/-- An omitted helper for the fixed central restriction of the standardized weak
limit. The accepted central mixture and two-clock density results give the limits
of compact gap-event probabilities in `tendsto_centralRestriction_gap_probability`.
Each strict-pin mixture kernel has full mass on strict order; the increasing
compact gap events and closed-set Portmanteau transfer that full mass to the
prescribed restriction. -/
theorem centralRestriction_weak_pin_strict_order {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε₀ : Tendsto ε atTop (𝓝 0))
    (P : ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : Tendsto (β := ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      (fun k => (⟨orderedBrownianBridgeKernel T hT (pin[ε k; x])
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩,
      (orderedBrownianBridgeKernel_isMarkov T hT (pin[ε k; x])
        (strictMono_rank_spacing hx (hε k))).isProbabilityMeasure _⟩ :
          ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))) atTop (𝓝 P)) :
    ((P : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (centralBridgeRestriction (n := n) hst.le htT.le))
      {X | ∀ u, StrictMono (fun i => X i u)} = 1 := by
  let R := centralBridgeRestriction (n := n) hst.le htT.le
  let Q : ℕ → ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) := fun k => (⟨orderedBrownianBridgeKernel T hT (pin[ε k; x])
    ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩,
    (orderedBrownianBridgeKernel_isMarkov T hT (pin[ε k; x])
      (strictMono_rank_spacing hx (hε k))).isProbabilityMeasure _⟩ :
      ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
  let P' := P.map R
  let L := L[s; t - s; T - t; x; y]
  let e := fun p : BrownianChamber n × BrownianChamber n => ![p.1.1, p.2.1]
  let ν := volume.withDensity (fun z => ENNReal.ofReal (L z / ∫ w, L w))
  let K := fun p : BrownianChamber n × BrownianChamber n =>
    (orderedBrownianBridgeKernel (t - s)
      (NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)) p.1.1 p.2 : Measure _)
  let μ := (ν.comap e).bind K
  let S := {X : Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  let A (d : ℝ) : Set (Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ)) :=
    {X | ∀ i j, i < j → ∀ u, d ≤ X j u - X i u}
  have hA (d : ℝ) : IsClosed (A d) := isClosed_uniform_ordered_gaps d
  -- The physical restriction is continuous, so it preserves the prescribed weak limit.
  have hQ' : Tendsto (fun k => ProbabilityMeasure.map (Q k) R) atTop (𝓝 P') :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hP
      (continuous_centralBridgeRestriction hst.le htT.le)
  have hgap (d : ℝ) := tendsto_centralRestriction_gap_probability
    T s t hT hs hst htT x y hx hy ε hε hε₀ d
  have hμ : IsProbabilityMeasure μ := (hgap 0).2.2.1
  -- The known real-valued limit gives the limsup of the same closed-event masses.
  have hle (d : ℝ) : μ (A d) ≤ (P' : Measure _) (A d) := by
    have hreal : Tendsto (fun k => (((Q k : Measure _).map R) (A d)).toReal)
        atTop (𝓝 ((μ (A d)).toReal)) := (hgap d).2.2.2
    have hc : Tendsto (fun k => (ProbabilityMeasure.map (Q k) R : Measure _) (A d)) atTop
        (𝓝 (μ (A d))) := by
      simpa only [Function.comp_def, ProbabilityMeasure.toMeasure_map,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        (ENNReal.continuous_ofReal.tendsto _).comp hreal
    exact hc.limsup_eq ▸ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ' (hA d)
  let d := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hS : S = ⋃ k, A (d k) := strict_order_eq_iUnion_gap
  have hSm : MeasurableSet S := hS ▸ MeasurableSet.iUnion (fun k => (hA (d k)).measurableSet)
  -- Each strict-pin kernel has full mass on simultaneous strict order.
  have hK : Measurable K :=
    LastPassage.AiryBridgeRepresentationLaw.measurable_orderedBrownianBridgeKernel_endpoints _ _
  have hfull (p : BrownianChamber n × BrownianChamber n) : K p S = 1 := by
    have : IsProbabilityMeasure (K p) :=
      (orderedBrownianBridgeKernel_isMarkov _ _ p.1.1 p.1.2).isProbabilityMeasure p.2
    apply (mem_ae_iff_prob_eq_one hSm).mp
    exact (ae_orderedBrownianBridgeKernel (t - s) _ p.1.1 p.2).mono fun _ h => h.2.2
  have hμS : μ S = 1 := by
    have hbind (B : Set _) (hB : MeasurableSet B) :
        μ B = ∫⁻ p, K p B ∂ν.comap e := Measure.bind_apply hB hK.aemeasurable
    rw [hbind S hSm]
    simp_rw [hfull]
    have huniv (p : BrownianChamber n × BrownianChamber n) : K p univ = 1 :=
      ((orderedBrownianBridgeKernel_isMarkov _ _ p.1.1 p.1.2).isProbabilityMeasure p.2).measure_univ
    calc
      (∫⁻ _p, (1 : ℝ≥0∞) ∂ν.comap e) = μ univ := by rw [hbind univ MeasurableSet.univ]; simp_rw [huniv]
      _ = 1 := measure_univ
  -- The compact-gap events increase to strict order, so the inequalities pass to the union.
  have hmono : Monotone (fun k => A (d k)) := by
    intro i j hij X hX a b hab u
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) (le_refl (1 : ℝ)))).trans (hX a b hab u)
  have hunion : μ S ≤ (P' : Measure _) S := by
    rw [hS]
    exact le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hmono)
      (tendsto_measure_iUnion_atTop hmono) (fun k => hle (d k))
  change (P' : Measure _) S = 1
  exact le_antisymm prob_le_one (by rw [← hμS]; exact hunion)

/-- Inverse spatial scaling transports canonical variance-two bridge laws to
standard ordered bridges with divided pins and spacing, by
`varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel`. -/
theorem map_varianceTwoBridgeLaw_inverse_scale {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : BrownianChamber n) :
    (LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw T hT x y).map
      (fun X i => (Real.sqrt 2)⁻¹ • X i) =
    orderedBrownianBridgeKernel T hT (fun i => x.1 i / Real.sqrt 2)
      ⟨fun i => y.1 i / Real.sqrt 2, fun _ _ hij =>
        div_lt_div_of_pos_right (y.2 hij) (Real.sqrt_pos.2 (by norm_num))⟩ := by
  let a := Real.sqrt 2
  have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hm (c : ℝ) : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => c • X i) := .of_eval fun i =>
    (measurable_const_smul c).comp (measurable_pi_apply i)
  rw [LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel, Measure.map_map (hm a⁻¹) (hm a)]
  have hid : (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      (fun i => a⁻¹ • X i)) ∘ (fun X i => a • X i) = id := by
    funext X i
    simp only [Function.comp_apply, id_eq, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hid, Measure.map_id]

/-- A physical central restriction of a variance-two weak limit is strictly
ordered, by `centralRestriction_weak_pin_strict_order` and the spatial scaling
identity `varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel`. -/
theorem varianceTwo_centralRestriction_weak_pin_strict_order {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε₀ : Tendsto ε atTop (𝓝 0))
    (P : ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : Tendsto (β := ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))) (fun k => (⟨LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw T hT
      ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩,
      LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw_isProbability T hT
      ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩⟩ : ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))))
      atTop (𝓝 P)) :
    ((P : Measure _).map (centralBridgeRestriction (n := n) hst.le htT.le))
      {X | ∀ u, StrictMono (fun i => X i u)} = 1 := by
  let a := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => a⁻¹ • X i
  have hS : Continuous S := continuous_pi fun i => (continuous_apply i).const_smul a⁻¹
  let x' := fun i => x i / a
  let y' := fun i => y i / a
  let δ := fun k => ε k / a
  have hx' : Monotone x' := fun _ _ h => div_le_div_of_nonneg_right (hx h) ha.le
  have hy' : Monotone y' := fun _ _ h => div_le_div_of_nonneg_right (hy h) ha.le
  have hδ : ∀ k, 0 < δ k := fun k => div_pos (hε k) ha
  have hδ₀ : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using hε₀.div_const a
  let Q : ℕ → ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) := fun k => (⟨LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw T hT
      ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩,
      LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw_isProbability T hT
      ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
      ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩⟩  : ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
  have hpin (v : Fin n → ℝ) (k : ℕ) :
      (fun i => (v i + ε k * (i : ℝ)) / a) =
        (fun i => v i / a + δ k * (i : ℝ)) := by
    funext i
    rw [add_div, mul_div_right_comm]
  -- Dividing the physical endpoints divides their rank spacing as well.
  have hQ (k : ℕ) : ProbabilityMeasure.map (Q k) S =
      (⟨orderedBrownianBridgeKernel T hT (pin[δ k; x'])
        ⟨pin[δ k; y'], strictMono_rank_spacing hy' (hδ k)⟩,
        (orderedBrownianBridgeKernel_isMarkov T hT (pin[δ k; x'])
          (strictMono_rank_spacing hx' (hδ k))).isProbabilityMeasure _⟩ : ProbabilityMeasure _) := by
    apply Subtype.ext
    change (LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw T hT _ _).map S = _
    rw [map_varianceTwoBridgeLaw_inverse_scale]
    have hp : (⟨fun i => (y i + ε k * (i : ℝ)) / a, fun _ _ hij => div_lt_div_of_pos_right (strictMono_rank_spacing hy (hε k) hij) ha⟩ : BrownianChamber n) =
        ⟨pin[δ k; y'], strictMono_rank_spacing hy' (hδ k)⟩ := Subtype.ext (hpin y k)
    rw [hp, hpin x k]
  have hweak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hP hS
  simp_rw [hQ] at hweak
  have hcentral := centralRestriction_weak_pin_strict_order T s t hT hs hst htT
    x' y' hx' hy' δ hδ hδ₀ (P.map S) hweak
  let A : Set (Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ)) :=
    {X | ∀ u, StrictMono (fun i => X i u)}
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hR := (continuous_centralBridgeRestriction (n := n) hst.le htT.le).measurable
  have hfull : ∀ᵐ X ∂(P : Measure _), centralBridgeRestriction hst.le htT.le (S X) ∈ A := by
    have h := (mem_ae_iff_prob_eq_one hA).2 hcentral
    rw [mem_ae_map_iff hR.aemeasurable hA] at h
    change ∀ᵐ X ∂((P : Measure _).map S), _ at h
    exact (mem_ae_map_iff hS.measurable.aemeasurable (hR hA)).mp h
  rw [← mem_ae_iff_prob_eq_one hA, mem_ae_map_iff hR.aemeasurable hA]
  filter_upwards [hfull] with X hX u i j hij
  have h := hX u hij
  change a⁻¹ * X i (centralClock hst.le htT.le u) <
    a⁻¹ * X j (centralClock hst.le htT.le u) at h
  exact lt_of_mul_lt_mul_left h (inv_nonneg.mpr ha.le)

/-- Canonical variance-two weak-pin bridge limits are strictly ordered at all
interior physical times, by `varianceTwo_centralRestriction_weak_pin_strict_order`. -/
theorem varianceTwo_weak_pin_strict_interior {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε₀ : Tendsto ε atTop (𝓝 0))
    (P : ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : Tendsto (β := ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      (fun k => (⟨LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw T hT
        ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
        ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩,
        LastPassage.AiryBridgeRepresentationLaw.varianceTwoBridgeLaw_isProbability T hT
        ⟨pin[ε k; x], strictMono_rank_spacing hx (hε k)⟩
        ⟨pin[ε k; y], strictMono_rank_spacing hy (hε k)⟩⟩ : ProbabilityMeasure _))
        atTop (𝓝 P)) :
    ∀ᵐ X ∂(P : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))), ∀ u : Icc (0 : ℝ) (T : ℝ),
      0 < (u : ℝ) → (u : ℝ) < T → StrictMono (fun i => X i u) := by
  let s : ℕ → ℝ≥0 := fun k => T / (k + 3)
  let t : ℕ → ℝ≥0 := fun k => T - s k
  have hs (k : ℕ) : 0 < s k := by
    dsimp [s]
    exact div_pos (by exact_mod_cast hT) (by positivity)
  have hsmall (k : ℕ) : (s k : ℝ) < T / 2 := by
    change (T : ℝ) / ((k : ℝ) + 3) < T / 2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hst (k : ℕ) : s k < t k := by
    have hle : s k ≤ T := by exact_mod_cast (show (s k : ℝ) ≤ (T : ℝ) by linarith [hsmall k, hT])
    have hsub : ((t k : ℝ≥0) : ℝ) = T - s k := NNReal.coe_sub hle
    apply NNReal.coe_lt_coe.mp
    rw [hsub]
    linarith [hsmall k]
  have ht (k : ℕ) : t k < T := by
    dsimp [t]
    exact tsub_lt_self (by exact_mod_cast hT) (hs k)
  let A (k : ℕ) : Set (Fin n → C(Icc (0 : ℝ) ((t k - s k : ℝ≥0) : ℝ), ℝ)) :=
    {X | ∀ u, StrictMono (fun i => X i u)}
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_ordered_paths
  have hall : ∀ᵐ X ∂(P : Measure _), ∀ k,
      centralBridgeRestriction (hst k).le (ht k).le X ∈ A k := by
    apply ae_all_iff.mpr
    intro k
    have h := varianceTwo_centralRestriction_weak_pin_strict_order T (s k) (t k)
      hT (hs k) (hst k) (ht k) x y hx hy ε hε hε₀ P hP
    have hR := (continuous_centralBridgeRestriction (n := n) (hst k).le (ht k).le).measurable
    exact (mem_ae_map_iff hR.aemeasurable (hA k)).mp ((mem_ae_iff_prob_eq_one (hA k)).2 h)
  have hzero : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => (s k : ℝ)) = fun k : ℕ => (T : ℝ) * (1 / ((k : ℝ) + 3)) := by
      funext k
      change (T : ℝ) / ((k : ℝ) + 3) = _
      ring
    rw [heq]
    have h3 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
      convert
        (show Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) from
          tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 2) using 1
      funext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      congr 1; ring
    simpa only [mul_zero] using h3.const_mul (T : ℝ)
  filter_upwards [hall] with X hX u hu huT
  obtain ⟨k, hk⟩ := ((hzero.eventually (eventually_lt_nhds (lt_min hu (sub_pos.mpr huT)))).exists)
  have hsu : (s k : ℝ) ≤ u := (lt_of_lt_of_le hk (min_le_left _ _)).le
  have hut : (u : ℝ) ≤ t k := by
    have hle : s k ≤ T := by exact_mod_cast (show (s k : ℝ) ≤ (T : ℝ) by linarith [hsmall k, hT])
    rw [NNReal.coe_sub hle]
    have := lt_of_lt_of_le hk (min_le_right _ _)
    linarith
  let v : Icc (0 : ℝ) ((t k - s k : ℝ≥0) : ℝ) :=
    ⟨u - s k, sub_nonneg.mpr hsu, by rw [NNReal.coe_sub (hst k).le]; linarith⟩
  have hv := hX k v
  have heq : centralClock (hst k).le (ht k).le v = u := by
    apply Subtype.ext
    change (s k : ℝ) + ((u : ℝ) - s k) = u
    ring
  simpa only [centralBridgeRestriction, ContinuousMap.comp_apply, heq] using hv

end DL
end PathLaws
