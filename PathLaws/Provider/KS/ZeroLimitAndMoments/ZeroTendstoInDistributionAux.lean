module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsContinuousIncreasing
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsDeviationEnvelopeValue
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsUniqueZero

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PathLaws.KS

private theorem exists_uniqueZero_of_twoEndSlopes {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hc : IsContinuousIncreasing f) (hs : hasTwoEndSlopes a f) :
    ∃ b, IsUniqueZero f b := by
  -- Multiplying the slope limits by the spatial coordinate gives both end limits.
  have hBot : Tendsto f atBot atBot := by
    apply (tendsto_id.atBot_mul_pos ha hs.1).congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [id_eq, mul_comm, div_mul_cancel₀ _ hx.ne]
  have hTop : Tendsto f atTop atTop := by
    apply (tendsto_id.atTop_mul_pos ha hs.2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [id_eq, mul_comm, div_mul_cancel₀ _ hx.ne']
  -- Opposite signs bracket zero; strict increase gives uniqueness.
  obtain ⟨l, hl⟩ := (hBot.eventually_le_atBot 0).exists
  obtain ⟨r, hr⟩ := (hTop.eventually_ge_atTop 0).exists
  have hlr : l ≤ r := hc.2.le_iff_le.mp (hl.trans hr)
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc hlr hc.1.continuousOn
    (show 0 ∈ Icc (f l) (f r) from ⟨hl, hr⟩)
  exact ⟨b, hb, fun x hx => hc.2.injective (hx.trans hb.symm)⟩

/-- In Lemma 5.1 (`lem:h_to_b`), the zero exists almost surely and rational bracketing
gives a measurable version. -/
theorem exists_measurable_uniqueZero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a : ℝ} (ha : 0 < a) (J : ℝ → Ω → ℝ)
    (hJ : ∀ x, Measurable (J x))
    (hc : ∀ᵐ ω ∂P, IsContinuousIncreasing (fun x => J x ω))
    (hs : ∀ᵐ ω ∂P, hasTwoEndSlopes a (fun x => J x ω)) :
    ∃ b : Ω → ℝ, Measurable b ∧ ∀ᵐ ω ∂P, IsUniqueZero (fun x => J x ω) (b ω) := by
  classical
  -- Choose a measurable full-measure set of continuous paths with the given slopes.
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and hs))
  have hgood (ω : Ω) (hω : ω ∉ N) :
      IsContinuousIncreasing (fun x => J x ω) ∧ hasTwoEndSlopes a (fun x => J x ω) :=
    not_not.mp (fun h => hω (hN h))
  have hzero (ω : Ω) (hω : ω ∉ N) := exists_uniqueZero_of_twoEndSlopes ha
    (hgood ω hω).1 (hgood ω hω).2
  let b (ω : Ω) : ℝ := if hω : ω ∉ N then (hzero ω hω).choose else 0
  have hb (ω : Ω) (hω : ω ∉ N) : IsUniqueZero (fun x => J x ω) (b ω) := by
    rw [show b ω = (hzero ω hω).choose from dite_eq_left hω]
    exact (hzero ω hω).choose_spec
  refine ⟨b, measurable_of_Iio fun y => ?_, ?_⟩
  · -- Below y on the good set is equivalent to positivity at some rational below y.
    have hbracket : b ⁻¹' Iio y =
        (Nᶜ ∩ ⋃ q : {q : ℚ // (q : ℝ) < y}, {ω | 0 < J q.val ω}) ∪
          (N ∩ (fun _ : Ω => (0 : ℝ)) ⁻¹' Iio y) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp [b, hω]
      · have hroot : J (b ω) ω = 0 := (hb ω hω).1
        have hmono := (hgood ω hω).1.2
        simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, hω, not_false_eq_true,
          true_and, false_and, or_false, mem_iUnion, mem_ofPred_eq]
        constructor
        · intro hby
          obtain ⟨q, hbq, hqy⟩ := exists_rat_btwn hby
          exact ⟨⟨q, hqy⟩, hroot ▸ hmono hbq⟩
        · rintro ⟨q, hq⟩
          exact (hmono.lt_iff_lt.mp (hroot.symm ▸ hq)).trans q.property
    rw [hbracket]
    exact (hNm.compl.inter (MeasurableSet.iUnion fun (q : {q : ℚ // (q : ℝ) < y}) =>
      measurableSet_lt measurable_const (hJ q.val))).union
        (hNm.inter (measurable_const measurableSet_Iio))
  · have hNae : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hN0)
    exact hNae.mono hb

/-- Continuity and rational density make a finite envelope from `eq:Mdef`
almost-everywhere measurable when each spatial evaluation is measurable. -/
theorem aemeasurable_deviationEnvelopeValue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (θ ε : ℝ) (J : ℝ → Ω → ℝ) (M : Ω → ℝ)
    (hJ : ∀ x, Measurable (J x)) (hc : ∀ᵐ ω ∂P, Continuous (fun x => J x ω))
    (hM : ∀ᵐ ω ∂P, IsDeviationEnvelopeValue θ ε (fun x => J x ω) (M ω)) :
    AEMeasurable M P := by
  let D (x : ℝ) (ω : Ω) := |J x ω - J 0 ω - 2 * θ * x| - ε * |x|
  -- The countable supremum gives the measurable representative.
  have hmeas : Measurable (fun ω => ⨆ q : ℚ, D q ω) :=
    Measurable.iSup fun q => by
      dsimp [D]
      fun_prop
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hc, hM] with ω hcont hvalue
  obtain ⟨hfinite, hvalue⟩ := hvalue
  change BddAbove (range (fun x => D x ω)) at hfinite
  change M ω = sSup (range (fun x => D x ω)) at hvalue
  have hD : Continuous (fun x => D x ω) := by
    dsimp [D]
    fun_prop
  -- Density identifies the countable supremum with the full envelope.
  have hd := Rat.denseRange_cast.ciSup hD hfinite
  rw [iSup_range' (fun x => D x ω) (Rat.cast : ℚ → ℝ), ← sSup_range, ← sSup_range] at hd
  rw [hvalue]
  exact hd.symm

/-- The signed bounds of `lem:h_to_b` imply `eq:btbd` with the corrected lower
error from KS-E34. -/
theorem combined_bounds_of_deviationEnvelopeValue {θ ε : ℝ} {f : ℝ → ℝ} {M b : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) (hεθ : ε < 2 * θ)
    (hM : IsDeviationEnvelopeValue θ ε f M) (hMono : StrictMono f) (hb : f b = 0) :
    -M / (2 * θ - ε) + min (-f 0 / (2 * θ - ε)) (-f 0 / (2 * θ + ε)) ≤ b ∧
    b ≤ M / (2 * θ - ε) + max (-f 0 / (2 * θ - ε)) (-f 0 / (2 * θ + ε)) := by
  obtain ⟨hfinite, hM⟩ := hM
  -- Each deviation is bounded by its supremum. At zero it gives M ≥ 0.
  have hdev (x : ℝ) : |f x - f 0 - 2 * θ * x| - ε * |x| ≤ M :=
    hM ▸ le_csSup hfinite (mem_range_self x)
  have hM0 : 0 ≤ M := by simpa using hdev 0
  have hm : 0 < 2 * θ - ε := sub_pos.mpr hεθ
  have hp : 0 < 2 * θ + ε := by positivity
  have hmp : 2 * θ - ε ≤ 2 * θ + ε := by linarith only [hε]
  have herror : M / (2 * θ + ε) ≤ M / (2 * θ - ε) :=
    div_le_div_of_nonneg_left hM0 hm hmp
  have habs := abs_le.mp (sub_le_iff_le_add.mp (hdev b))
  rw [hb] at habs
  rcases lt_trichotomy (f 0) 0 with hj | hj | hj
  · -- The negative intercept puts the root on the positive half-line.
    have hsign : 0 < b := hMono.lt_iff_lt.mp (hb ▸ hj)
    rw [abs_of_pos hsign] at habs
    have hl : (-M - f 0) / (2 * θ + ε) ≤ b := (div_le_iff₀ hp).2 (by
      linarith only [habs.2])
    have hu : b ≤ (M - f 0) / (2 * θ - ε) := (le_div_iff₀ hm).2 (by
      linarith only [habs.1])
    rw [sub_div, sub_eq_add_neg, ← neg_div] at hl hu
    refine ⟨?_, ?_⟩
    · exact (add_le_add (by simpa only [neg_div] using neg_le_neg herror)
        (min_le_right _ _)).trans hl
    · exact hu.trans (add_le_add le_rfl (le_max_left _ _))
  · -- A zero intercept is already the root.
    have hz : b = 0 := hMono.injective (hb.trans hj.symm)
    rw [hz, hj]
    simp only [neg_zero, zero_div, min_self, max_self, add_zero]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM0) hm.le, div_nonneg hM0 hm.le⟩
  · -- The positive intercept puts the root on the negative half-line.
    have hsign : b < 0 := hMono.lt_iff_lt.mp (hb ▸ hj)
    rw [abs_of_neg hsign] at habs
    have hl : (-M - f 0) / (2 * θ - ε) ≤ b := (div_le_iff₀ hm).2 (by
      linarith only [habs.2])
    have hu : b ≤ (M - f 0) / (2 * θ + ε) := (le_div_iff₀ hp).2 (by
      linarith only [habs.1])
    rw [sub_div, sub_eq_add_neg, ← neg_div] at hl hu
    exact ⟨(add_le_add le_rfl (min_le_left _ _)).trans hl,
      hu.trans (add_le_add herror (le_max_right _ _))⟩

private theorem measure_map_Ioi_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X B : Ω → ℝ} (hX : AEMeasurable X P) (hB : AEMeasurable B P)
    (hle : X ≤ᵐ[P] B) (x : ℝ) : P.map X (Ioi x) ≤ P.map B (Ioi x) := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hB measurableSet_Ioi]
  apply measure_mono_ae
  filter_upwards [hle] with ω hω
  exact fun hx => lt_of_lt_of_le hx hω

private theorem measure_Ioi_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ ν : ι → ProbabilityMeasure ℝ} {μ' ν' : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 μ')) (hν : Tendsto ν l (𝓝 ν'))
    (hle : ∀ i x, (μ i : Measure ℝ) (Ioi x) ≤ (ν i : Measure ℝ) (Ioi x)) (x : ℝ) :
    (μ' : Measure ℝ) (Ioi x) ≤ (ν' : Measure ℝ) (Ioi x) := by
  -- Use open and closed tails at an interior threshold to pass the order to the limits.
  have htail (y : ℝ) (hxy : x < y) :
      (μ' : Measure ℝ) (Ioi y) ≤ (ν' : Measure ℝ) (Ioi x) := by
    calc
      _ ≤ l.liminf (fun i => (μ i : Measure ℝ) (Ioi y)) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_Ioi
      _ ≤ l.limsup (fun i => (ν i : Measure ℝ) (Ici y)) :=
        liminf_le_limsup_of_frequently_le (Frequently.of_forall fun i =>
          (hle i y).trans (measure_mono Ioi_subset_Ici_self))
      _ ≤ (ν' : Measure ℝ) (Ici y) :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_Ici
      _ ≤ (ν' : Measure ℝ) (Ioi x) := measure_mono (Ici_subset_Ioi.2 hxy)
  -- Every compact subset of the open tail lies above an interior threshold.
  rw [isOpen_Ioi.measure_eq_iSup_isCompact (μ' : Measure ℝ)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKc => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z, hz, hmin⟩ := hKc.exists_isLeast hne
  obtain ⟨y, hxy, hyz⟩ := exists_between (hK hz)
  exact (measure_mono (fun _ hw => hyz.trans_le (hmin hw))).trans (htail y hxy)

private theorem isTightMeasureSet_range_of_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun n => (μ n : Measure ℝ)) := by
  have hc := h.isCompact_insert_range
  have hr : IsCompact (closure (range μ)) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert ν _) hc.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hr
  change IsTightMeasureSet ((fun ρ : ProbabilityMeasure ℝ => (ρ : Measure ℝ)) '' range μ) at ht
  rwa [← range_comp] at ht

private theorem isTightMeasureSet_range_of_ae_bounds {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {L B U : ℕ → Ω → ℝ} {L' U' : Ω' → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P)
    (hL : TendstoInDistribution L atTop L' (fun _ => P) P')
    (hU : TendstoInDistribution U atTop U' (fun _ => P) P')
    (hbounds : ∀ n, ∀ᵐ ω ∂P, L n ω ≤ B n ω ∧ B n ω ≤ U n ω) :
    IsTightMeasureSet (range fun n => P.map (B n)) := by
  -- Convergent sequences of bounding laws are tight.
  have htL := isTightMeasureSet_range_of_tendsto hL.tendsto
  have htU := isTightMeasureSet_range_of_tendsto hU.tendsto
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun δ hδ => ?_
  obtain ⟨K, hK, hLK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htL
    (δ / 2) (ENNReal.div_pos hδ.ne' (by norm_num))
  obtain ⟨H, hH, hUH⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htU
    (δ / 2) (ENNReal.div_pos hδ.ne' (by norm_num))
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hH.bddAbove
  refine ⟨Icc a b, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  -- A root outside the interval forces at least one bound out of its compact set.
  have hevent : B n ⁻¹' (Icc a b)ᶜ ≤ᵐ[P] (L n ⁻¹' Kᶜ) ∪ (U n ⁻¹' Hᶜ) := by
    filter_upwards [hbounds n] with ω hω
    intro hout
    by_contra hnot
    have hmem : L n ω ∈ K ∧ U n ω ∈ H := by simpa using hnot
    exact hout ⟨(ha hmem.1).trans hω.1, hω.2.trans (hb hmem.2)⟩
  rw [Measure.map_apply_of_aemeasurable (hB n) isClosed_Icc.measurableSet.compl]
  calc
    _ ≤ P ((L n ⁻¹' Kᶜ) ∪ (U n ⁻¹' Hᶜ)) := measure_mono_ae hevent
    _ ≤ P (L n ⁻¹' Kᶜ) + P (U n ⁻¹' Hᶜ) := measure_union_le _ _
    _ = P.map (L n) Kᶜ + P.map (U n) Hᶜ := by
      rw [Measure.map_apply_of_aemeasurable (hL.forall_aemeasurable n) hK.isClosed.measurableSet.compl,
        Measure.map_apply_of_aemeasurable (hU.forall_aemeasurable n) hH.isClosed.measurableSet.compl]
    _ ≤ δ / 2 + δ / 2 := add_le_add (hLK _ (mem_range_self n)) (hUH _ (mem_range_self n))
    _ = δ := ENNReal.add_halves δ

/-- The weak limit squeeze in Lemma 5.1 (`lem:h_to_b`, KS-E35). Along each time sequence,
one pair of bounds gives tightness. Every subsequential law is stochastically between
the two limiting laws at each tolerance, which in turn approach the same law. -/
theorem tendstoInDistribution_of_limiting_bounds {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {l : Filter ι} [l.IsCountablyGenerated]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hB : ∀ i, AEMeasurable (B i) P) (hZ : AEMeasurable Z P')
    {L U : ℕ → ι → Ω → ℝ} {L' U' : ℕ → Ω' → ℝ}
    (hL : ∀ k, TendstoInDistribution (L k) l (L' k) (fun _ => P) P')
    (hU : ∀ k, TendstoInDistribution (U k) l (U' k) (fun _ => P) P')
    (hbounds : ∀ k i, ∀ᵐ ω ∂P, L k i ω ≤ B i ω ∧ B i ω ≤ U k i ω)
    (hL' : TendstoInDistribution L' atTop Z (fun _ => P') P')
    (hU' : TendstoInDistribution U' atTop Z (fun _ => P') P') :
    TendstoInDistribution B l Z (fun _ => P) P' := by
  let μ (i : ι) : ProbabilityMeasure ℝ := ⟨P.map (B i), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  refine ⟨hB, hZ, show Tendsto μ l (𝓝 ν) from ?_⟩
  apply tendsto_of_subseq_tendsto
  intro s hs
  -- Apply Prokhorov along the given sequence of times.
  have hLc : TendstoInDistribution (L 0 ∘ s) atTop (L' 0) (fun _ => P) P' :=
    ⟨fun n => (hL 0).forall_aemeasurable (s n), (hL 0).aemeasurable_limit, (hL 0).tendsto.comp hs⟩
  have hUc : TendstoInDistribution (U 0 ∘ s) atTop (U' 0) (fun _ => P) P' :=
    ⟨fun n => (hU 0).forall_aemeasurable (s n), (hU 0).aemeasurable_limit, (hU 0).tendsto.comp hs⟩
  have ht := isTightMeasureSet_range_of_ae_bounds (B := B ∘ s)
    (fun n => hB (s n)) hLc hUc (fun n => hbounds 0 (s n))
  have ht' : IsTightMeasureSet {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ range (μ ∘ s)} := by
    change IsTightMeasureSet ((fun ρ : ProbabilityMeasure ℝ => (ρ : Measure ℝ)) '' range (μ ∘ s))
    rwa [← range_comp]
  obtain ⟨ρ, _, m, hm, hρ⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht').isSeqCompact (x := μ ∘ s)
      (fun n => subset_closure (mem_range_self n))
  have hsm := hs.comp hm.tendsto_atTop
  -- Transfer each almost-sure order to the three weak limits.
  have hleft (k : ℕ) (x : ℝ) : P'.map (L' k) (Ioi x) ≤ (ρ : Measure ℝ) (Ioi x) :=
    measure_Ioi_le_of_tendsto ((hL k).tendsto.comp hsm) hρ
      (fun n => measure_map_Ioi_le_of_ae_le ((hL k).forall_aemeasurable (s (m n)))
        (hB (s (m n))) ((hbounds k (s (m n))).mono fun _ h => h.1)) x
  have hright (k : ℕ) (x : ℝ) : (ρ : Measure ℝ) (Ioi x) ≤ P'.map (U' k) (Ioi x) :=
    measure_Ioi_le_of_tendsto hρ ((hU k).tendsto.comp hsm)
      (fun n => measure_map_Ioi_le_of_ae_le (hB (s (m n)))
        ((hU k).forall_aemeasurable (s (m n))) ((hbounds k (s (m n))).mono fun _ h => h.2)) x
  -- Sending the tolerance to zero identifies the subsequential law on all upper rays.
  have heq (x : ℝ) : (ρ : Measure ℝ) (Ioi x) = (ν : Measure ℝ) (Ioi x) :=
    le_antisymm (measure_Ioi_le_of_tendsto tendsto_const_nhds hU'.tendsto hright x)
      (measure_Ioi_le_of_tendsto hL'.tendsto tendsto_const_nhds hleft x)
  have hρν : ρ = ν := by
    apply Subtype.ext
    refine Measure.ext_of_Iic (ρ : Measure ℝ) (ν : Measure ℝ) ?_
    intro x
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, heq]
  exact ⟨m, hρν ▸ hρ⟩

end PathLaws.KS

end
