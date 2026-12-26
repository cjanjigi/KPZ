module

public import PathLaws.LastPassage.BrownianOrderedBridgeWeakEndpointSupport
public import PathLaws.LastPassage.BrownianOrderedBridgeWeakPinStrictInterior
public import PathLaws.LastPassage.DVConditionedBridgeLogModulus
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Weak limits of variance-two ordered bridges with convergent pins. -/

@[expose] public section

namespace PathLaws.DL

open Filter MeasureTheory Set
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open scoped BigOperators ENNReal NNReal Topology

/-- For a fixed duration and number of rows, the strict-pin variance-two bridge
laws with uniformly bounded pins are tight. The compact product uses the row
tails from `dv_varianceTwo_bridge_log_modulus` (Dauvergne–Virág Proposition 3.5)
and the starting values from `ae_varianceTwoBridgeLaw`. -/
theorem isTightMeasureSet_varianceTwoBridgeLaw_of_bounded_endpoints
    {ι : Type*} {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ι → {z : Fin (n + 1) → ℝ // StrictMono z}) (B : ℝ≥0)
    (hB : ∀ i r, |(x i).1 r| ≤ (B : ℝ) ∧ |(y i).1 r| ≤ (B : ℝ)) :
    IsTightMeasureSet (range fun i => varianceTwoBridgeLaw T hT (x i) (y i)) := by
  classical
  obtain ⟨_, _, c, d', _, _, _, hd', hmod⟩ := dv_varianceTwo_bridge_log_modulus
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ρ hρ
  -- The common threshold pays for the tail of every row at every pair of pins.
  have hdecay := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_neg_of_pos hd'))
  have hlim : Tendsto (fun m : ℝ => (n + 1 : ℝ) * Real.exp (c * (n + 1 : ℝ) - d' * m ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, sub_eq_add_neg, neg_mul, Real.exp_add] using
      (hdecay.const_mul (Real.exp (c * (n + 1 : ℝ)))).const_mul (n + 1 : ℝ)
  have hsmall : ∀ᶠ m : ℝ in atTop,
      ENNReal.ofReal ((n + 1 : ℝ) * Real.exp (c * (n + 1 : ℝ) - d' * m ^ 2)) < ρ := by
    exact (ENNReal.tendsto_ofReal hlim).eventually_lt_const (by simpa only [ENNReal.ofReal_zero])
  obtain ⟨m, hm, hbudget⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  -- Bounded starting values and a uniformly vanishing modulus give a compact row set.
  let o : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, hT.le⟩
  let φ : ℝ → ℝ := fun h => Real.sqrt (h * Real.log (2 * T) - h * Real.log h) + h
  let L : ℝ := m + 2 * B / T
  let A : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    {f | |f o| ≤ B ∧ ∀ u v, dist (f u) (f v) ≤ L * φ (dist u v)}
  obtain ⟨hbounded, hvanishes⟩ := bridge_log_modulus_compact_bounds T
  have hA : IsCompact A := isCompact_modulus_set o B L φ (by dsimp [L]; positivity)
    hbounded hvanishes
  let K := pi univ (fun _ : Fin (n + 1) => A)
  refine ⟨K, isCompact_univ_pi (fun _ => hA), ?_⟩
  rintro _ ⟨i, rfl⟩
  let μ := varianceTwoBridgeLaw T hT (x i) (y i)
  -- Choose the measurable modulus witness for each row of the same path law.
  choose M _ _ hcenter htail using fun r => hmod T hT (x i) (y i) r
  let E := fun r => {X | m < M r X}
  have hrowTails : μ (⋃ r, E r) ≤ ENNReal.ofReal ((n + 1 : ℝ) * Real.exp (c * (n + 1 : ℝ) - d' * m ^ 2)) := by
    calc
      μ (⋃ r, E r) ≤ ∑ r, μ (E r) := measure_iUnion_fintype_le μ E
      _ ≤ ∑ _r : Fin (n + 1), ENNReal.ofReal (Real.exp (c * (n + 1 : ℝ) - d' * m ^ 2)) :=
        Finset.sum_le_sum (fun r _ => htail r m hm)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp only [Nat.cast_add, Nat.cast_one]
  -- On the common conull event, a sample outside the compact product fails a row threshold.
  have hcover : Kᶜ ≤ᵐ[μ] ⋃ r, E r := by
    filter_upwards [ae_varianceTwoBridgeLaw T hT (x i) (y i), ae_all_iff.mpr hcenter]
      with X hpins hX
    intro hK
    by_contra hbad
    apply hK
    intro r _
    have hMr : M r X ≤ m := le_of_not_gt fun hr => hbad (mem_iUnion.mpr ⟨r, hr⟩)
    refine ⟨?_, ?_⟩
    · rw [show X r o = (x i).1 r from hpins.1 r]
      exact (hB i r).1
    · apply bridge_log_modulus_of_centered hT (X r) (hB i r).1 (hB i r).2 hm.le
      intro u v huv
      exact (hX r u v huv).trans (mul_le_mul_of_nonneg_right hMr (Real.sqrt_nonneg _))
  exact (measure_mono_ae hcover).trans (hrowTails.trans hbudget.le)

/-- Every subsequence of strict-pin variance-two laws with convergent pins has a
further weakly convergent subsequence, by
`isTightMeasureSet_varianceTwoBridgeLaw_of_bounded_endpoints` and
`MeasureTheory.isCompact_closure_of_isTightMeasureSet`. -/
theorem exists_subseq_tendsto_varianceTwoBridgeLaw_of_tendsto_endpoints
    {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z}) {a b : Fin (n + 1) → ℝ}
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 a))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 b)) :
    let Q : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) := fun j =>
      ⟨varianceTwoBridgeLaw T hT (x j) (y j), varianceTwoBridgeLaw_isProbability T hT (x j) (y j)⟩
    ∀ σ : ℕ → ℕ, ∃ P : ProbabilityMeasure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun j => Q (σ (τ j))) atTop (𝓝 P) := by
  intro Q
  -- The convergent pairs form a bounded set, and their norm bounds both vectors' coordinates.
  obtain ⟨B, hB, hnorm⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hx.prodMk_nhds hy)).exists_pos_norm_le
  have hbound (j : ℕ) (r : Fin (n + 1)) : |(x j).1 r| ≤ B ∧ |(y j).1 r| ≤ B := by
    have hj := hnorm ((x j).1, (y j).1) (mem_range_self j)
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(norm_le_pi_norm _ r).trans ((norm_fst_le _).trans hj),
      (norm_le_pi_norm _ r).trans ((norm_snd_le _).trans hj)⟩
  have htight := isTightMeasureSet_varianceTwoBridgeLaw_of_bounded_endpoints
    T hT x y ⟨B, hB.le⟩ hbound
  -- Prokhorov compactness applies to the whole range, so it applies along any subsequence.
  have hcompact : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range Q)
    rw [← range_comp]
    exact htight
  intro σ
  obtain ⟨P, _, τ, hτ, hP⟩ := hcompact.tendsto_subseq
    (x := fun j => Q (σ j)) (fun j => subset_closure (mem_range_self (σ j)))
  exact ⟨P, τ, hτ, hP⟩

local notation "Rows[" k ", " T "]" => (Fin k → C(Icc (0 : ℝ) (T : ℝ), ℝ))
local notation "StrictBridge" =>
  (fun T hT x y => @id (ProbabilityMeasure _) (Subtype.mk (varianceTwoBridgeLaw T hT x y)
    (varianceTwoBridgeLaw_isProbability T hT x y)))

private theorem tendsto_prod_diracProba {A B : Type*}
    [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {P : ℕ → ProbabilityMeasure A} {L : ProbabilityMeasure A} {b : ℕ → B} {a : B}
    (hP : Tendsto P atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun j => (P j).prod (diracProba (b j))) atTop (𝓝 (L.prod (diracProba a))) :=
  (ProbabilityMeasure.continuous_prod.tendsto (L, diracProba a)).comp
    (hP.prodMk_nhds ((continuous_diracProba.tendsto a).comp hb))

private theorem map_prod_diracProba {A B D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (P : ProbabilityMeasure A) (b : B) (F : A × B → D) (hF : Measurable F) :
    (P.prod (diracProba b)).map F = P.map (fun X => F (X, b)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure A).prod (Measure.dirac b)).map F = _
  rw [Measure.prod_dirac, Measure.map_map hF (show Measurable (fun x : A => (x, b)) from
    measurable_id.prodMk measurable_const)]
  rfl

private theorem tendsto_varianceTwoBridgeLaw_add_const {n : ℕ} (T : ℝ≥0)
    {L : ℕ → ProbabilityMeasure Rows[n, T]} {P : ProbabilityMeasure Rows[n, T]}
    (hL : Tendsto L atTop (𝓝 P)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun j => (L j).map (fun X i => X i + ContinuousMap.const _ (c j))) atTop (𝓝 P) := by
  let F : Rows[n, T] × ℝ → Rows[n, T] := fun z i => z.1 i + ContinuousMap.const _ z.2
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    apply ((continuous_apply i).comp continuous_fst).add
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.comp continuous_fst
  -- The common translation is a continuous function of the paths and its scalar shift.
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_prod_diracProba hL hc) hF
  simp only [map_prod_diracProba _ _ F hF.measurable, F, ContinuousMap.const_zero, add_zero] at h
  have hid : P.map (fun X : Rows[n, T] => fun i => X i) = P :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rwa [hid] at h

private theorem exists_ordered_coupling_of_varianceTwoBridgeLaw_tendsto {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    {P Q : ProbabilityMeasure Rows[n + 1, T]}
    (hP : Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P))
    (hQ : Tendsto (fun j => StrictBridge T hT (a j) (b j)) atTop (𝓝 Q))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hx : ∀ j i, (x j).1 i ≤ (a j).1 i + c j)
    (hy : ∀ j i, (y j).1 i ≤ (b j).1 i + c j) :
    ∃ J : ProbabilityMeasure (Rows[n + 1, T] × Rows[n + 1, T]),
      J.map Prod.fst = P ∧ J.map Prod.snd = Q ∧
      (J : Measure (Rows[n + 1, T] × Rows[n + 1, T])) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  classical
  let a' (j : ℕ) : {z : Fin (n + 1) → ℝ // StrictMono z} :=
    ⟨fun i => (a j).1 i + c j, fun _ _ hij => add_lt_add_left ((a j).2 hij) (c j)⟩
  let b' (j : ℕ) : {z : Fin (n + 1) → ℝ // StrictMono z} :=
    ⟨fun i => (b j).1 i + c j, fun _ _ hij => add_lt_add_left ((b j).2 hij) (c j)⟩
  -- Couple the lower law to the shifted upper law at each pair of strict pins.
  choose J h₁ h₂ hord using fun j =>
    exists_varianceTwoBridgeLaw_ordered_coupling T hT (x j) (y j) (a' j) (b' j) (hx j) (hy j)
  have hfst (j : ℕ) : (J j).map Prod.fst = StrictBridge T hT (x j) (y j) :=
    ProbabilityMeasure.toMeasure_injective (h₁ j)
  have hsnd (j : ℕ) : (J j).map Prod.snd =
      (StrictBridge T hT (a j) (b j)).map (fun X i => X i + ContinuousMap.const _ (c j)) :=
    ProbabilityMeasure.toMeasure_injective
      ((h₂ j).trans (map_varianceTwoBridgeLaw_add_const T hT (a j) (b j) (c j)).symm)
  -- The shift tends to zero, and the all-times order event is closed.
  exact exists_closed_coupling_of_marginal_tendsto J P Q
    (hP.congr fun j => (hfst j).symm)
    ((tendsto_varianceTwoBridgeLaw_add_const T hQ hc).congr fun j => (hsnd j).symm)
    _ (AvoidingWalk.isClosed_interpolated_order (n + 1) T) hord

private theorem eq_of_ordered_bridge_couplings {n : ℕ} (T : ℝ≥0)
    {P Q : ProbabilityMeasure Rows[n, T]}
    (J K : ProbabilityMeasure (Rows[n, T] × Rows[n, T]))
    (hJ₁ : J.map Prod.fst = P) (hJ₂ : J.map Prod.snd = Q)
    (hK₁ : K.map Prod.fst = Q) (hK₂ : K.map Prod.snd = P)
    (hJ : (J : Measure (Rows[n, T] × Rows[n, T])) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1)
    (hK : (K : Measure (Rows[n, T] × Rows[n, T])) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1) : P = Q := by
  have hord (L : ProbabilityMeasure (Rows[n, T] × Rows[n, T]))
      (hL : (L : Measure (Rows[n, T] × Rows[n, T])) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1) :
      ∀ᵐ z ∂(L : Measure (Rows[n, T] × Rows[n, T])), ∀ i t, z.1 i t ≤ z.2 i t := by
    apply (ae_iff_measure_eq
      (AvoidingWalk.isClosed_interpolated_order n T).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hL
  -- Both orientations compare the same bounded strictly increasing evaluation test.
  have hEval (i : Fin n) (u : Icc (0 : ℝ) (T : ℝ)) :
      ∀ᵐ z ∂(J : Measure (Rows[n, T] × Rows[n, T])), z.1 i u = z.2 i u := by
    let f : Rows[n, T] → ℝ := fun X => Real.arctan (X i u)
    have hf : Measurable f := Real.continuous_arctan.measurable.comp
      ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
    have hcompare (L : ProbabilityMeasure (Rows[n, T] × Rows[n, T]))
        (hL : ∀ᵐ z ∂(L : Measure (Rows[n, T] × Rows[n, T])), ∀ i t, z.1 i t ≤ z.2 i t) :
        Integrable (f ∘ Prod.fst) L.toMeasure ∧
          Integrable (f ∘ Prod.snd) L.toMeasure ∧
          f ∘ Prod.fst ≤ᵐ[L.toMeasure] f ∘ Prod.snd := by
      have hb (x : Rows[n, T]) : ‖f x‖ ≤ Real.pi / 2 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      exact ⟨Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable _
          (ae_of_all _ fun z => hb z.1),
        Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable _
          (ae_of_all _ fun z => hb z.2), hL.mono fun z hz => Real.arctan_mono (hz i u)⟩
    obtain ⟨hfa, hfb, hle⟩ := hcompare J (hord J hJ)
    obtain ⟨hga, hgb, hge⟩ := hcompare K (hord K hK)
    have hfst (L : ProbabilityMeasure (Rows[n, T] × Rows[n, T])) :
        (∫ z, (f ∘ Prod.fst) z ∂L.toMeasure) = ∫ X, f X ∂(L.map Prod.fst : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
    have hsnd (L : ProbabilityMeasure (Rows[n, T] × Rows[n, T])) :
        (∫ z, (f ∘ Prod.snd) z ∂L.toMeasure) = ∫ X, f X ∂(L.map Prod.snd : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm
    have hpq := integral_mono_ae hfa hfb hle
    have hqp := integral_mono_ae hga hgb hge
    rw [hfst J, hsnd J, hJ₁, hJ₂] at hpq
    rw [hfst K, hsnd K, hK₁, hK₂] at hqp
    have he : (∫ z, (f ∘ Prod.fst) z ∂J.toMeasure) =
        ∫ z, (f ∘ Prod.snd) z ∂J.toMeasure := by
      rw [hfst J, hsnd J, hJ₁, hJ₂]
      exact le_antisymm hpq hqp
    exact ((integral_eq_iff_of_ae_le hfa hfb hle).1 he).mono fun z hz =>
      Real.arctan_injective hz
  -- Countably many evaluations suffice for a common conull equality event.
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) (T : ℝ))
  let : Countable D := hDc.to_subtype
  have hall : ∀ᵐ z ∂J.toMeasure, ∀ (i : Fin n) (u : D), z.1 i u.1 = z.2 i u.1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun u : D => hEval i u
  have heq : Prod.fst =ᵐ[J.toMeasure] Prod.snd := hall.mono fun z hz => by
    funext i
    ext u
    exact closure_minimal (fun t ht => hz i ⟨t, ht⟩)
      (isClosed_eq (z.1 i).continuous (z.2 i).continuous) (hD u)
  rw [← hJ₁, ← hJ₂]
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr heq)

/-- Two convergent strict approximations to the same pins have equal path-law
limits. The two comparisons from `brownian_avoiding_bridge_ordered_coupling_no_wall`
use opposite orientations and vanishing common translations, as required by
the limiting convention in Dauvergne–Virág, Definition 2.2. -/
theorem varianceTwoBridgeLaw_limit_eq_of_tendsto_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y a b : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    {p q : Fin (n + 1) → ℝ}
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 p))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 q))
    (ha : Tendsto (fun j => (a j).1) atTop (𝓝 p))
    (hb : Tendsto (fun j => (b j).1) atTop (𝓝 q))
    {P Q : ProbabilityMeasure Rows[n + 1, T]}
    (hP : Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P))
    (hQ : Tendsto (fun j => StrictBridge T hT (a j) (b j)) atTop (𝓝 Q)) : P = Q := by
  -- A single shift bounds discrepancies in either direction at both ends.
  let c := fun j => max ‖(x j).1 - (a j).1‖ ‖(y j).1 - (b j).1‖
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, max_self] using
      ((hx.sub ha).norm.max (hy.sub hb).norm)
  have hbound (j : ℕ) (i : Fin (n + 1)) :
      |(x j).1 i - (a j).1 i| ≤ c j ∧ |(y j).1 i - (b j).1 i| ≤ c j := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(norm_le_pi_norm ((x j).1 - (a j).1) i).trans (le_max_left _ _),
      (norm_le_pi_norm ((y j).1 - (b j).1) i).trans (le_max_right _ _)⟩
  obtain ⟨J, hJ₁, hJ₂, hJ⟩ := exists_ordered_coupling_of_varianceTwoBridgeLaw_tendsto
    T hT x y a b hP hQ hc (fun j i => sub_le_iff_le_add'.mp ((abs_le.mp (hbound j i).1).2))
    (fun j i => sub_le_iff_le_add'.mp ((abs_le.mp (hbound j i).2).2))
  obtain ⟨K, hK₁, hK₂, hK⟩ := exists_ordered_coupling_of_varianceTwoBridgeLaw_tendsto
    T hT a b x y hQ hP hc
    (fun j i => sub_le_iff_le_add'.mp ((le_abs_self _).trans (by rw [abs_sub_comm]; exact (hbound j i).1)))
    (fun j i => sub_le_iff_le_add'.mp ((le_abs_self _).trans (by rw [abs_sub_comm]; exact (hbound j i).2)))
  exact eq_of_ordered_bridge_couplings T J K hJ₁ hJ₂ hK₁ hK₂ hJ hK

private theorem ae_mem_closed_of_probability_tendsto {A : Type*}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {L : ℕ → ProbabilityMeasure A} {P : ProbabilityMeasure A}
    (hL : Tendsto L atTop (𝓝 P)) {C : Set A} (hC : IsClosed C)
    (h : ∀ j, ∀ᵐ z ∂(L j : Measure A), z ∈ C) :
    ∀ᵐ z ∂(P : Measure A), z ∈ C := by
  have hm (j : ℕ) : (L j : Measure A) C = 1 := by
    simpa only [measure_univ] using (ae_mem_iff_measure_eq hC.measurableSet.nullMeasurableSet).1 (h j)
  have hlim := P.limsup_measure_closed_le_of_tendsto hL hC
  simp only [hm, limsup_const] at hlim
  apply (ae_mem_iff_measure_eq hC.measurableSet.nullMeasurableSet).2
  rw [measure_univ]
  exact le_antisymm ((measure_mono (subset_univ C)).trans measure_univ.le) hlim

/-- Weak convergence of strict-pin laws preserves both prescribed endpoint
vectors. The closed evaluation inequalities transport `ae_varianceTwoBridgeLaw`
to the limit in Dauvergne–Virág, Definition 2.2. -/
theorem ae_varianceTwoBridgeLaw_limit_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    {a b : Fin (n + 1) → ℝ}
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 a))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 b))
    {P : ProbabilityMeasure Rows[n + 1, T]}
    (hP : Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P)) :
    ∀ᵐ X ∂(P : Measure Rows[n + 1, T]),
      (∀ i, X i ⟨0, le_rfl, hT.le⟩ = a i) ∧ (∀ i, X i ⟨T, T.2, le_rfl⟩ = b i) := by
  let Pins := Fin (n + 1) → ℝ
  let F : Rows[n + 1, T] → Pins × Pins := fun X =>
    (fun i => X i ⟨0, le_rfl, hT.le⟩, fun i => X i ⟨T, T.2, le_rfl⟩)
  have hF : Continuous F := by
    exact (continuous_pi fun i => (continuous_eval_const _).comp (continuous_apply i)).prodMk
      (continuous_pi fun i => (continuous_eval_const _).comp (continuous_apply i))
  -- Include the changing pair of deterministic vectors in the joint law.
  let C : Set (Rows[n + 1, T] × (Pins × Pins)) := {z | F z.1 = z.2}
  have hC : IsClosed C := by
    have hEq : C = {z | F z.1 ≤ z.2} ∩ {z | z.2 ≤ F z.1} := by
      ext z
      exact le_antisymm_iff
    rw [hEq]
    exact (isClosed_le (hF.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.comp continuous_fst))
  have hJ := tendsto_prod_diracProba hP (hx.prodMk_nhds hy)
  have hM (p : Pins × Pins) : Measurable (fun X : Rows[n + 1, T] => (X, p)) :=
    measurable_id.prodMk measurable_const
  have hc : ∀ᵐ z ∂((P : Measure Rows[n + 1, T]).prod (Measure.dirac (a, b))), z ∈ C := by
    apply ae_mem_closed_of_probability_tendsto hJ hC
    intro j
    change ∀ᵐ z ∂((varianceTwoBridgeLaw T hT (x j) (y j)).prod
      (Measure.dirac ((x j).1, (y j).1))), z ∈ C
    let := varianceTwoBridgeLaw_isProbability T hT (x j) (y j)
    rw [Measure.prod_dirac]
    apply (ae_map_iff (hM ((x j).1, (y j).1)).aemeasurable hC.measurableSet).2
    filter_upwards [ae_varianceTwoBridgeLaw T hT (x j) (y j)] with X hX
    exact Prod.ext (funext hX.1) (funext hX.2.1)
  rw [Measure.prod_dirac] at hc
  filter_upwards [(ae_map_iff (hM (a, b)).aemeasurable hC.measurableSet).1 hc] with X hX
  exact ⟨fun i => congrFun (congrArg Prod.fst hX) i, fun i => congrFun (congrArg Prod.snd hX) i⟩

private theorem tendsto_strictBridge_of_limit {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    {p q : Fin (n + 1) → ℝ}
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 p))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 q))
    (ha : Tendsto (fun j => (a j).1) atTop (𝓝 p))
    (hb : Tendsto (fun j => (b j).1) atTop (𝓝 q))
    {P : ProbabilityMeasure Rows[n + 1, T]}
    (hP : Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P)) :
    Tendsto (fun j => StrictBridge T hT (a j) (b j)) atTop (𝓝 P) := by
  -- A subsequence outside a neighborhood would have a further weak limit there.
  by_contra hn
  rw [Filter.tendsto_def] at hn
  push Not at hn
  obtain ⟨U, hU, hbad⟩ := hn
  have hf : ∃ᶠ j in atTop, StrictBridge T hT (a j) (b j) ∉ U :=
    fun h => hbad (h.mono fun _ hj => not_not.mp hj)
  choose σ hσ hσU using frequently_atTop.1 hf
  have hσtop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  obtain ⟨Q, τ, hτ, hQ⟩ :=
    exists_subseq_tendsto_varianceTwoBridgeLaw_of_tendsto_endpoints T hT a b ha hb σ
  have hindices := hσtop.comp hτ.tendsto_atTop
  have heq := varianceTwoBridgeLaw_limit_eq_of_tendsto_endpoints T hT x y
    (a ∘ σ ∘ τ) (b ∘ σ ∘ τ) hx hy (ha.comp hindices) (hb.comp hindices) hP hQ
  rw [← heq] at hQ
  have hevent := hQ.eventually hU
  obtain ⟨j, hj⟩ := hevent.exists
  exact hσU (τ j) hj

/-- For the weak limit of strict-pin laws, the centered increment has the
non-strict threshold bound of Dauvergne–Virág, Lemma 3.2. Apply
`dv_varianceTwo_abs_increment_tail` to the moving pin chord at open thresholds
and take the threshold to its target from below. -/
theorem dv_varianceTwoBridgeLaw_limit_abs_increment_tail {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    {a b : Fin (n + 1) → ℝ}
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 a))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 b))
    {P : ProbabilityMeasure Rows[n + 1, T]}
    (hP : Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P))
    (u v : Icc (0 : ℝ) (T : ℝ)) (huv : (u : ℝ) < v)
    (r : Fin (n + 1)) (m : ℝ) (hm : 0 < m) :
    let h : ℝ := (v : ℝ) - u
    (P : Measure Rows[n + 1, T]) {X | m * Real.sqrt h ≤ |X r v - X r u - (b r - a r) * h / T|} ≤
      ENNReal.ofReal (Real.exp ((2 + Real.log 4) * (n + 1 : ℝ) - m ^ 2 / 32)) := by
  intro h
  suffices hraw : (P : Measure Rows[n + 1, T])
      {X | m * Real.sqrt h ≤ |X r v - X r u - (b r - a r) * h / T|} ≤
        ENNReal.ofReal (4 * Real.exp (2 * (n + 1 : ℝ) - m ^ 2 / 32)) by
    -- Absorb the two-sided prefactor in the rank term of the printed bound.
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hrank : Real.log 4 ≤ Real.log 4 * (n + 1 : ℝ) := by
      rw [mul_add, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hlog (Nat.cast_nonneg n))
    apply hraw.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = Real.exp (Real.log 4 + (2 * (n + 1 : ℝ) - m ^ 2 / 32)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hrank])
  let F : Rows[n + 1, T] × ℝ → ℝ := fun z => |z.1 r v - z.1 r u - z.2 * h / T|
  have hF : Continuous F := by
    have he (t : Icc (0 : ℝ) (T : ℝ)) :
        Continuous (fun z : Rows[n + 1, T] × ℝ => z.1 r t) :=
      (continuous_eval_const t).comp ((continuous_apply r).comp continuous_fst)
    exact (((he v).sub (he u)).sub ((continuous_snd.mul_const h).div_const (T : ℝ))).abs
  -- Include the moving chord slope in the continuous readout of the absolute increment.
  have hchord : Tendsto (fun j => (y j).1 r - (x j).1 r) atTop (𝓝 (b r - a r)) :=
    (((continuous_apply r).tendsto b).comp hy).sub (((continuous_apply r).tendsto a).comp hx)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_prod_diracProba hP hchord) hF
  simp only [map_prod_diracProba _ _ F hF.measurable] at hmap
  let tail (d : ℝ) := ENNReal.ofReal (4 * Real.exp (2 * (n + 1 : ℝ) - d ^ 2 / 32))
  -- Portmanteau on an open upper ray gives the strict bound in the weak limit.
  have hopen (d : ℝ) (hd : 0 ≤ d) :
      (P : Measure Rows[n + 1, T]) {X | d * Real.sqrt h < |X r v - X r u - (b r - a r) * h / T|} ≤
        tail d := by
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmap
      (isOpen_Ioi : IsOpen (Ioi (d * Real.sqrt h)))
    have hmass (Q : ProbabilityMeasure Rows[n + 1, T]) (c : ℝ) :
        (Q.map (fun X => F (X, c)) : Measure ℝ) (Ioi (d * Real.sqrt h)) =
          (Q : Measure Rows[n + 1, T]) {X | d * Real.sqrt h < |X r v - X r u - c * h / T|} := by
      have hmF : Measurable (fun X : Rows[n + 1, T] => F (X, c)) :=
        hF.measurable.comp (measurable_id.prodMk measurable_const)
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmF measurableSet_Ioi]
      rfl
    simp only [hmass] at hlim
    apply hlim.trans
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun j =>
      dv_varianceTwo_abs_increment_tail T hT (x j) (y j) u v huv r d hd)
  -- Each smaller open threshold contains the target closed event.
  have hcont : Continuous tail :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.sub ((continuous_id.pow 2).div_const 32))))
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 (sub_pos.mpr huv)
  have hnear : ∀ᶠ d : ℝ in 𝓝[<] m, 0 < d :=
    (lt_mem_nhds hm).filter_mono nhdsWithin_le_nhds
  apply ge_of_tendsto (hcont.continuousAt.mono_left (show 𝓝[<] m ≤ 𝓝 m from nhdsWithin_le_nhds))
  filter_upwards [hnear, eventually_mem_nhdsWithin (a := m) (s := Iio m)] with d hd hdm
  refine (measure_mono ?_).trans (hopen d hd.le)
  intro X hX
  exact (mul_lt_mul_of_pos_right hdm hs).trans_le hX

/-- The variance-two law for weakly ordered pins is the common limit of all
strict approximations. It has the prescribed pins, strict order on the open
interval by `varianceTwo_weak_pin_strict_interior`, and the centered increment
bound by `dv_varianceTwoBridgeLaw_limit_abs_increment_tail` (Dauvergne–Virág,
Definition 2.2 and Lemma 3.2). -/
theorem existsUnique_varianceTwoBridgeLaw_weak_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (a b : Fin (n + 1) → ℝ) (ha : Monotone a) (hb : Monotone b) :
    ∃! P : ProbabilityMeasure Rows[n + 1, T],
      (∀ᵐ X ∂(P : Measure Rows[n + 1, T]),
        (∀ i, X i ⟨0, le_rfl, hT.le⟩ = a i) ∧ (∀ i, X i ⟨T, T.2, le_rfl⟩ = b i) ∧
        (∀ u : Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) → (u : ℝ) < T →
          StrictMono (fun i => X i u))) ∧
      (∀ (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z}),
        Tendsto (fun j => (x j).1) atTop (𝓝 a) →
        Tendsto (fun j => (y j).1) atTop (𝓝 b) →
        Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 P)) ∧
      (∀ (u v : Icc (0 : ℝ) (T : ℝ)), (u : ℝ) < v → ∀ (r : Fin (n + 1)) (m : ℝ), 0 < m →
        let h : ℝ := (v : ℝ) - u
        (P : Measure Rows[n + 1, T])
          {X | m * Real.sqrt h ≤ |X r v - X r u - (b r - a r) * h / T|} ≤
          ENNReal.ofReal (Real.exp ((2 + Real.log 4) * (n + 1 : ℝ) - m ^ 2 / 32))) := by
  -- Use the same vanishing positive rank spacing at both ends.
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let pins (p : Fin (n + 1) → ℝ) (hp : Monotone p) (j : ℕ) :
      {z : Fin (n + 1) → ℝ // StrictMono z} :=
    ⟨fun i => p i + ε j * (i : ℝ), strictMono_rank_spacing hp (hε j)⟩
  have ht (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
      Tendsto (fun j => (pins p hp j).1) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := p i)).add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (i : ℝ))
  let x := pins a ha
  let y := pins b hb
  obtain ⟨P, τ, hτ, hP⟩ :=
    exists_subseq_tendsto_varianceTwoBridgeLaw_of_tendsto_endpoints T hT x y (ht a ha) (ht b hb) id
  have hx := (ht a ha).comp hτ.tendsto_atTop
  have hy := (ht b hb).comp hτ.tendsto_atTop
  have hconv := fun a' b' ha' hb' =>
    tendsto_strictBridge_of_limit T hT (x ∘ τ) (y ∘ τ) a' b' hx hy ha' hb' hP
  -- The full canonical sequence now converges to the same law.
  have hcanonical := hconv x y (ht a ha) (ht b hb)
  have horder := varianceTwo_weak_pin_strict_interior T hT a b ha hb ε hε
    tendsto_one_div_add_atTop_nhds_zero_nat P hcanonical
  have hpins := ae_varianceTwoBridgeLaw_limit_endpoints T hT x y (ht a ha) (ht b hb) hcanonical
  refine ⟨P, ⟨?_, hconv, dv_varianceTwoBridgeLaw_limit_abs_increment_tail T hT x y
    (ht a ha) (ht b hb) hcanonical⟩, ?_⟩
  · filter_upwards [hpins, horder] with X hX hXorder
    exact ⟨hX.1, hX.2, hXorder⟩
  · intro Q hQ
    exact tendsto_nhds_unique (hQ.2.1 x y (ht a ha) (ht b hb)) hcanonical

/-- With strictly ascending pins, the common limit from
`existsUnique_varianceTwoBridgeLaw_weak_endpoints` is the actual strict
variance-two bridge by the constant approximation (Dauvergne–Virág,
Definition 2.2 and Lemma 2.5). -/
theorem tendsto_varianceTwoBridgeLaw_of_tendsto_strict_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    (a b : {z : Fin (n + 1) → ℝ // StrictMono z})
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 a.1))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 b.1)) :
    Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop (𝓝 (StrictBridge T hT a b)) :=
  tendsto_strictBridge_of_limit T hT (fun _ => a) (fun _ => b) x y
    tendsto_const_nhds tendsto_const_nhds hx hy tendsto_const_nhds

/-- When both pin vectors are constant, the common weak limit is the
variance-two affine image of the existing zero-pinned bridge. The witness and
its spaced approximation are `dvCoalescedBridge` and
`brownianCoalescedBridgePathLaw_tendsto` (Dauvergne–Virág, equation (2) and
Definition 2.2). -/
theorem tendsto_varianceTwoBridgeLaw_of_tendsto_coalesced_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : ℕ → {z : Fin (n + 1) → ℝ // StrictMono z})
    (a b : ℝ)
    (hx : Tendsto (fun j => (x j).1) atTop (𝓝 (fun _ => a)))
    (hy : Tendsto (fun j => (y j).1) atTop (𝓝 (fun _ => b))) :
    Tendsto (fun j => StrictBridge T hT (x j) (y j)) atTop
      (𝓝 ((dvCoalescedBridge (n + 1) T hT).map
        (fun X i => Real.sqrt 2 • X i + brownianBridgePath hT a b (ContinuousMap.const _ 0)))) := by
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let ε (j : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / ((j : ℝ) + 1), by change 0 < 1 / ((j : ℝ) + 1); positivity⟩
  let z (j : ℕ) (i : Fin (n + 1)) := (ε j : ℝ) * (i : ℝ)
  have hz (j : ℕ) : StrictMono (z j) := strictMono_spaced_start (ε j).2
  let pin (c : ℝ) (j : ℕ) : {z : Fin (n + 1) → ℝ // StrictMono z} :=
    ⟨fun i => s * z j i + c, fun _ _ hij =>
      add_lt_add_left (mul_lt_mul_of_pos_left (hz j hij) hs) c⟩
  have hpins (c : ℝ) : Tendsto (fun j => (pin c j).1) atTop (𝓝 (fun _ => c)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [zero_mul, mul_zero, zero_add] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (i : ℝ)).const_mul s).add_const c
  -- Use the very same entrance witness as the existing coalesced bridge.
  have hspace := tendsto_dvCoalescedBridge (n + 1) T hT
  have hε : Tendsto ε atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun j => (ε j).2⟩
  let L : ℕ → ProbabilityMeasure Rows[n + 1, T] := fun j =>
    ⟨orderedBrownianBridgeKernel T hT (z j) ⟨z j, hz j⟩,
      (orderedBrownianBridgeKernel_isMarkov T hT (z j) (hz j)).isProbabilityMeasure _⟩
  have hL : Tendsto L atTop (𝓝 (dvCoalescedBridge (n + 1) T hT)) := hspace.comp hε
  let F : Rows[n + 1, T] → Rows[n + 1, T] := fun X i =>
    s • X i + brownianBridgePath hT a b (ContinuousMap.const _ 0)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous L _ hL hF
  -- At every spacing, adding the common chord and scaling gives the actual strict law.
  have htransport (j : ℕ) : (L j).map F = StrictBridge T hT (pin a j) (pin b j) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (orderedBrownianBridgeKernel T hT (z j) ⟨z j, hz j⟩).map F =
      varianceTwoBridgeLaw T hT (pin a j) (pin b j)
    let S : Rows[n + 1, T] → Rows[n + 1, T] := fun X i => s • X i
    let R : Rows[n + 1, T] → Rows[n + 1, T] := fun X i =>
      X i + brownianBridgePath hT (a / s) (b / s) (ContinuousMap.const _ 0)
    have hS : Measurable S := by dsimp [S]; fun_prop
    have hR : Measurable R := by dsimp [R]; fun_prop
    have hSR : S ∘ R = F := by
      funext X i
      ext u
      let θ := ((u : ℝ) - 0) / ((T : ℝ) - 0)
      change s * (X i u + (0 - θ * 0 + a / s + θ * (b / s - a / s))) =
        s * X i u + (0 - θ * 0 + a + θ * (b - a))
      field_simp [hs.ne']
      ring
    have hdiv (c : ℝ) (i : Fin (n + 1)) : (pin c j).1 i / s = z j i + c / s := by
      change (s * z j i + c) / s = z j i + c / s
      rw [add_div, mul_comm s, mul_div_cancel_right₀ _ hs.ne']
    let y₁ : {z : Fin (n + 1) → ℝ // StrictMono z} := ⟨fun i => (pin b j).1 i / s,
      fun _ _ hij => div_lt_div_of_pos_right ((pin b j).2 hij) hs⟩
    have hy₁ : y₁ = ⟨fun i => z j i + b / s, fun _ _ hij => add_lt_add_left (hz j hij) _⟩ :=
      Subtype.ext (funext (hdiv b))
    rw [varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel]
    change (orderedBrownianBridgeKernel T hT (z j) ⟨z j, hz j⟩).map F =
      (orderedBrownianBridgeKernel T hT (fun i => (pin a j).1 i / s) y₁).map S
    rw [funext (hdiv a), hy₁]
    rw [← map_orderedBrownianBridgeKernel_add_common_chord T hT (z j) (z j) (hz j),
      Measure.map_map hS hR, hSR]
  exact tendsto_strictBridge_of_limit T hT (pin a) (pin b) x y
    (hpins a) (hpins b) hx hy (hmap.congr htransport)

end PathLaws.DL
