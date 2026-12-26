module

public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux3
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

@[expose] public section

namespace KPZErgodicity

section

open MeasureTheory ProbabilityTheory Filter Set
open AppendixC AppendixCExtension ErgodicTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

abbrev TupleBoundedIndex (n k : ℕ) :=
  {q : ↥GreensCDRP.strictTimeOrderedQuadruples // -(k : ℝ) ≤ q.1.1 ∧ q.1.2.2.1 ≤ k} ⊕
  (Fin n × {q : ℝ × ℝ × ℝ × ℝ // -(k : ℝ) ≤ q.1 ∧ q.1 ≤ k ∧
    -(k : ℝ) ≤ q.2.2.1 ∧ q.2.2.1 ≤ k})

def tupleBounded {n : ℕ} (k : ℕ) (p : TupleGamma n) : TupleBoundedIndex n k → ℝ
  | .inl q => p.1 q.1
  | .inr (i, q) => p.2 i q.1

def tupleBoundedS {n : ℕ} (k : ℕ) (p : TupleGammaS n (-(k : ℝ))) :
    TupleBoundedIndex n k → ℝ
  | .inl q => p.1 ⟨q.1.1, q.2.1, q.1.2⟩
  | .inr (i, q) => p.2 i ⟨q.1, q.2.1, q.2.2.2.1⟩

private theorem measurable_tupleBounded (n k : ℕ) : Measurable (tupleBounded (n := n) k) :=
  Measurable.of_eval fun
  | .inl q => (ContinuousMap.measurable_eval q.1).comp measurable_fst
  | .inr (i, q) => (ContinuousMap.measurable_eval q.1).comp ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_tupleBoundedS (n k : ℕ) : Measurable (tupleBoundedS (n := n) k) :=
  Measurable.of_eval fun
  | .inl _ => (ContinuousMap.measurable_eval _).comp measurable_fst
  | .inr (i, _) => (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd)

@[instance_reducible] def tupleBoundedField (n k : ℕ) : MeasurableSpace (TupleGamma n) :=
  MeasurableSpace.comap (tupleBounded k) inferInstance

private theorem tupleBounded_mono (n : ℕ) : Monotone (tupleBoundedField n) := by
  intro k l hkl
  have h : (k : ℝ) ≤ l := Nat.cast_le.mpr hkl
  let e : TupleBoundedIndex n k → TupleBoundedIndex n l
    | .inl q => .inl ⟨q.1, (neg_le_neg h).trans q.2.1, q.2.2.trans h⟩
    | .inr (i, q) => .inr (i, ⟨q.1, (neg_le_neg h).trans q.2.1, q.2.2.1.trans h,
      (neg_le_neg h).trans q.2.2.2.1, q.2.2.2.2.trans h⟩)
  have he : Measurable (fun (F : TupleBoundedIndex n l → ℝ) i => F (e i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hh := he.comp (comap_measurable (tupleBounded (n := n) l))
  apply Measurable.comap_le (f := tupleBounded k)
  convert hh using 1
  funext p j
  cases j <;> rfl

private theorem tupleBounded_join (n : ℕ) :
    (⨆ k, tupleBoundedField n k) = (inferInstance : MeasurableSpace (TupleGamma n)) := by
  apply le_antisymm (iSup_le fun k => (measurable_tupleBounded n k).comap_le)
  have hcoord (s t : ℝ) : ∃ k : ℕ, -(k : ℝ) ≤ s ∧ s ≤ k ∧ -(k : ℝ) ≤ t ∧ t ≤ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max |s| |t|)
    exact ⟨k, (abs_le.mp ((le_max_left _ _).trans hk.le)).1,
      (abs_le.mp ((le_max_left _ _).trans hk.le)).2,
      (abs_le.mp ((le_max_right _ _).trans hk.le)).1,
      (abs_le.mp ((le_max_right _ _).trans hk.le)).2⟩
  have hmk (k : ℕ) : Measurable[⨆ k, tupleBoundedField n k] (tupleBounded (n := n) k) :=
    (comap_measurable (tupleBounded (n := n) k)).mono (le_iSup (tupleBoundedField n) k) le_rfl
  have hG : Measurable[⨆ k, tupleBoundedField n k] (Prod.fst : TupleGamma n → _) := by
    let := ⨆ k, tupleBoundedField n k
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    obtain ⟨k, hs, _, _, ht⟩ := hcoord q.1.1 q.1.2.2.1
    exact (measurable_pi_apply (.inl ⟨q, hs, ht⟩)).comp (hmk k)
  have hC : Measurable[⨆ k, tupleBoundedField n k] (Prod.snd : TupleGamma n → _) := by
    let := ⨆ k, tupleBoundedField n k
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    obtain ⟨k, hq⟩ := hcoord q.1 q.2.2.1
    exact (measurable_pi_apply (.inr (i, ⟨q, hq⟩))).comp (hmk k)
  have hid : Measurable[⨆ k, tupleBoundedField n k] (id : TupleGamma n → TupleGamma n) := hG.prodMk hC
  exact fun A hA => hid hA

private theorem tupleBounded_past (M : SHEModel Ω) (n k : ℕ) :
    Measurable[(samplePast M k).prod inferInstance]
      (tupleBoundedS (n := n) k ∘ tupleJointS M (-(k : ℝ))) := by
  refine @Measurable.of_eval _ _ _ ((samplePast M k).prod inferInstance) _ _ fun j => ?_
  cases j with
  | inl q =>
    let f : State := normalize ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one,
      fun a h => by
        simp only [mul_one]
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp
          (by simpa only [neg_mul] using (integrable_exp_neg_mul_sq h).2)⟩
    have hg := (measurable_boundedWindowS_jointS M k).mono
      (history_le_sample_earlyField M (-(k : ℝ)) k) le_rfl
    have hp : Measurable[(samplePast M k).prod (inferInstance : MeasurableSpace (Fin n → State)),
        sampleProductField M (earlyField M k)] (fun p : TupleSample M n => (p.1, f)) := by
      apply Measurable.of_comap_le
      simp only [sampleProductField, earlyField, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      exact sup_le ((MeasurableSpace.comap_comp (f := Subtype.val)
        (g := Prod.fst)).symm.le.trans le_sup_left) measurable_const.comap_le
    exact (measurable_pi_apply (.inl q : BoundedWindowIndex k)).comp (hg.comp hp)
  | inr z =>
    obtain ⟨i, q⟩ := z
    have hg := (measurable_boundedWindowS_jointS M k).mono
      (history_le_sample_earlyField M (-(k : ℝ)) k) le_rfl
    have hp : Measurable[(samplePast M k).prod (inferInstance : MeasurableSpace (Fin n → State)),
        sampleProductField M (earlyField M k)] (fun p : TupleSample M n => (p.1, p.2 i)) := by
      apply Measurable.of_comap_le
      simp only [sampleProductField, earlyField, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      exact sup_le ((MeasurableSpace.comap_comp (f := Subtype.val)
        (g := Prod.fst)).symm.le.trans le_sup_left) ((measurable_pi_apply i).comp measurable_snd).comap_le
    exact (measurable_pi_apply (.inr q : BoundedWindowIndex k)).comp (hg.comp hp)

private theorem tuple_future_law_ext {n : ℕ} (P Q : Measure (TupleGamma n))
    [IsFiniteMeasure P] (h : ∀ r, P.map (tupleRestrictS r) = Q.map (tupleRestrictS r)) :
    P = Q := by
  let X (k : ℕ) := TupleGammaS n (-(k : ℝ))
  let e (γ : TupleGamma n) (k : ℕ) : X k := tupleRestrictS (-(k : ℝ)) γ
  have he : Measurable e := Measurable.of_eval fun k => (continuous_tupleRestrictS n _).measurable
  let L (F : Finset ℕ) := (P.map e).map (F.restrict (π := X))
  let (F : Finset ℕ) : IsFiniteMeasure (L F) := Measure.isFiniteMeasure_map _ _
  have hP : IsProjectiveLimit (P.map e) L := fun _ => rfl
  have hQ : IsProjectiveLimit (Q.map e) L := by
    intro F
    let W (p : X (F.sup id)) (i : F) : X i :=
      tupleRestrictST (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) i.2))) p
    have hm : Measurable W :=
      Measurable.of_eval fun i => (continuous_tupleRestrictST n _).measurable
    have href : F.restrict (π := X) ∘ e = W ∘ tupleRestrictS (-(F.sup id : ℕ) : ℝ) := rfl
    dsimp only [L]
    rw [Measure.map_map (Finset.measurable_restrict _) he,
      Measure.map_map (Finset.measurable_restrict _) he, href,
      ← Measure.map_map hm (continuous_tupleRestrictS _ _).measurable, ← h,
      Measure.map_map hm (continuous_tupleRestrictS _ _).measurable]
  have hcomap : MeasurableSpace.comap e inferInstance = (inferInstance : MeasurableSpace (TupleGamma n)) := by
    apply le_antisymm he.comap_le
    refine (tupleBounded_join n).symm.le.trans (iSup_le ?_)
    intro k
    have hmk : Measurable[MeasurableSpace.comap e inferInstance] (tupleBounded (n := n) k) := by
      have hf := (measurable_tupleBoundedS n k).comp
        ((measurable_pi_apply k).comp (comap_measurable e))
      convert hf using 1
      funext p j
      cases j <;> rfl
    exact hmk.comap_le
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap e (inferInstance : MeasurableSpace (∀ k, X k))] A := by
    rw [hcomap]
    exact hA
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  exact ((Measure.map_apply he hC).symm.trans (congrArg (fun ρ => ρ C) (hP.unique hQ))).trans
    (Measure.map_apply he hC)

private theorem tuple_event_time_mean (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass))
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (k : ℕ) (C : Set (TupleBoundedIndex n k → ℝ)) (hC : MeasurableSet C) :
    let A := tupleBounded k ⁻¹' C
    (∀ R : ℝ, 0 < R → IntegrableOn (fun u => η.real (A ∩ tupleTheta u ⁻¹' A)) (Icc 0 R)) ∧
    Tendsto (fun R : ℝ => R⁻¹ * ∫ u in Icc 0 R, η.real (A ∩ tupleTheta u ⁻¹' A)) atTop
      (𝓝 (η.real A * η.real A)) := by
  classical
  let A := tupleBounded k ⁻¹' C
  let a := C.indicator (fun _ => (1 : ℝ)) ∘ tupleBoundedS (n := n) k
  have ha : Measurable a := (measurable_const.indicator hC).comp (measurable_tupleBoundedS n k)
  have haB (p : TupleGammaS n (-(k : ℝ))) : |a p| ≤ 1 := abs_indicator_one C _
  have haPast : Measurable[(samplePast M k).prod inferInstance]
      (a ∘ tupleJointS M (-(k : ℝ))) :=
    (measurable_const.indicator hC).comp (tupleBounded_past M n k)
  have hkk : -(k : ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, hi, hlim⟩ := tuple_window_time_mean M μ S hS hSm hμ η hη
    (-(k : ℝ)) k hkk a a ha ha haB haB haPast
  have hA : MeasurableSet A := (measurable_tupleBounded n k) hC
  have haeq : a ∘ tupleRestrictS (-(k : ℝ)) = A.indicator (fun _ => (1 : ℝ)) := by
    have he (p : TupleGamma n) : tupleBoundedS k (tupleRestrictS (-(k : ℝ)) p) = tupleBounded k p := by
      funext j
      cases j <;> rfl
    funext p
    simp only [Function.comp_apply, a, he]
    by_cases hp : tupleBounded k p ∈ C <;> simp [A, hp]
  have htest (u : ℝ) :
      (∫ γ, a (tupleRestrictS (-(k : ℝ)) γ) *
        a (tupleRestrictS (-(k : ℝ)) (tupleTheta u γ)) ∂η) =
        η.real (A ∩ tupleTheta u ⁻¹' A) := by
    have hu : Measurable (tupleTheta (n := n) u) :=
      (continuous_tupleTheta n).measurable.comp (measurable_const.prodMk measurable_id)
    have he : (fun γ => a (tupleRestrictS (-(k : ℝ)) γ) *
          a (tupleRestrictS (-(k : ℝ)) (tupleTheta u γ))) =
        (A ∩ tupleTheta u ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
      funext p
      change (a ∘ tupleRestrictS (-(k : ℝ))) p *
        (a ∘ tupleRestrictS (-(k : ℝ))) (tupleTheta u p) = _
      rw [haeq]
      by_cases hp : p ∈ A <;> by_cases hq : tupleTheta u p ∈ A <;> simp [hp, hq]
    rw [he]
    exact integral_indicator_one (hA.inter (hA.preimage hu))
  have hval : (∫ γ, a (tupleRestrictS (-(k : ℝ)) γ) ∂η) = η.real A := by
    change (∫ γ, (a ∘ tupleRestrictS (-(k : ℝ))) γ ∂η) = _
    rw [haeq]
    exact integral_indicator_one hA
  simpa only [htest, hval] using And.intro hi hlim

private theorem tuple_corr_approx {n : ℕ} (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (A D : Set (TupleGamma n)) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (u : ℝ) (hu : MeasurePreserving (tupleTheta u) η η)
    (hInv : ∀ᵐ p ∂η, tupleTheta u p ∈ A ↔ p ∈ A) :
    |η.real A - η.real (D ∩ tupleTheta u ⁻¹' D)| ≤ 2 * η.real (symmDiff A D) := by
  have hsame : η (A ∩ tupleTheta u ⁻¹' A) = η A := by
    apply measure_congr
    filter_upwards [hInv] with p hp
    exact propext (show (p ∈ A ∧ tupleTheta u p ∈ A) ↔ p ∈ A from
      ⟨And.left, fun ha => ⟨ha, hp.mpr ha⟩⟩)
  have hsub : symmDiff (A ∩ tupleTheta u ⁻¹' A) (D ∩ tupleTheta u ⁻¹' D) ⊆
      symmDiff A D ∪ tupleTheta u ⁻¹' symmDiff A D := by
    intro p
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
    tauto
  calc
    _ = |η.real (A ∩ tupleTheta u ⁻¹' A) - η.real (D ∩ tupleTheta u ⁻¹' D)| := by
      simp only [Measure.real, hsame]
    _ ≤ η.real (symmDiff (A ∩ tupleTheta u ⁻¹' A) (D ∩ tupleTheta u ⁻¹' D)) :=
      abs_measureReal_sub_le_measureReal_symmDiff
        (hA.inter (hA.preimage hu.measurable)).nullMeasurableSet
        (hD.inter (hD.preimage hu.measurable)).nullMeasurableSet
    _ ≤ η.real (symmDiff A D ∪ tupleTheta u ⁻¹' symmDiff A D) := measureReal_mono hsub
    _ ≤ η.real (symmDiff A D) + η.real (tupleTheta u ⁻¹' symmDiff A D) :=
      measureReal_union_le _ _
    _ = _ := by rw [hu.measureReal_preimage (hA.symmDiff hD).nullMeasurableSet, two_mul]

/-- The joint tuple extension in pr:bfP3(b) and thm:inv-n.ii is stationary and
ergodic for time translation. -/
theorem tuple_extension_ergodic (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass))
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r)) :
    (∀ u, MeasurePreserving (tupleTheta u) η η) ∧
    ∀ A : Set (TupleGamma n), MeasurableSet A →
      (∀ u : ℝ, ∀ᵐ γ ∂η, tupleTheta u γ ∈ A ↔ γ ∈ A) → η A = 0 ∨ η A = 1 := by
  have hpres (u : ℝ) : MeasurePreserving (tupleTheta u) η η := by
    have hu : Measurable (tupleTheta (n := n) u) :=
      (continuous_tupleTheta n).measurable.comp (measurable_const.prodMk measurable_id)
    exact ⟨hu, tuple_future_law_ext _ _ (tuple_shift_preserving M μ η hη u)⟩
  refine ⟨hpres, fun A hA hInv => ?_⟩
  have hzero : |η.real A - η.real A * η.real A| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra! hpos
    let ε := |η.real A - η.real A * η.real A| / 2
    have hε : 0 < ε := half_pos hpos
    -- Approximate the invariant event by one bounded-window event.
    have hε' : 0 < ε / 4 := by positivity
    obtain ⟨k, D, hD, hclose⟩ := PathLaws.approximate_increasing_fields η
      (tupleBoundedField n) (tupleBounded_mono n)
      (fun k => (measurable_tupleBounded n k).comap_le) A
      ((tupleBounded_join n).symm ▸ hA) (ENNReal.ofReal_pos.mpr hε')
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
    let D := tupleBounded k ⁻¹' C
    have hD' : MeasurableSet D := (measurable_tupleBounded n k) hC
    let d := η.real (symmDiff A D)
    have hd : d < ε / 4 := ((ENNReal.toReal_lt_toReal (measure_ne_top η _)
      ENNReal.ofReal_ne_top).mpr hclose).trans_eq (ENNReal.toReal_ofReal hε'.le)
    obtain ⟨hi, hmean⟩ := tuple_event_time_mean M μ S hS hSm hμ η hη k C hC
    let f (u : ℝ) := η.real (D ∩ tupleTheta u ⁻¹' D)
    have herr (u : ℝ) : |η.real A - f u| ≤ 2 * d :=
      tuple_corr_approx η A D hA hD' u (hpres u) (hInv u)
    have havg (R : ℝ) (hR : 0 < R) : |η.real A - R⁻¹ * ∫ u in Icc 0 R, f u| ≤ 2 * d := by
      have hnorm := norm_integral_le_of_norm_le_const
        (μ := volume.restrict (Icc 0 R)) (f := fun u => η.real A - f u)
        (C := 2 * d) (ae_of_all _ herr)
      simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hR.le,
        sub_zero, Real.norm_eq_abs] at hnorm
      have hconst : (∫ _ in Icc 0 R, η.real A) = R * η.real A := by
        rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hR.le,
          sub_zero, smul_eq_mul]
      have he : η.real A - R⁻¹ * (∫ u in Icc 0 R, f u) =
          R⁻¹ * (∫ u in Icc 0 R, (η.real A - f u)) := by
        rw [integral_sub (integrable_const _) (hi R hR), hconst, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hR.ne', one_mul]
      rw [he, abs_mul, abs_of_pos (inv_pos.mpr hR)]
      exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hR.le)).trans_eq (by field_simp)
    have hlim : Tendsto (fun R : ℝ => |η.real A - R⁻¹ * ∫ u in Icc 0 R, f u|) atTop
        (𝓝 |η.real A - η.real D * η.real D|) :=
      (tendsto_const_nhds.sub hmean).abs
    have hdiff : |η.real A - η.real D * η.real D| ≤ 2 * d :=
      le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => havg R hR)
    have hsq : |η.real D * η.real D - η.real A * η.real A| ≤ 2 * d := by
      have hsub := abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hD'.nullMeasurableSet
        (μ := η)
      rw [abs_sub_comm] at hsub
      rw [show η.real D * η.real D - η.real A * η.real A =
        (η.real D - η.real A) * (η.real D + η.real A) by ring,
        abs_mul, abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
      exact (mul_le_mul hsub (add_le_add measureReal_le_one measureReal_le_one)
        (add_nonneg measureReal_nonneg measureReal_nonneg) ENNReal.toReal_nonneg).trans_eq (by ring)
    have htri := abs_sub_le (η.real A) (η.real D * η.real D) (η.real A * η.real A)
    dsimp only [ε] at hd
    linarith only [hd, htri, hdiff, hsq, hpos]
  have heq := abs_eq_zero.mp hzero
  have hprod : η.real A * (η.real A - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff (η A)).mp h).resolve_right (measure_ne_top _ _))
  · right
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    rw [ENNReal.toReal_one]
    exact sub_eq_zero.mp h



/-- The countable projective extension in `pr:bfP3(a)` on the carrier of
`thm:inv-n.ii`. The scalar gluing homeomorphism glues each cocycle and the common Green field. -/
theorem exists_tuple_future_window_law {n : ℕ} (L : ∀ r : ℝ, Measure (TupleGammaS n r))
    (hprob : ∀ r, IsProbabilityMeasure (L r))
    (hcons : ∀ r t : ℝ, ∀ h : r ≤ t, (L r).map (tupleRestrictST h) = L t) :
    ∃ η : Measure (TupleGamma n), IsProbabilityMeasure η ∧
      ∀ r, η.map (tupleRestrictS r) = L r := by
  classical
  let X (k : ℕ) := TupleGammaS n (-(k : ℝ))
  let (k : ℕ) : PolishSpace (X k) := by dsimp [X, TupleGammaS]; constructor
  let (r : ℝ) : IsProbabilityMeasure (L r) := hprob r
  have hle {j k : ℕ} (h : j ≤ k) : -(k : ℝ) ≤ -(j : ℝ) :=
    neg_le_neg (Nat.cast_le.mpr h)
  let W (F : Finset ℕ) (p : X (F.sup id)) : ∀ j : F, X j :=
    fun j => tupleRestrictST (hle (Finset.le_sup (f := id) j.2)) p
  have hW (F : Finset ℕ) : Measurable (W F) :=
    Measurable.of_eval fun _ => (continuous_tupleRestrictST n _).measurable
  let Ξ (F : Finset ℕ) := (L (-(F.sup id : ℕ) : ℝ)).map (W F)
  let (F : Finset ℕ) : IsProbabilityMeasure (Ξ F) :=
    (Measure.isProbabilityMeasure_map_iff (hW F).aemeasurable).2 inferInstance
  -- Every finite family is read from its earliest cut.
  have hΞ : IsProjectiveMeasureFamily (α := X) Ξ := by
    intro I J hJI
    change (L _).map (W J) = ((L _).map (W I)).map (Finset.restrict₂ hJI)
    rw [← hcons _ _ (hle (Finset.sup_mono (f := id) hJI)),
      Measure.map_map (hW J) (continuous_tupleRestrictST n _).measurable,
      Measure.map_map (show Measurable (Finset.restrict₂ (π := X) hJI) from
        Measurable.of_eval fun _ => measurable_pi_apply _) (hW I)]
    rfl
  obtain ⟨θ, ⟨hθp, hθ⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ℕ X Ξ hΞ
  let := hθp
  let E : Set (∀ k, X k) := {p | ∀ k, tupleRestrictST (hle (Nat.le_succ k)) (p (k+1)) = p k}
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun
      ((continuous_tupleRestrictST n _).measurable.comp (measurable_pi_apply (k+1)))
      (measurable_pi_apply k)
  have hfull : ∀ᵐ p ∂θ, p ∈ E := by
    apply ae_all_iff.mpr
    intro k
    let F : Finset ℕ := {k, k+1}
    let A : Set (∀ j : F, X j) := {p |
      tupleRestrictST (hle (Nat.le_succ k)) (p ⟨k+1, by simp [F]⟩) = p ⟨k, by simp [F]⟩}
    have hA : MeasurableSet A := measurableSet_eq_fun
      ((continuous_tupleRestrictST n _).measurable.comp (measurable_pi_apply _))
      (measurable_pi_apply _)
    have hm : Measurable (F.restrict (π := X)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    apply (ae_map_iff hm.aemeasurable hA).mp
    rw [hθ F]
    exact (ae_map_iff (hW F).aemeasurable hA).mpr (ae_of_all _ fun _ => rfl)
  let K : Measure E := θ.comap Subtype.val
  have he := MeasurableEmbedding.subtype_coe hE
  have hmem : ∀ᵐ p ∂θ, p ∈ Set.range (Subtype.val : E → _) := by
    rw [Subtype.range_coe]
    exact hfull
  let : IsProbabilityMeasure K := he.isProbabilityMeasure_comap hmem
  have hK : K.map Subtype.val = θ :=
    (he.map_comap θ).trans (Measure.restrict_eq_self_of_ae_mem hmem)
  obtain ⟨e, heval⟩ := compatible_windows_homeomorph
  let pack (i : Option (Fin n)) (p : E) : CompatibleWindows :=
    ⟨fun k => ((p.1 k).1, i.elim 0 (p.1 k).2),
      fun k => by
        cases i with
        | none =>
          exact Prod.ext (congrArg (fun z : X k => z.1) (p.2 k)) (by ext; rfl)
        | some i => exact congrArg (fun z : X k => (z.1, z.2 i)) (p.2 k)⟩
  have hpack (i : Option (Fin n)) : Measurable (pack i) := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro k
    have hk : Measurable (fun p : E => p.1 k) :=
      (measurable_pi_apply k).comp measurable_subtype_coe
    exact hk.fst.prodMk (by cases i with
      | none => exact measurable_const
      | some i => exact (measurable_pi_apply i).comp hk.snd)
  let G (p : E) : TupleGamma n := ((e.symm (pack none p)).1, fun i => (e.symm (pack (some i) p)).2)
  have hG : Measurable G := (measurable_fst.comp (e.symm.measurable.comp (hpack none))).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (e.symm.measurable.comp (hpack (some i))))
  refine ⟨K.map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance, ?_⟩
  have hnat (k : ℕ) : (K.map G).map (tupleRestrictS (-(k : ℝ))) = L (-(k : ℝ)) := by
    have hg (p : E) : tupleRestrictS (-(k : ℝ)) (G p) = p.1 k := by
      have hh (u : CompatibleWindows) : restrictS (-(k : ℝ)) (e.symm u) = u.1 k := by
        rw [← heval, e.apply_symm_apply]
      apply Prod.ext
      · exact congrArg (fun z : GammaS (-(k : ℝ)) => z.1) (hh (pack none p))
      · exact funext fun i => congrArg (fun z : GammaS (-(k : ℝ)) => z.2) (hh (pack (some i) p))
    rw [Measure.map_map (continuous_tupleRestrictS _ _).measurable hG,
      show tupleRestrictS (-(k : ℝ)) ∘ G = (fun p => p k) ∘ Subtype.val from funext hg,
      ← Measure.map_map (measurable_pi_apply _) he.measurable, hK]
    let F : Finset ℕ := {k}
    let H (p : ∀ j : F, X j) := p ⟨k, by simp [F]⟩
    have hH : Measurable H := measurable_pi_apply _
    have hF : Measurable (F.restrict (π := X)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [show (fun p : ∀ j, X j => p k) = H ∘ F.restrict from rfl,
      ← Measure.map_map hH hF, hθ F, Measure.map_map hH (hW F)]
    exact hcons _ _ (hle (Finset.le_sup (f := id) (by simp [F] : k ∈ F)))
  intro r
  obtain ⟨k, hk⟩ := exists_nat_gt (-r)
  have hr : -(k : ℝ) ≤ r := by linarith
  rw [← hcons _ _ hr, ← hnat k, Measure.map_map (continuous_tupleRestrictST n hr).measurable
    (continuous_tupleRestrictS _ _).measurable]
  rfl
local instance tupleAux4SignedCocycleMeasurable : MeasurableSpace SignedCocycle := signedCocycleSigma

-- The same cut calculation used for b419 gives the consistency in pr:bfP3(a).
/-- Stationary tuple restart laws are consistent under restriction of future windows, as in `pr:bfP3(a)`. -/
theorem tuple_window_consistency {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass))
    (r t : ℝ) (hrt : r ≤ t) :
    (((sampleProbability M).prod μ).map (tupleJointS M r)).map (tupleRestrictST hrt) =
      ((sampleProbability M).prod μ).map (tupleJointS M t) := by
  let := (sample_probability_provider M).2.1
  let P := (sampleProbability M).prod μ
  let Z := tupleSols M (n := n) r ⟨t, hrt⟩
  let W (p : TupleSample M n) := tupleJointS M t (p.1, Z p)
  have hstat := stationary_tuple_sols_preserving M μ S hS hSm hμ r t hrt
  have hW : Measurable W :=
    (tupleJointS_measurable M t n).comp (measurable_fst.prodMk hstat.measurable)
  rw [Measure.map_map (continuous_tupleRestrictST n hrt).measurable (tupleJointS_measurable M r n),
    Measure.map_congr (tupleJointS_restart M μ r t hrt)]
  change P.map W = P.map (tupleJointS M t)
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (P.map W).real A = (P.map (tupleJointS M t)).real A
  obtain ⟨hi, hread⟩ := PathLaws.readout_law_real P (tupleJointS M t) (tupleJointS_measurable M t n) A hA
  rw [(PathLaws.readout_law_real P W hW A hA).2, hread]
  let F := A.indicator (fun _ : TupleGammaS n t => (1 : ℝ)) ∘ tupleJointS M t
  have hF : Measurable F := (measurable_const.indicator hA).comp (tupleJointS_measurable M t n)
  have hFcut : Measurable[(sampleFuture M t).prod inferInstance] F :=
    (measurable_const.indicator hA).comp (tupleJointS_future M t n)
  have hcut := (sample_cut_mean M μ t Z (tupleSols_past M r t hrt) F hFcut
    ⟨1, fun p => abs_indicator_one A (tupleJointS M t p)⟩).2.2
  let ψ (f : Fin n → State) := ∫ ω, F (ω, f) ∂sampleProbability M
  change (∫ p, F (p.1, Z p) ∂P) = ∫ p, F p ∂P
  rw [hcut]
  change (∫ p, ψ (Z p) ∂P) = ∫ p, F p ∂P
  have hψ : Measurable ψ := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hmean := integral_map (μ := P) hstat.measurable.aemeasurable hψ.aestronglyMeasurable
  change (∫ f, ψ f ∂P.map Z) = ∫ p, ψ (Z p) ∂P at hmean
  exact hmean.symm.trans ((congrArg (fun ρ => ∫ f, ψ f ∂ρ) hstat.map_eq).trans
    (integral_prod_symm _ hi).symm)


end
end KPZErgodicity
