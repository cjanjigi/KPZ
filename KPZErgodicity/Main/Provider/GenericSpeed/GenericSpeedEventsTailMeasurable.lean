module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericUpperSpeedEvent
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The evaluation at a time before the cut is measurable for the past σ-algebra
in the definition `genericPathPast`, used in `harmonic`. -/
private theorem genericPathPast_measurable_eval (r u : ℝ) (hu : u ≤ r) :
    @Measurable _ _ (genericPathPast r) _ (fun X : C(ℝ, ℝ) => X u) := by
  exact (measurable_pi_apply (X := fun _ : Set.Iic r => ℝ) (⟨u, hu⟩ : Set.Iic r)).comp (comap_measurable _)

/-- A closed comparison for a continuous function on a negative half-line is
checked at rational times; this is the countable reduction used for `harmonic`. -/
private theorem generic_speed_rational_lower (f : ℝ → ℝ) (c a : ℝ) (hc : c ≤ 0)
    (hf : ∀ t < 0, ContinuousAt f t) :
    (∀ q : ℚ, (q : ℝ) < c → a ≤ f q) ↔ ∀ t : ℝ, t < c → a ≤ f t := by
  constructor
  · intro h t ht
    obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto t
    have hft : ContinuousAt f t := hf t (lt_of_lt_of_le ht hc)
    apply ge_of_tendsto (hft.tendsto.comp hlim)
    exact Filter.Eventually.of_forall fun n => h (u n) (lt_trans (hu n) ht)
  · intro h q hq
    exact h q hq

/-- A closed upper comparison on a negative half-line is determined by rational
times, as in the countable reduction for `harmonic`. -/
private theorem generic_speed_rational_upper (f : ℝ → ℝ) (c a : ℝ) (hc : c ≤ 0)
    (hf : ∀ t < 0, ContinuousAt f t) :
    (∀ q : ℚ, (q : ℝ) < c → f q ≤ a) ↔ ∀ t : ℝ, t < c → f t ≤ a := by
  have h := generic_speed_rational_lower (fun t => -f t) c (-a) hc
    (fun t ht => (hf t ht).neg)
  simpa only [neg_le_neg_iff] using h

private theorem eventually_backwardPolymerTimeFilter_zero_iff (r : ℝ) (hr : r < 0)
    {p : ℝ → Prop} :
    (∀ᶠ t : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0, p t.1) ↔
      ∃ n : ℕ, ∀ t : ℝ, t < r - n → p t := by
  -- The cuts r - n are cofinal among all strict real past cuts.
  rw [backwardPolymerTimeFilter, (atBot_basis_Iio.comap
    (Subtype.val : BackwardPolymerTime 0 → ℝ)).eventually_iff]
  constructor
  · rintro ⟨c, -, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r - c)
    refine ⟨n, fun t ht => ?_⟩
    have ht0 : t < 0 := ht.trans_le ((sub_le_self _ (Nat.cast_nonneg n)).trans hr.le)
    exact hc (x := ⟨t, ht0.le, ht0⟩) (ht.trans (sub_lt_comm.mp hn))
  · rintro ⟨n, hn⟩
    exact ⟨r - n, trivial, fun {t} ht => hn t.1 ht⟩

private theorem continuousAt_generic_speed (X : C(ℝ, ℝ)) (t : ℝ) (ht : t < 0) :
    ContinuousAt (fun u : ℝ => X u / u) t :=
  X.continuous.continuousAt.div continuousAt_id ht.ne

private theorem genericLowerSpeedEvent_eq_iInter (lam r : ℝ) (hr : r < 0) :
    genericLowerSpeedEvent lam =
      ⋂ a : {a : ℚ // ((a : ℝ) : EReal) < -(lam : EReal)}, ⋃ n : ℕ,
        ⋂ q : {q : ℚ // (q : ℝ) < r - n},
          {X : C(ℝ, ℝ) | ((a : ℚ) : ℝ) ≤ X (q : ℝ) / (q : ℝ)} := by
  ext X
  simp only [genericLowerSpeedEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  -- A lower bound on the liminf gives eventual bounds at all smaller thresholds.
  rw [genericSpeedLiminf, le_liminf_iff']
  have hthreshold (a : ℚ) :
      (∀ᶠ t : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0,
        ((a : ℝ) : EReal) ≤ ((X t.1 / t.1 : ℝ) : EReal)) ↔
      ∃ n : ℕ, ∀ q : {q : ℚ // (q : ℝ) < r - n}, (a : ℝ) ≤ X (q : ℝ) / (q : ℝ) := by
    simp only [EReal.coe_le_coe_iff, Subtype.forall]
    rw [eventually_backwardPolymerTimeFilter_zero_iff r hr (p := fun t => (a : ℝ) ≤ X t / t)]
    apply exists_congr
    intro n
    have hcut : r - (n : ℝ) ≤ 0 := (sub_le_self _ (Nat.cast_nonneg n)).trans hr.le
    -- Continuity extends the rational tests to the entire negative half-line.
    exact (generic_speed_rational_lower (fun t => X t / t) (r - n) a hcut
      (continuousAt_generic_speed X)).symm
  refine ⟨fun h a => (hthreshold a).mp (h _ a.2), ?_⟩
  -- Rational thresholds recover every strict extended-real threshold.
  intro h b hb
  obtain ⟨a, hba, ha⟩ := EReal.exists_rat_btwn_of_lt hb
  exact ((hthreshold a).mpr (h ⟨a, ha⟩)).mono fun _ ht => hba.le.trans ht

private theorem genericUpperSpeedEvent_eq_iInter (lam r : ℝ) (hr : r < 0) :
    genericUpperSpeedEvent lam =
      ⋂ a : {a : ℚ // -(lam : EReal) < ((a : ℝ) : EReal)}, ⋃ n : ℕ,
        ⋂ q : {q : ℚ // (q : ℝ) < r - n},
          {X : C(ℝ, ℝ) | X (q : ℝ) / (q : ℝ) ≤ ((a : ℚ) : ℝ)} := by
  ext X
  simp only [genericUpperSpeedEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  -- An upper bound on the limsup gives eventual bounds at all larger thresholds.
  rw [genericSpeedLimsup, limsup_le_iff']
  have hthreshold (a : ℚ) :
      (∀ᶠ t : BackwardPolymerTime 0 in backwardPolymerTimeFilter 0,
        ((X t.1 / t.1 : ℝ) : EReal) ≤ ((a : ℝ) : EReal)) ↔
      ∃ n : ℕ, ∀ q : {q : ℚ // (q : ℝ) < r - n}, X (q : ℝ) / (q : ℝ) ≤ (a : ℝ) := by
    simp only [EReal.coe_le_coe_iff, Subtype.forall]
    rw [eventually_backwardPolymerTimeFilter_zero_iff r hr (p := fun t => X t / t ≤ (a : ℝ))]
    apply exists_congr
    intro n
    have hcut : r - (n : ℝ) ≤ 0 := (sub_le_self _ (Nat.cast_nonneg n)).trans hr.le
    -- Continuity extends the rational tests to the entire negative half-line.
    exact (generic_speed_rational_upper (fun t => X t / t) (r - n) a hcut
      (continuousAt_generic_speed X)).symm
  refine ⟨fun h a => (hthreshold a).mp (h _ a.2), ?_⟩
  -- Rational thresholds recover every strict extended-real threshold.
  intro h b hb
  obtain ⟨a, ha, hab⟩ := EReal.exists_rat_btwn_of_lt hb
  exact ((hthreshold a).mpr (h ⟨a, ha⟩)).mono fun _ ht => ht.trans hab.le

/-- The lower and upper limiting-speed events are measurable in the past tail
σ-algebra, as used in `harmonic` for the events of `defA` and `b<bla`. -/
theorem generic_speed_events_tail_measurable_provider (lam : ℝ) :
    @MeasurableSet _ genericPathTail (genericLowerSpeedEvent lam) ∧
    @MeasurableSet _ genericPathTail (genericUpperSpeedEvent lam) := by
  have hPast (r : ℝ) (hr : r < 0) :
      @MeasurableSet _ (genericPathPast r) (genericLowerSpeedEvent lam) ∧
      @MeasurableSet _ (genericPathPast r) (genericUpperSpeedEvent lam) := by
    let _ : MeasurableSpace C(ℝ, ℝ) := genericPathPast r
    -- Each rational test uses a measurable evaluation before the past cut.
    have hspeed (q : ℚ) (hq : (q : ℝ) ≤ r) :
        Measurable (fun X : C(ℝ, ℝ) => X (q : ℝ) / (q : ℝ)) :=
      (genericPathPast_measurable_eval r q hq).div_const _
    have htime (n : ℕ) {q : ℚ} (hq : (q : ℝ) < r - n) : (q : ℝ) ≤ r :=
      hq.le.trans (sub_le_self _ (Nat.cast_nonneg n))
    -- Countable intersections and unions preserve measurability at this cut.
    rw [genericLowerSpeedEvent_eq_iInter lam r hr, genericUpperSpeedEvent_eq_iInter lam r hr]
    exact ⟨.iInter fun _ => .iUnion fun n => .iInter fun q =>
        measurableSet_le measurable_const (hspeed q (htime n q.2)),
      .iInter fun _ => .iUnion fun n => .iInter fun q =>
        measurableSet_le (hspeed q (htime n q.2)) measurable_const⟩
  -- The tail σ-algebra is the infimum of the past σ-algebras.
  exact ⟨MeasurableSpace.measurableSet_iInf.mpr fun r => (hPast r.1 r.2).1,
    MeasurableSpace.measurableSet_iInf.mpr fun r => (hPast r.1 r.2).2⟩

end KPZErgodicity

end
