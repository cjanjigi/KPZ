module

public import PathLaws.Measure.CommonMarginalTrajectory
public import PathLaws.Measure.FiniteOverlapCoupling
public import PathLaws.Measure.OrderedPathCouplingAux
public import PathLaws.Measure.ProbabilityContinuityPartition
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Almost sure convergence from common-marginal pair laws -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PathLaws

/-- The finite-label overlap coupling lifts to the original probability laws while
preserving every diagonal label mass, by `exists_finite_overlap_measure_coupling`
and `exists_joint_observation_coupling_lift`. -/
theorem exists_coupling_with_label_overlap {S I : Type*}
    [MeasurableSpace S] [StandardBorelSpace S]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : S → I) (hf : Measurable f) :
    ∃ Γ : Measure (S × S), IsProbabilityMeasure Γ ∧ Γ.fst = P ∧ Γ.snd = Q ∧
      ∀ i, Γ.map (Prod.map f f) {(i, i)} =
        ENNReal.ofReal (min ((P.map f) {i}).toReal ((Q.map f) {i}).toReal) := by
  -- Couple the finite observation laws with their maximal diagonal masses.
  obtain ⟨π, hπ, hfst, hsnd, hdiag⟩ :=
    Measure.exists_finite_overlap_measure_coupling (P.map f) (Q.map f)
  let : IsProbabilityMeasure π := hπ
  -- Lift the whole joint observation law, retaining both original marginals.
  obtain ⟨Γ, hΓ, hΓfst, hΓsnd, hmap⟩ :=
    exists_joint_observation_coupling_lift P Q hf hf π hfst hsnd
  refine ⟨Γ, hΓ, hΓfst, hΓsnd, ?_⟩
  intro i
  rw [hmap]
  exact hdiag i

/-- Pair laws with a common first marginal and summable distance failures glue to a
trajectory converging almost surely, by `exists_commonMarginal_trajectory` and
`ae_eventually_notMem`. -/
theorem exists_commonMarginal_trajectory_ae_tendsto {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S] [Nonempty S]
    (P : Measure S) [IsProbabilityMeasure P]
    (Γ : ℕ → Measure (S × S)) [∀ n, IsProbabilityMeasure (Γ n)]
    (hΓ : ∀ n, (Γ n).fst = P) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hsum : (∑' n, Γ n {p | ε n < dist p.2 p.1}) ≠ ∞) :
    ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => (x 0, x (n + 1))) = Γ n) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0)) := by
  -- Glue the prescribed pair laws along their common first marginal.
  obtain ⟨μ, hμ, hpair⟩ := exists_commonMarginal_trajectory P Γ hΓ
  refine ⟨μ, hμ, hpair, ?_⟩
  -- The trajectory failure events have the same masses as the pair events.
  have hm (n : ℕ) : MeasurableSet {p : S × S | ε n < dist p.2 p.1} :=
    (isOpen_lt continuous_const (continuous_snd.dist continuous_fst)).measurableSet
  have hfinite : (∑' n, μ {x | ε n < dist (x (n + 1)) (x 0)}) ≠ ∞ := by
    have heq (n : ℕ) : μ {x | ε n < dist (x (n + 1)) (x 0)} =
        Γ n {p | ε n < dist p.2 p.1} := by
      rw [← hpair n, Measure.map_apply (by fun_prop) (hm n)]
      rfl
    simpa only [heq] using hsum
  -- Borel–Cantelli gives eventual avoidance, and the tolerances tend to zero.
  filter_upwards [ae_eventually_notMem hfinite] with x hx
  refine Metric.tendsto_nhds.2 (fun δ hδ => ?_)
  have he : ∀ᶠ n in atTop, ε n < δ := (tendsto_order.1 hε).2 δ hδ
  filter_upwards [hx, he] with n hn hne
  exact (le_of_not_gt hn).trans_lt hne

/-- In the coupling step before DOV L:sheet-lem, weak convergence eventually gives
pair laws with arbitrarily small probability of exceeding a fixed positive distance. -/
theorem eventually_exists_coupling_dist_failure_le {S : Type*} [MetricSpace S]
    [PolishSpace S] [CompleteSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ProbabilityMeasure S} {Pseq : ℕ → ProbabilityMeasure S}
    (hP : Tendsto Pseq atTop (𝓝 P)) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ Γ : Measure (S × S), IsProbabilityMeasure Γ ∧
      Γ.fst = (P : Measure S) ∧ Γ.snd = (Pseq n : Measure S) ∧
      Γ {p | ε < dist p.2 p.1} ≤ η := by
  classical
  -- Use a continuity labeling whose exceptional mass leaves strict slack.
  obtain ⟨δ, hδ, hδη⟩ := exists_between hη
  obtain ⟨k, f, bad, hf, hbad, hdiam, _, hconv⟩ :=
    exists_finite_continuity_labeling hP hε hδ
  let good := (Finset.univ : Finset (Fin k → Bool)).erase bad
  let E (i : Fin k → Bool) := Prod.map f f ⁻¹' ({(i, i)} : Set ((Fin k → Bool) × (Fin k → Bool)))
  let F : Set (S × S) := {p | ε < dist p.2 p.1}
  have hmF : MeasurableSet F :=
    (isOpen_lt continuous_const (continuous_snd.dist continuous_fst)).measurableSet
  have hm : Measurable (Prod.map f f) :=
    (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  -- The lift prescribes the mass of each diagonal event in the original pair space.
  let b i := (P : Measure S) (f ⁻¹' {i})
  let a n i := (Pseq n : Measure S) (f ⁻¹' {i})
  let D n := ∑ i ∈ good, ENNReal.ofReal (min (b i).toReal (a n i).toReal)
  have hmass n : ∃ Γ : Measure (S × S), IsProbabilityMeasure Γ ∧
      Γ.fst = (P : Measure S) ∧ Γ.snd = (Pseq n : Measure S) ∧
      ∀ i, Γ (E i) = ENNReal.ofReal (min (b i).toReal (a n i).toReal) := by
    obtain ⟨Γ, hΓ, hfst, hsnd, hdiag⟩ :=
      exists_coupling_with_label_overlap (P : Measure S) (Pseq n : Measure S) f hf
    refine ⟨Γ, hΓ, hfst, hsnd, fun i => ?_⟩
    rw [← Measure.map_apply hm (measurableSet_singleton (i, i)), hdiag,
      Measure.map_apply hf (measurableSet_singleton i),
      Measure.map_apply hf (measurableSet_singleton i)]
  -- The finite diagonal sum converges to the mass outside the exceptional fiber.
  have hlim : Tendsto D atTop (𝓝 (∑ i ∈ good, b i)) := by
    apply tendsto_finsetSum
    intro i _
    have hb : b i ≠ ∞ := measure_ne_top _ _
    have h : Tendsto (fun n => ENNReal.ofReal (min (b i).toReal (a n i).toReal)) atTop
        (𝓝 (ENNReal.ofReal (min (b i).toReal (b i).toReal))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.min ((ENNReal.tendsto_toReal hb).comp (hconv i)))
    simpa [ENNReal.ofReal_toReal hb] using h
  have hgood : (∑ i ∈ good, b i) = (P : Measure S) (f ⁻¹' {bad})ᶜ := by
    dsimp [b]
    rw [sum_measure_preimage_singleton _ (fun j _ => hf (measurableSet_singleton j))]
    congr 1
    ext x
    simp [good]
  rw [hgood] at hlim
  have hone := measure_add_measure_compl (μ := (P : Measure S))
    (hf (measurableSet_singleton bad))
  rw [measure_univ] at hone
  have hslack : 1 < η + (P : Measure S) (f ⁻¹' {bad})ᶜ := by
    rw [← hone]
    exact (ENNReal.add_lt_add_iff_right (measure_ne_top _ _)).2 (hbad.trans_lt hδη)
  have hevent : ∀ᶠ n in atTop, 1 < η + D n :=
    (tendsto_order.1 (tendsto_const_nhds.add hlim)).1 1 hslack
  filter_upwards [hevent] with n hn
  obtain ⟨Γ, hΓ, hfst, hsnd, hdiag⟩ := hmass n
  let : IsProbabilityMeasure Γ := hΓ
  refine ⟨Γ, hΓ, hfst, hsnd, ?_⟩
  -- Distinct diagonal labels give disjoint events, each contained in the good distance event.
  have hdisj : Set.PairwiseDisjoint (↑good) E := by
    intro i _ j _ hij
    apply Set.disjoint_left.2
    intro p hi hj
    have hi' : Prod.map f f p = (i, i) := hi
    have hj' : Prod.map f f p = (j, j) := hj
    exact hij (congrArg Prod.fst (hi'.symm.trans hj'))
  have hsub : (⋃ i ∈ good, E i) ⊆ Fᶜ := by
    intro p hp
    obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 hp
    have hp' : Prod.map f f p = (i, i) := hp
    exact not_lt_of_ge (hdiam i (Finset.mem_erase.1 hi).1 p.2 p.1
      (congrArg Prod.snd hp') (congrArg Prod.fst hp')).le
  have hbound : D n ≤ Γ Fᶜ := by
    calc
      D n = Γ (⋃ i ∈ good, E i) := by
        rw [measure_biUnion_finset hdisj (fun i _ => hm (measurableSet_singleton (i, i)))]
        simp only [hdiag, D]
      _ ≤ Γ Fᶜ := measure_mono hsub
  -- Complement additivity converts the lower bound into a failure bound.
  have htotal : Γ F + Γ Fᶜ = 1 := by rw [measure_add_measure_compl hmF, measure_univ]
  apply (ENNReal.add_le_add_iff_right (measure_ne_top Γ Fᶜ)).1
  rw [htotal]
  exact (hn.trans_le (add_le_add_right hbound η)).le

/-- The subsequential representation used before DOV L:sheet-lem realizes the
weak limit and the selected laws on one trajectory space with almost sure convergence. -/
theorem exists_subsequence_almostSure_representation {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ProbabilityMeasure S} {Pseq : ℕ → ProbabilityMeasure S}
    (hP : Tendsto Pseq atTop (𝓝 P)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
        μ.map (fun x => x 0) = (P : Measure S) ∧
        (∀ n, μ.map (fun x => x (n + 1)) = (Pseq (φ n) : Measure S)) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0)) := by
  classical
  -- Work in a compatible complete metric, preserving the original topology.
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  let η (n : ℕ) : ℝ≥0∞ := (2⁻¹) ^ n
  -- Obtain a tail cutoff for each shrinking tolerance and summable budget.
  have he : ∀ k, ∃ N, ∀ n ≥ N, ∃ Γ : Measure (S × S), IsProbabilityMeasure Γ ∧
      Γ.fst = (P : Measure S) ∧ Γ.snd = (Pseq n : Measure S) ∧
      Γ {p | ε k < dist p.2 p.1} ≤ η k := by
    intro k
    exact eventually_atTop.1
      (eventually_exists_coupling_dist_failure_le hP (by dsimp [ε]; positivity)
        (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _))
  choose N hN using he
  -- Select increasing ranks above their respective cutoffs.
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n r => max (r + 1) (N (n + 1)))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ
    (fun n => (Nat.lt_succ_self (φ n)).trans_le (le_max_left _ _))
  have hcut (n : ℕ) : N n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  choose Γ hprob hfst hsnd hfail using fun n => hN n (φ n) (hcut n)
  let : ∀ n, IsProbabilityMeasure (Γ n) := hprob
  -- Glue the pair laws and apply the trajectory convergence theorem.
  have hsum : (∑' n, Γ n {p | ε n < dist p.2 p.1}) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum hfail).trans_lt
      (by change (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) < ∞;
          rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_lt_top)).ne
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have : Nonempty S := by
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero
      (μ := (P : Measure S)) (s := Set.univ) (by simp)
    exact ⟨x⟩
  obtain ⟨μ, hμ, hpair, hae⟩ :=
    exists_commonMarginal_trajectory_ae_tendsto (P : Measure S) Γ hfst ε hε hsum
  -- Project the actual pair laws to recover the limit and every selected marginal.
  refine ⟨φ, hφ, μ, hμ, ?_, ?_, hae⟩
  · rw [← hfst 0, ← hpair 0, Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
  · intro n
    rw [← hsnd n, ← hpair n, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]

end PathLaws
