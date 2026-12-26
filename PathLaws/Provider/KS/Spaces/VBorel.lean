module

public import GreensCDRP.Topology.Provider.CKPZTopologyEq
public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.V

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

namespace OpenMathHelpers


/-- A closed bound at all rational points to the right of a cutoff extends to a
point where the function is continuous. -/
private theorem dist_le_of_rat_ge {g : ℝ → ℝ} {x c a K : ℝ}
    (hg : ContinuousAt g x) (hcx : c ≤ x)
    (h : ∀ q : ℚ, c ≤ (q : ℝ) → dist (g (q : ℝ)) a ≤ K) :
    dist (g x) a ≤ K := by
  classical
  by_contra hnot
  have hKx : K < dist (g x) a := lt_of_not_ge hnot
  have hε : 0 < dist (g x) a - K := sub_pos.mpr hKx
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp hg (dist (g x) a - K) hε
  obtain ⟨q, hxq, hqδ⟩ :=
    exists_rat_btwn (show x < x + δ by linarith)
  have hqdist : dist (q : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]
    linarith
  have hgq : dist (g (q : ℝ)) (g x) < dist (g x) a - K :=
    hclose hqdist
  have hqa : dist (g (q : ℝ)) a ≤ K := h q (by linarith)
  have htri := dist_triangle (g x) (g (q : ℝ)) a
  rw [dist_comm (g x) (g (q : ℝ))] at htri
  linarith

/-- The corresponding extension using rational points to the left of a cutoff. -/
private theorem dist_le_of_rat_le {g : ℝ → ℝ} {x c a K : ℝ}
    (hg : ContinuousAt g x) (hxc : x ≤ c)
    (h : ∀ q : ℚ, (q : ℝ) ≤ c → dist (g (q : ℝ)) a ≤ K) :
    dist (g x) a ≤ K := by
  classical
  by_contra hnot
  have hKx : K < dist (g x) a := lt_of_not_ge hnot
  have hε : 0 < dist (g x) a - K := sub_pos.mpr hKx
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp hg (dist (g x) a - K) hε
  obtain ⟨q, hqδ, hqx⟩ :=
    exists_rat_btwn (show x - δ < x by linarith)
  have hqdist : dist (q : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqx)]
    linarith
  have hgq : dist (g (q : ℝ)) (g x) < dist (g x) a - K :=
    hclose hqdist
  have hqa : dist (g (q : ℝ)) a ≤ K := h q (by linarith)
  have htri := dist_triangle (g x) (g (q : ℝ)) a
  rw [dist_comm (g x) (g (q : ℝ))] at htri
  linarith

/-- The rational tests characterize the right-hand limit for continuous profiles. -/
private theorem tailTop_eq (α : Type*) (e : α → ℝ → ℝ) (a : ℝ)
    (hc : ∀ f, Continuous (e f)) :
    (⋂ n : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {f | (N : ℝ) + 1 ≤ (q : ℝ) → dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)}) =
      {f | Filter.Tendsto (fun x : ℝ => e f x / |x|) Filter.atTop (nhds a)} := by
  classical
  ext f
  simp only [mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h n
    refine ⟨(N : ℝ) + 1, ?_⟩
    intro x hx
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hgx : ContinuousAt (fun y : ℝ => e f y / |y|) x :=
      (hc f).continuousAt.div continuous_abs.continuousAt
        (abs_ne_zero.mpr (by linarith))
    have hle : dist (e f x / |x|) a ≤ 1 / ((n : ℝ) + 1) :=
      dist_le_of_rat_ge
        (g := fun y : ℝ => e f y / |y|)
        (x := x) (c := (N : ℝ) + 1) (a := a)
        (K := 1 / ((n : ℝ) + 1))
        hgx hx (fun q hq => hN q hq)
    exact hle.trans_lt (by simpa using hn)
  · intro h n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨b, hb⟩ := Metric.tendsto_atTop.1 h _ hε
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, ?_⟩
    intro q hq
    refine le_of_lt (hb (q : ℝ) ?_)
    linarith

/-- The rational tests characterize the left-hand limit for continuous profiles. -/
private theorem tailBot_eq (α : Type*) (e : α → ℝ → ℝ) (a : ℝ)
    (hc : ∀ f, Continuous (e f)) :
    (⋂ n : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {f | (q : ℝ) ≤ -((N : ℝ) + 1) → dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)}) =
      {f | Filter.Tendsto (fun x : ℝ => e f x / |x|) Filter.atBot (nhds a)} := by
  classical
  ext f
  simp only [mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h n
    refine Filter.eventually_atBot.2 ⟨-((N : ℝ) + 1), ?_⟩
    intro x hx
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hgx : ContinuousAt (fun y : ℝ => e f y / |y|) x :=
      (hc f).continuousAt.div continuous_abs.continuousAt
        (abs_ne_zero.mpr (by linarith))
    have hle : dist (e f x / |x|) a ≤ 1 / ((n : ℝ) + 1) :=
      dist_le_of_rat_le
        (g := fun y : ℝ => e f y / |y|)
        (x := x) (c := -((N : ℝ) + 1)) (a := a)
        (K := 1 / ((n : ℝ) + 1))
        hgx hx (fun q hq => hN q hq)
    exact hle.trans_lt (by simpa using hn)
  · intro h n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hev := (Metric.tendsto_nhds.1 h) (1 / ((n : ℝ) + 1)) hε
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 hev
    obtain ⟨N, hN⟩ := exists_nat_ge (-b)
    refine ⟨N, ?_⟩
    intro q hq
    refine le_of_lt (hb (q : ℝ) ?_)
    linarith

/-- Each right-hand rational test is measurable. -/
private theorem measurableSet_rationalTailTop (α : Type*) [MeasurableSpace α]
    (e : α → ℝ → ℝ) (a : ℝ)
    (hm : ∀ x : ℝ, Measurable (fun f => e f x)) :
    MeasurableSet ((⋂ n : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {f | (N : ℝ) + 1 ≤ (q : ℝ) → dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)})) := by
  classical
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro q
  by_cases hq : (N : ℝ) + 1 ≤ (q : ℝ)
  · have hset :
        {f : α | (N : ℝ) + 1 ≤ (q : ℝ) →
          dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} =
        {f : α | dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} := by
      ext f
      simp only [mem_ofPred_eq]
      constructor
      · intro hf
        exact hf hq
      · intro hf _
        exact hf
    rw [hset]
    exact measurableSet_le
      (((hm (q : ℝ)).div_const |(q : ℝ)|).dist measurable_const)
      measurable_const
  · have hset :
        {f : α | (N : ℝ) + 1 ≤ (q : ℝ) →
          dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} =
        (Set.univ : Set α) := by
      ext f
      simp only [mem_ofPred_eq, Set.mem_univ]
      constructor
      · intro _
        trivial
      · intro _ hqf
        exact (hq hqf).elim
    rw [hset]
    exact MeasurableSet.univ

/-- Each left-hand rational test is measurable. -/
private theorem measurableSet_rationalTailBot (α : Type*) [MeasurableSpace α]
    (e : α → ℝ → ℝ) (a : ℝ)
    (hm : ∀ x : ℝ, Measurable (fun f => e f x)) :
    MeasurableSet ((⋂ n : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {f | (q : ℝ) ≤ -((N : ℝ) + 1) → dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)})) := by
  classical
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro q
  by_cases hq : (q : ℝ) ≤ -((N : ℝ) + 1)
  · have hset :
        {f : α | (q : ℝ) ≤ -((N : ℝ) + 1) →
          dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} =
        {f : α | dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} := by
      ext f
      simp only [mem_ofPred_eq]
      constructor
      · intro hf
        exact hf hq
      · intro hf _
        exact hf
    rw [hset]
    exact measurableSet_le
      (((hm (q : ℝ)).div_const |(q : ℝ)|).dist measurable_const)
      measurable_const
  · have hset :
        {f : α | (q : ℝ) ≤ -((N : ℝ) + 1) →
          dist (e f (q : ℝ) / |(q : ℝ)|) a ≤ 1 / ((n : ℝ) + 1)} =
        (Set.univ : Set α) := by
      ext f
      simp only [mem_ofPred_eq, Set.mem_univ]
      constructor
      · intro _
        trivial
      · intro _ hqf
        exact (hq hqf).elim
    rw [hset]
    exact MeasurableSet.univ

/-- Measurability of the right-hand tail-limit condition. -/
private theorem measurableSet_tailTop (α : Type*) [MeasurableSpace α]
    (e : α → ℝ → ℝ) (a : ℝ)
    (hm : ∀ x : ℝ, Measurable (fun f => e f x))
    (hc : ∀ f, Continuous (e f)) :
    MeasurableSet
      {f | Filter.Tendsto (fun x : ℝ => e f x / |x|) Filter.atTop (nhds a)} := by
  rw [← tailTop_eq α e a hc]
  exact measurableSet_rationalTailTop α e a hm

/-- Measurability of the left-hand tail-limit condition. -/
private theorem measurableSet_tailBot (α : Type*) [MeasurableSpace α]
    (e : α → ℝ → ℝ) (a : ℝ)
    (hm : ∀ x : ℝ, Measurable (fun f => e f x))
    (hc : ∀ f, Continuous (e f)) :
    MeasurableSet
      {f | Filter.Tendsto (fun x : ℝ => e f x / |x|) Filter.atBot (nhds a)} := by
  rw [← tailBot_eq α e a hc]
  exact measurableSet_rationalTailBot α e a hm

end OpenMathHelpers

/-- The Borel assertion for `eq:Vthetadef` (S, lines 850–855).
Test the quotient by |x| at rational points on both tails using reciprocal
integer tolerances and integer cutoffs. Continuity extends the tests to real tails. -/
theorem V_borel_provider (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (V θ) := by
  -- Profiles are continuous by the definition of the height space.
  have h_cont : ∀ f : GreensCDRP.ckpz,
      Continuous (fun x : ℝ => f.1 x) := by
    intro f
    exact f.2.1
  -- The accepted topology equivalence makes each point evaluation continuous.
  have h_eval (x : ℝ) :
      Continuous (fun f : GreensCDRP.ckpz => f.1 x) := by
    have h_coe : Continuous (fun f : GreensCDRP.ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
      change @Continuous _ _ GreensCDRP.ckpzTopology _ _
      rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
      exact continuous_iff_le_induced.mpr inf_le_left
    exact (continuous_eval_const x : Continuous (fun f : C(ℝ, ℝ) => f x)).comp h_coe
  have h_meas : ∀ x : ℝ,
      Measurable (fun f : GreensCDRP.ckpz => f.1 x) := by
    intro x
    exact (h_eval x).measurable
  -- Apply the countable rational tests separately to the two tails.
  unfold V
  apply MeasurableSet.inter
  · exact OpenMathHelpers.measurableSet_tailTop
      GreensCDRP.ckpz
      (fun (f : GreensCDRP.ckpz) (x : ℝ) => f.1 x)
      _ h_meas h_cont
  · exact OpenMathHelpers.measurableSet_tailBot
      GreensCDRP.ckpz
      (fun (f : GreensCDRP.ckpz) (x : ℝ) => f.1 x)
      _ h_meas h_cont


end PathLaws.KS

end
