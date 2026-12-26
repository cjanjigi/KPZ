module

import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.Y
import GreensCDRP.Topology.CICM.Coordinates
import GreensCDRP.Topology.Provider.CKPZTopologyPolish

@[expose] public section
namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

namespace OpenMathHelpers
noncomputable local instance : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.instMeasurableSpace

/-- Measurability of the set on which a real slope tends to a limit at `+∞`.
The real-tail conditions are closed, so their measurability does not require a
`BorelSpace` instance on the product path space. -/
private lemma measurableSet_tendsto_div_atTop
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {F : α → ℝ → ℝ} {c : ℝ}
    (hF : ∀ x : ℝ, x ≠ 0 → Continuous fun a => F a x) :
    MeasurableSet {a | Tendsto (fun x : ℝ => F a x / x) atTop (𝓝 c)} := by
  let P : ℕ → ℕ → Set α := fun n N =>
    {a | ∀ x : ℝ, (N : ℝ) + 1 ≤ x →
      dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)}
  have hP : ∀ n N, IsClosed (P n N) := by
    intro n N
    have hset : P n N =
        ⋂ x : ℝ, ⋂ (_ : (N : ℝ) + 1 ≤ x),
          {a : α | dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)} := by
      ext a
      simp [P]
    rw [hset]
    refine isClosed_iInter fun x => ?_
    refine isClosed_iInter fun hx => ?_
    have hcut : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hx0 : x ≠ 0 := ne_of_gt (hcut.trans_le hx)
    have hdiv : Continuous (fun a : α => F a x / x) := by
      simp only [div_eq_mul_inv]
      exact (hF x hx0).mul continuous_const
    exact isClosed_le (hdiv.dist continuous_const) continuous_const
  have hset : {a | Tendsto (fun x : ℝ => F a x / x) atTop (𝓝 c)} =
      ⋂ n : ℕ, ⋃ N : ℕ, P n N := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    change Tendsto (fun x : ℝ => F a x / x) atTop (𝓝 c) ↔
      ∀ n : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) + 1 ≤ x →
        dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)
    constructor
    · intro h n
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h
        ((1 : ℝ) / (n + 1 : ℝ)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_ge N
      refine ⟨m, fun x hx => (hN x ?_).le⟩
      linarith
    · intro h
      refine Metric.tendsto_atTop.2 ?_
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h n
      refine ⟨(N : ℝ) + 1, fun x hx => ?_⟩
      exact (hN x hx).trans_lt hn
  rw [hset]
  exact MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun N => (hP n N).measurableSet

/-- The corresponding measurability assertion at `-∞`. -/
private lemma measurableSet_tendsto_div_atBot
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {F : α → ℝ → ℝ} {c : ℝ}
    (hF : ∀ x : ℝ, x ≠ 0 → Continuous fun a => F a x) :
    MeasurableSet {a | Tendsto (fun x : ℝ => F a x / x) atBot (𝓝 c)} := by
  let P : ℕ → ℕ → Set α := fun n N =>
    {a | ∀ x : ℝ, x ≤ -((N : ℝ) + 1) →
      dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)}
  have hP : ∀ n N, IsClosed (P n N) := by
    intro n N
    have hset : P n N =
        ⋂ x : ℝ, ⋂ (_ : x ≤ -((N : ℝ) + 1)),
          {a : α | dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)} := by
      ext a
      simp [P]
    rw [hset]
    refine isClosed_iInter fun x => ?_
    refine isClosed_iInter fun hx => ?_
    have hN : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hcut : -((N : ℝ) + 1) < 0 := by linarith
    have hx0 : x ≠ 0 := ne_of_lt (hx.trans_lt hcut)
    have hdiv : Continuous (fun a : α => F a x / x) := by
      simp only [div_eq_mul_inv]
      exact (hF x hx0).mul continuous_const
    exact isClosed_le (hdiv.dist continuous_const) continuous_const
  have hset : {a | Tendsto (fun x : ℝ => F a x / x) atBot (𝓝 c)} =
      ⋂ n : ℕ, ⋃ N : ℕ, P n N := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    change Tendsto (fun x : ℝ => F a x / x) atBot (𝓝 c) ↔
      ∀ n : ℕ, ∃ N : ℕ, ∀ x : ℝ, x ≤ -((N : ℝ) + 1) →
        dist (F a x / x) c ≤ (1 : ℝ) / (n + 1 : ℝ)
    constructor
    · intro h n
      have hev : ∀ᶠ x : ℝ in atBot,
          dist (F a x / x) c < (1 : ℝ) / (n + 1 : ℝ) :=
        (Metric.tendsto_nhds.1 h) _ (by positivity)
      obtain ⟨N, hN⟩ := eventually_atBot.1 hev
      obtain ⟨m, hm⟩ := exists_nat_ge (-N)
      refine ⟨m, fun x hx => (hN x ?_).le⟩
      linarith
    · intro h
      refine Metric.tendsto_nhds.2 ?_
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h n
      refine eventually_atBot.2 ⟨-((N : ℝ) + 1), fun x hx => ?_⟩
      exact (hN x hx).trans_lt hn
  rw [hset]
  exact MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun N => (hP n N).measurableSet

private lemma continuous_eval (x : ℝ) :
    Continuous (fun f : ↥GreensCDRP.ckpz => f.1 x) := by
  let : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
  have hc : Continuous (fun f : ↥GreensCDRP.cicm =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    exact GreensCDRP.cicmTopology_le_induced_val
  have he : Continuous (fun f : ↥GreensCDRP.ckpz =>
      (GreensCDRP.expCKPZ f).1 x) :=
    (hc.comp GreensCDRP.continuous_expCKPZ).eval continuous_const
  have hl := he.log (fun f => (Real.exp_pos (f.1 x)).ne')
  simpa using hl

private lemma continuous_eval_fst (x : ℝ) :
    Continuous (fun a : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz => a.1.1 x) :=
  (continuous_eval x).comp continuous_fst

private lemma continuous_eval_snd (x : ℝ) :
    Continuous (fun a : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz => a.2.1 x) :=
  (continuous_eval x).comp continuous_snd
private lemma measurableSet_tendsto_div_atTop_fst {c : ℝ} :
    MeasurableSet {a : GreensCDRP.ckpz × GreensCDRP.ckpz |
      Tendsto (fun x : ℝ => (a.1 : ℝ → ℝ) x / x) atTop (𝓝 c)} := by
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  exact measurableSet_tendsto_div_atTop
    (F := fun (a : GreensCDRP.ckpz × GreensCDRP.ckpz) (x : ℝ) =>
      (a.1 : ℝ → ℝ) x)
    (fun x _ => continuous_eval_fst x)

private lemma measurableSet_tendsto_div_atTop_snd {c : ℝ} :
    MeasurableSet {a : GreensCDRP.ckpz × GreensCDRP.ckpz |
      Tendsto (fun x : ℝ => (a.2 : ℝ → ℝ) x / x) atTop (𝓝 c)} := by
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  exact measurableSet_tendsto_div_atTop
    (F := fun (a : GreensCDRP.ckpz × GreensCDRP.ckpz) (x : ℝ) =>
      (a.2 : ℝ → ℝ) x)
    (fun x _ => continuous_eval_snd x)

private lemma measurableSet_tendsto_div_atBot_fst {c : ℝ} :
    MeasurableSet {a : GreensCDRP.ckpz × GreensCDRP.ckpz |
      Tendsto (fun x : ℝ => (a.1 : ℝ → ℝ) x / x) atBot (𝓝 c)} := by
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  exact measurableSet_tendsto_div_atBot
    (F := fun (a : GreensCDRP.ckpz × GreensCDRP.ckpz) (x : ℝ) =>
      (a.1 : ℝ → ℝ) x)
    (fun x _ => continuous_eval_fst x)

private lemma measurableSet_tendsto_div_atBot_snd {c : ℝ} :
    MeasurableSet {a : GreensCDRP.ckpz × GreensCDRP.ckpz |
      Tendsto (fun x : ℝ => (a.2 : ℝ → ℝ) x / x) atBot (𝓝 c)} := by
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  exact measurableSet_tendsto_div_atBot
    (F := fun (a : GreensCDRP.ckpz × GreensCDRP.ckpz) (x : ℝ) =>
      (a.2 : ℝ → ℝ) x)
    (fun x _ => continuous_eval_snd x)

end OpenMathHelpers

/-- The paper asserts the Borel property for `eq:Ythetadef` (S, lines 850–855),
using the function-space topology described at lines 802–807, without supplying
a proof. In the Lean derivation, each real-tail test is closed because arbitrary
intersections of closed sets are closed. Continuity in the spatial variable
makes these tests equivalent to the rational-tail sketch in the frozen anchor. -/
theorem Y_borel_provider (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (Y θ) := by
  classical
  unfold Y
  simp only [Set.ofPred_and]
  exact OpenMathHelpers.measurableSet_tendsto_div_atTop_fst.inter
    (OpenMathHelpers.measurableSet_tendsto_div_atBot_fst.inter
      (OpenMathHelpers.measurableSet_tendsto_div_atTop_snd.inter
        OpenMathHelpers.measurableSet_tendsto_div_atBot_snd))

end PathLaws.KS
end
