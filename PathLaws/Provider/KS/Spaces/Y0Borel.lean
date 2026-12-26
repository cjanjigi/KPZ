module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.Y0
import GreensCDRP.Topology.Provider.CKPZTopologyPolish
import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
import PathLaws.Provider.KS.Spaces.MemPinnedIff

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

private theorem measurable_top_limit
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : X → ℝ → ℝ) (hF : ∀ t, Continuous fun x => F x t) (a : ℝ) :
    MeasurableSet {x | Tendsto (F x) atTop (nhds a)} := by
  -- A limit is a countable intersection of unions of closed tail bounds.
  have hset : {x | Tendsto (F x) atTop (nhds a)} =
      ⋂ n : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ (_ : (N : ℝ) ≤ t),
        {x | dist (F x t) a ≤ 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨b, hb⟩ := Filter.eventually_atTop.1
        ((Metric.tendsto_nhds.1 h) _ hδ)
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨N, fun t ht => (hb t (hN.trans ht)).le⟩
    · intro h
      refine Metric.tendsto_nhds.2 ?_
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h n
      exact Filter.eventually_atTop.2 ⟨(N : ℝ), fun t ht => (hN t ht).trans_lt hn⟩
  rw [hset]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N => ?_
  exact (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le ((hF t).dist continuous_const) continuous_const).measurableSet

private theorem measurable_bot_limit
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : X → ℝ → ℝ) (hF : ∀ t, Continuous fun x => F x t) (a : ℝ) :
    MeasurableSet {x | Tendsto (F x) atBot (nhds a)} := by
  -- Negation exchanges the two ends of the real line.
  have hset : {x | Tendsto (F x) atBot (nhds a)} =
      {x | Tendsto (fun t => F x (-t)) atTop (nhds a)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      simpa only [Function.comp_def] using hx.comp Filter.tendsto_neg_atTop_atBot
    · intro hx
      simpa only [Function.comp_def, neg_neg] using hx.comp Filter.tendsto_neg_atBot_atTop
  rw [hset]
  exact measurable_top_limit (fun x t => F x (-t)) (fun t => hF (-t)) a

/-- The Borel assertion for `eq:Y0thetadef` (S): intersect `Y(θ)` with the
closed pinned slice in each coordinate. -/
theorem Y0_borel_provider (θ : Set.Ioi (0 : ℝ)) : @MeasurableSet _ Prod.instMeasurableSpace (Y0 θ) := by
  let _ : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.instMeasurableSpace
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  -- Evaluate the exponential coordinate, then take its logarithm.
  have heval (t : ℝ) : Continuous (fun w : ↥GreensCDRP.ckpz => w.1 t) := by
    let _ : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
    have hc : Continuous (fun g : ↥GreensCDRP.cicm => g.1 t) :=
      KPZErgodicity.AppendixCExtension.continuous_profile_value_provider.comp
        (continuous_id.prodMk continuous_const)
    have he : Continuous (fun w : ↥GreensCDRP.ckpz => Real.exp (w.1 t)) := by
      exact hc.comp GreensCDRP.continuous_expCKPZ
    simpa only [Real.log_exp] using he.log (fun w => (Real.exp_pos _).ne')
  have h₁ (t : ℝ) : Continuous (fun p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz => p.1.1 t / t) :=
    ((heval t).comp continuous_fst).div_const t
  have h₂ (t : ℝ) : Continuous (fun p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz => p.2.1 t / t) :=
    ((heval t).comp continuous_snd).div_const t
  -- Each asymptotic slope condition is Borel.
  have hY : MeasurableSet (Y θ) := by
    change MeasurableSet ({p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | Tendsto (fun t : ℝ => p.1.1 t / t) atTop (nhds (-θ.1))} ∩
      ({p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | Tendsto (fun t : ℝ => p.1.1 t / t) atBot (nhds (-θ.1))} ∩
      ({p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | Tendsto (fun t : ℝ => p.2.1 t / t) atTop (nhds θ.1)} ∩
      {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | Tendsto (fun t : ℝ => p.2.1 t / t) atBot (nhds θ.1)})))
    exact (measurable_top_limit _ h₁ _).inter ((measurable_bot_limit _ h₁ _).inter
      ((measurable_top_limit _ h₂ _).inter (measurable_bot_limit _ h₂ _)))
  -- Pinning is equality to zero at the origin.
  have hp : pinned = {w | w.1 0 = 0} := by
    ext w
    exact mem_pinned_iff_provider w
  have hpin₁ : MeasurableSet {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | p.1 ∈ pinned} := by
    rw [hp]
    exact (isClosed_eq ((heval 0).comp continuous_fst) continuous_const).measurableSet
  have hpin₂ : MeasurableSet {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | p.2 ∈ pinned} := by
    rw [hp]
    exact (isClosed_eq ((heval 0).comp continuous_snd) continuous_const).measurableSet
  exact hY.inter (hpin₁.inter hpin₂)

end PathLaws.KS

end
