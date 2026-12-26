module

public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeInfinity
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveInfinity
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

open Filter
open scoped Topology

namespace KPZHorizon

/-- The height condition in H `eqn:SHE_drift_cond_intro`. The positive,
negative and zero slope cases retain their different tail tests. Extended
upper limits allow minus infinity; every ratio is on a nonzero half-line. -/
def height_drift_condition (F : C(ℝ, ℝ)) (lam : ℝ) : Prop :=
  (0 < lam →
    Filter.limsup (fun x : KPZErgodicity.AppendixC.NegativeReal =>
      ((F x / |(x : ℝ)| : ℝ) : EReal))
        KPZErgodicity.AppendixC.negativeInfinity < (lam : EReal) ∧
    Tendsto (fun x : KPZErgodicity.AppendixC.PositiveReal => F x / (x : ℝ))
      KPZErgodicity.AppendixC.positiveInfinity (𝓝 lam)) ∧
  (lam < 0 →
    Tendsto (fun x : KPZErgodicity.AppendixC.NegativeReal => F x / |(x : ℝ)|)
      KPZErgodicity.AppendixC.negativeInfinity (𝓝 |lam|) ∧
    Filter.limsup (fun x : KPZErgodicity.AppendixC.PositiveReal =>
      ((F x / (x : ℝ) : ℝ) : EReal))
        KPZErgodicity.AppendixC.positiveInfinity < ((|lam| : ℝ) : EReal)) ∧
  (lam = 0 →
    Filter.limsup (fun x : {x : ℝ // x ≠ 0} =>
      ((F x / |(x : ℝ)| : ℝ) : EReal))
        (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|) atTop) ≤ 0)

end KPZHorizon

end
