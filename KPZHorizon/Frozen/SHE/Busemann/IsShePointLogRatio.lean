module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

namespace KPZHorizon

/-- The logarithmic point ratio in H `eqn:buselim`, as a relation.
Both strict time domains and both positive Green values guard the logarithm. -/
-- ERRATUM KH-E3: the terminal Green value is the numerator.
def is_she_point_log_ratio (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (r z : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ (hrs : r < q.1.1) (hrt : r < q.2.1),
    0 < G ⟨(r,z,q.1.1,q.1.2), hrs⟩ ∧ 0 < G ⟨(r,z,q.2.1,q.2.2), hrt⟩ ∧
    v = Real.log (G ⟨(r,z,q.2.1,q.2.2), hrt⟩ / G ⟨(r,z,q.1.1,q.1.2), hrs⟩)

end KPZHorizon

end
