module

public import KPZHorizon.Frozen.SHE.Busemann.IsShePointLogRatio
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle

@[expose] public section

open Filter
open scoped Topology

namespace KPZHorizon

open KPZErgodicity

/-- The locally uniform point limit in H `eqn:buselim`, simultaneously
for every source path of asymptotic direction `lambda`. -/
-- ERRATUM KH-E3: this limit uses the corrected terminal-over-initial ratio.
def is_she_point_busemann_limit (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (b : ContinuousCocycle) (lam : ℝ) : Prop :=
  ∀ z : ℝ → ℝ, Tendsto (fun r => z r / |r|) atBot (𝓝 lam) →
    ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K → ∀ eps : ℝ, 0 < eps →
      ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ∀ q ∈ K, ∃ v : ℝ,
        is_she_point_log_ratio G r (z r) q v ∧ |v - b q| < eps

end KPZHorizon

end
