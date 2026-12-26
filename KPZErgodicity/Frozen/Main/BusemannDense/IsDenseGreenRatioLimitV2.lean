module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsDenseGreenRatioLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The ray form of `eq:buslimhat` for the continuous cocycle `B^λ` at a real slope. -/
def is_dense_green_ratio_limit_v2 (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℝ) (b : ContinuousCocycle) : Prop :=
  ∀ q : (ℚ × ℚ) × (ℚ × ℚ), ∃ v : ℕ → ℝ,
    (∀ᶠ (n : ℕ) in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      (lam * ((n : ℝ) + 1)) (q.1.1 : ℝ) (q.1.2 : ℝ)
        (q.2.1 : ℝ) (q.2.2 : ℝ) (v n)) ∧
    Tendsto v atTop (𝓝 (Real.exp (b (rationalCocycleEndpoint q))))

end KPZErgodicity

end
