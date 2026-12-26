module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsDenseGreenRatioLimitV2

@[expose] public section

namespace KPZErgodicity

/-- At a rational slope, the two Lean formulations of the ray limit in
`eq:buslimhat` are definitionally compatible. -/
theorem is_dense_green_ratio_limit_v2_rat_provider
    (z : GreensCDRP.NormalizedGreenFunction) (lam : ℚ) (b : ContinuousCocycle) :
    is_dense_green_ratio_limit_v2 z lam b ↔ is_dense_green_ratio_limit z lam b := by
  rfl

end KPZErgodicity
end
