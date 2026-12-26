module

public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticRatio
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The compact-uniform static pullback limit in H `itm:conv`. The
endpoint times are unrestricted relative to each other. -/
def is_she_static_busemann_limit (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (b : ContinuousCocycle) (f : ℝ → AppendixC.PositiveReal) : Prop :=
  ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K → ∀ eps : ℝ, 0 < eps →
    ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ∀ q ∈ K, ∃ v : ℝ,
      is_she_static_ratio G f r q v ∧ |v - Real.exp (b q)| < eps

end KPZHorizon

end
