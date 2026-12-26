module

public import KPZHorizon.Frozen.SHE.InvariantHeight.HeightSlopeState

@[expose] public section

open scoped NNReal

namespace KPZHorizon

/-- A shared-noise pinned height evolution for H `joint_invar` on its
printed slope domain. Its existence and measurability are conclusions of
`busedrift_invariant_height_law`; this type chooses no evolution. -/
abbrev KpzHeightEvolution (Ω : Type*) {k : ℕ} (lam : Fin k → ℝ) :=
  Ω → ℝ≥0 → HeightSlopeState lam → HeightSlopeState lam

end KPZHorizon

end
