-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

import PathLaws.Provider.KS.Mixing.DecompositionProperties

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S Lemma 4.1, `lem:A_map`, lines 1909–1928: there is a measurable right inverse.
Proof outline: use the explicit map A. Show measurability by continuity in the
height coordinates and cancel the exponential weights in the log-sum. -/
theorem decomposition_properties (θ : Set.Ioi (0 : ℝ)) :
    ∃ A : ↥(V θ) → ↥(X θ), Measurable A ∧
      ∀ f : ↥(V θ), mixingV (A f).1.1 (A f).1.2 = f.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.decomposition_properties_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
