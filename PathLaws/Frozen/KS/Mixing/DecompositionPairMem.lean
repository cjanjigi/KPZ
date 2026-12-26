-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.V
public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Mixing.DecompositionMem
import PathLaws.Provider.KS.Mixing.DecompositionPairMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- The explicit pair has the slopes and increasing difference of S Lemma 4.1,
`lem:A_map`, lines 1927–1928. -/
theorem decomposition_pair_mem (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ)) :
    (⟨_, decomposition_mem f.1 (2 * θ.1)⟩,
      ⟨_, decomposition_mem f.1 (-2 * θ.1)⟩) ∈ X θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.decomposition_pair_mem_provider θ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
