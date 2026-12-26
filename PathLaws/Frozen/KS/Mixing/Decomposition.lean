-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.DecompositionPairMem

@[expose] public section

namespace PathLaws.KS

/-- The explicit map A of S Lemma 4.1, `lem:A_map`, lines 1921–1928. -/
noncomputable def decomposition (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ)) : ↥(X θ) :=
  ⟨_, decomposition_pair_mem θ f⟩

end PathLaws.KS

end
-- FROZEN_ANCHOR_PREFIX_END
