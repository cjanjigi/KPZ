module

public import HermiteSobolev.Symmetry.L2Actions

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

/-- The actions characterized in `S7` agree, by `L2Actions.exists_unique`. -/
theorem l2_actions_eq (U V : HermiteSobolev.L2Actions) : U = V := by
  obtain ⟨a, _, huniq⟩ := HermiteSobolev.L2Actions.exists_unique
  apply Subtype.ext
  exact (huniq U.1 U.2).trans (huniq V.1 V.2).symm

end KPZErgodicity.RealizationTransfer.Proofs

end
