module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open Set

namespace PathLaws.KS

/-- The normalization β in `lem:chaining`, S 2583–2595. -/
noncomputable def chainingExponent (d : {d : ℕ // 0 < d})
    (β : Fin d.val → Ioi (0 : ℝ)) : ℝ :=
  letI : Nonempty (Fin d.val) := ⟨⟨0, d.property⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun i => (β i).val)

end PathLaws.KS

end
