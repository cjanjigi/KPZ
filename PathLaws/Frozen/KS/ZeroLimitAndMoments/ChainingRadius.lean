module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open Set

namespace PathLaws.KS

/-- The normalization r in `lem:chaining`, S 2583–2591. -/
noncomputable def chainingRadius (d : {d : ℕ // 0 < d})
    (α : Fin d.val → Ioo (0 : ℝ) 1) (r : Fin d.val → Ioi (0 : ℝ)) : ℝ :=
  letI : Nonempty (Fin d.val) := ⟨⟨0, d.property⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => (r i).val ^ (α i).val)

end PathLaws.KS

end
