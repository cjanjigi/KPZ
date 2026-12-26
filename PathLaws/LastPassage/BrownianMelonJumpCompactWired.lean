module

public import PathLaws.LastPassage.BrownianMelonJumpCompact
public import PathLaws.LastPassage.BrownianMelonJumpPointwiseWired

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace PathLaws.DL

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" : term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (by
            have h : 0 < $x := $hx
            unfold airySheetPhysicalStart
            positivity) ⟨$j, hj⟩
      else 0
    else 0)

section BrownianEnvironment

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `L:zk-unif-bound` and `E:xyKxyK` give compact-window localization;
see `brownian_melon_jump_compact_summable_of_deps` for the compact-grid proof. -/
theorem brownian_melon_jump_compact_summable (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.1) (ε : ℝ) (hε : 0 < ε) :
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      β.toMeasure {B | ∃ (p : K),
        ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, p.val.1, p.val.2, hpos p.val p.property) +
            Real.sqrt ((j + 1) / (2 * p.val.1))|}) atTop) ≠ ∞ := by
  exact @brownian_melon_jump_compact_summable_of_deps β hB hind
    (brownian_melon_jump_pointwise_summable β) K hK hpos ε hε

end BrownianEnvironment
end PathLaws.DL
