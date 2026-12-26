module

public import PathLaws.LastPassage.HeadlineSheetSymmetries
public import PathLaws.LastPassage.HeadlineBrownianEnvironment
public import PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:airy-facts`: the actual Airy sheet law has terminal-shift and
reflection symmetries. -/
theorem airySheet_actual_symmetries
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ) :
    (∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure) ∧
    σ.toMeasure.map airySheetReflection = σ.toMeasure := by
  exact airySheet_actual_symmetries_of_deps airySheet_brownian_environment_exists
    airySheet_actual_exists_and_tendsto L hL σ hσ

end PathLaws.DL
