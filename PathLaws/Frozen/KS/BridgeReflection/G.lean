module

public import GreensCDRP.GaussianAdapters.HeatKernel

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The free heat kernel `G(T,z)` for positive duration `T`, from the
notational conventions in `sec:preliminaries` of Dunlap–Sørensen, lines 762–763. -/
noncomputable abbrev G (T : Set.Ioi (0 : ℝ)) (z : ℝ) : ℝ := GreensCDRP.heat T z

end PathLaws.KS
