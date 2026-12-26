module

public import PathLaws.Frozen.BI.P8KilledHalfLine.KilledHalfLineDensity

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The killed heat kernel `G_+(t,x | s,y)` from `eq:Gepslimit` in
Dunlap–Sørensen, lines 1760–1764. -/
noncomputable abbrev GPlus (t x s y : ℝ) (hst : s < t) : ℝ :=
  PathLaws.killedHalfLineDensity ⟨(t - s) / 2, div_pos (sub_pos.mpr hst) two_pos⟩ y.toNNReal x

end PathLaws.KS
