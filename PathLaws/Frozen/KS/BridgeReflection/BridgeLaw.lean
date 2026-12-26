module

public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import PathLaws.LastPassage.BrownianMelonLaw

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The law `ℙ_{t,x | s,y}` of the Brownian bridge from `y` at `s` to `x` at
`t` with unit quadratic variation rate, from `eq:BBrep` in Dunlap–Sørensen,
lines 1753–1757. -/
noncomputable abbrev bridgeLaw (t x s y : ℝ) (hst : s < t) :
    ProbabilityMeasure C(Set.Icc s t, ℝ) :=
  PathLaws.brownianBridgeLaw hst y x PathLaws.DL.standardWienerPathLaw

end PathLaws.KS
