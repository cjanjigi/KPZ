module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The height gap d = f₊ − f₋ (S, `eq:fplusfminus`, lines 562–570). -/
def gap (fMinus fPlus : HeightProfile) (x : ℝ) : ℝ := fPlus.1 x - fMinus.1 x

end PathLaws.KS.TiltedShockLawLocal

end
