module

public import GreensCDRP.Frozen.Assumptions.ICM

@[expose] public section

namespace PathLaws.KS

open MeasureTheory Set

/-- The heat-equation measure space 𝓜_HE, including zero (S, `eq:MHEdef`, lines 792–794). -/
def heatMeasures : Set (Measure ℝ) := GreensCDRP.icm ∪ {0}

end PathLaws.KS

end
