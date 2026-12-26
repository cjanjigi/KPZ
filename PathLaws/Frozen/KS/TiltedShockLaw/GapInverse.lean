module

public import PathLaws.Frozen.KS.TiltedShockLaw.GapExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inverse of d = f₊ − f₋ on 𝒳₀(θ) (S, `eq:dividebyL`, lines 1188–1209). -/
noncomputable def gapInverse {θ : Ioi (0 : ℝ)} (p : X0 θ) : ℝ ≃o ℝ :=
  (p.2.1.2.orderIsoOfSurjective (gap p.1.1 p.1.2) fun ζ => (gap_existsUnique θ p ζ).exists).symm

end PathLaws.KS.TiltedShockLawLocal

end
