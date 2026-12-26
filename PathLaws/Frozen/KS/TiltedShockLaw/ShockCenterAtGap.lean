module

public import PathLaws.Frozen.KS.TiltedShockLaw.SpatialCenterOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.GapInverse

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The pair π_Sh[f₋, f₊ − ζ] on 𝒳₀(θ) (S, `lem:nuhatexpectation`, lines 1188–1192). -/
noncomputable def shockCenterAtGap (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) : X0 θ :=
  spatialCenterOnX0 θ (gapInverse p ζ) p

end PathLaws.KS.TiltedShockLawLocal

end
