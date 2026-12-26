module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterX0

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Center a pair in 𝒳₀(θ) by π_x (S, `eq:pidef`, lines 768–777,
as used in `eq:dividebyL`, lines 1199–1204). -/
def spatialCenterOnX0 (θ : Ioi (0 : ℝ)) (x : ℝ) (p : X0 θ) : X0 θ :=
  ⟨spatialCenterPair x p.1, spatialCenter_X0 θ x p.1 p.2.1⟩

end PathLaws.KS.TiltedShockLawLocal

end
