module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Frozen.KS.Spaces.Y
public import PathLaws.Frozen.KS.Spaces.Pinned

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The pinned pair space 𝒴₀(θ) (S, `eq:Y0thetadef`, lines 828–831). -/
def Y0 (θ : Set.Ioi (0 : ℝ)) : Set (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) :=
  {p | p ∈ Y θ ∧ p.1 ∈ pinned ∧ p.2 ∈ pinned}

end PathLaws.KS

end
