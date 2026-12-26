module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.Pinned

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The pinned pair space 𝒳₀(θ) with strictly increasing height difference
(S, `eq:X0thetadef`, lines 836–839). -/
def X0 (θ : Set.Ioi (0 : ℝ)) : Set (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) :=
  {p | p ∈ X θ ∧ p.1 ∈ pinned ∧ p.2 ∈ pinned}

end PathLaws.KS

end
