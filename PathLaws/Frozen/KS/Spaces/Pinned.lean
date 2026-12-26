module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState

@[expose] public section

namespace PathLaws.KS

/-- The pinned height space 𝒞_KPZ;0 (S, `eq:CKPZ0def`, lines 812–815). -/
def pinned : Set ↥GreensCDRP.ckpz :=
  Set.range (Subtype.val : KPZErgodicity.HeightState → KPZErgodicity.HeightProfile)

end PathLaws.KS

end
