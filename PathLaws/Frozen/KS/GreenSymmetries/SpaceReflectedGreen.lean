module

public import KPZHorizon.Frozen.SHE.Green.SheReflectedGreen
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreen

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The spatially reflected field `Z(t, -x | s, -y)` in Dunlap–Sørensen,
`eq:Z_reflect` (lines 993–995). -/
noncomputable abbrev spaceReflectedGreen (z : NormalizedGreenFunction) : ContinuousGreen :=
  KPZHorizon.sheReflectedGreen z 1

end PathLaws.KS

end
