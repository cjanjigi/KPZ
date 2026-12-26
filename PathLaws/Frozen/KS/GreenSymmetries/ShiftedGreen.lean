module

public import KPZHorizon.Frozen.SHE.Green.SheShiftedGreen
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreen

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The shifted field `Z(t + u, x + a | s + u, y + a)` in Dunlap–Sørensen,
`eq:Z_shift` (lines 989–991). -/
noncomputable abbrev shiftedGreen (z : NormalizedGreenFunction) (u a : ℝ) :
    ContinuousGreen :=
  KPZHorizon.sheShiftedGreen z 1 u a

end PathLaws.KS

end
