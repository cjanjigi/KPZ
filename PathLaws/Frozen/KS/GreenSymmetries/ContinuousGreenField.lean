module

public import GreensCDRP.Frozen.SHE.SheGreen
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreen

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The continuous strict-time SHE field `Z` in Dunlap–Sørensen,
`prop:invariances` (lines 984–987), at inverse temperature one. -/
noncomputable abbrev continuousGreen (z : NormalizedGreenFunction) : ContinuousGreen :=
  sheGreen z 1

end PathLaws.KS

end
