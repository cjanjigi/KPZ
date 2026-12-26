module

public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The time-reflected field `Z(-s, y | -t, x)` in Dunlap–Sørensen,
`eq:Z_reflect` (lines 993–995). -/
noncomputable def timeReflectedGreen (z : NormalizedGreenFunction) : ContinuousGreen :=
  (continuousGreen z).comp
    ⟨fun p => ⟨(-p.1.2.2.1, p.1.2.2.2, -p.1.1, p.1.2.1),
      show -p.1.2.2.1 < -p.1.1 from neg_lt_neg (show p.1.1 < p.1.2.2.1 from p.2)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

end PathLaws.KS

end
