module

public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The sheared field with its exponential factor in Dunlap–Sørensen,
`eq:Z_shear` (lines 997–999). -/
noncomputable def shearedGreen (z : NormalizedGreenFunction) (r ν : ℝ) :
    ContinuousGreen where
  toFun p :=
    Real.exp (ν * (p.1.2.2.2 - p.1.2.1) + ν ^ 2 * (p.1.2.2.1 - p.1.1) / 2) *
      continuousGreen z
        ⟨(p.1.1, p.1.2.1 + ν * (p.1.1 - r),
          p.1.2.2.1, p.1.2.2.2 + ν * (p.1.2.2.1 - r)), p.2⟩
  continuous_toFun :=
    Continuous.mul (by fun_prop)
      ((continuousGreen z).continuous.comp (Continuous.subtype_mk (by fun_prop) _))

end PathLaws.KS

end
