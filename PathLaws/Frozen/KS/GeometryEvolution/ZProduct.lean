module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- The product `zᵢⱼ(y₁,y₂)` in Dunlap–Sørensen, `eq:zdef` (lines 943–945),
with the two terminal positions supplied as `xi` and `xj`. -/
noncomputable def zProduct (z : NormalizedGreenFunction) (s t : ℝ) (hst : s < t)
    (xi xj : ℝ) (y : ℝ × ℝ) : ℝ :=
  physicalGreen z t xi s y.1 hst * physicalGreen z t xj s y.2 hst

end GeometryEvolution

end PathLaws.KS

end
