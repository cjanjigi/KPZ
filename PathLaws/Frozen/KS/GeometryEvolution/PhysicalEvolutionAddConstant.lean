-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionAddConstant

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- Adding a constant to the initial height adds the same constant to the evolved
height. Dunlap–Sørensen, `eq:KPZ` (lines 868–874), with the calculation in
`prop:projected-feller` (lines 900–903).

Factor `exp c` out of the integrable convolution and split the logarithm of the
positive product. On the diagonal use the initial value. -/
theorem physicalEvolution_add_constant (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (f : ↥ckpz) (c s t : ℝ) (hst : s ≤ t) :
    physicalEvolution z hz (addHeightConstant f c, ⟨(s, t), hst⟩) =
      addHeightConstant (physicalEvolution z hz (f, ⟨(s, t), hst⟩)) c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physicalEvolution_add_constant_provider z hz f c s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
