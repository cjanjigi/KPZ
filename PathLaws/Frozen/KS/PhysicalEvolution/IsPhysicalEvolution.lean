module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalHeightEvolution

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- The physical solution `h` of `eq:KPZ` in Dunlap–Sørensen,
`sec:preliminaries` (lines 863, 868–874). At equal times it takes the initial height.
At positive time gaps it is the logarithm of the integrable positive SHE convolution.
Continuity is joint in the initial height and the two time variables, as in the cited
Green paper's Corollary `cor:KPZ`. -/
def is_physical_evolution (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution) :
    Prop :=
  (∀ (f : ↥ckpz) (s : ℝ), H (f, ⟨(s, s), le_rfl⟩) = f) ∧
  (∀ (f : ↥ckpz) (s t : ℝ) (hst : s < t) (x : ℝ),
    let integrand := fun y => physicalGreen z t x s y hst * Real.exp (f.1 y)
    Integrable integrand ∧ 0 < (∫ y, integrand y) ∧
      (H (f, ⟨(s, t), hst.le⟩)).1 x = Real.log (∫ y, integrand y)) ∧
  (letI : TopologicalSpace ↥ckpz := ckpzTopology
   Continuous H)

end PathLaws.KS

end
