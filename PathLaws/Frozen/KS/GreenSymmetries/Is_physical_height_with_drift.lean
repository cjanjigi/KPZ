module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import PathLaws.Frozen.KS.GreenSymmetries.HeightPath

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- The physical height `hθ` from the initial profile `F(x) + θ x` in
Dunlap–Sørensen, `rmk:shear` and `eq:h_shear` (lines 1005–1015).
The initial value is prescribed at time zero and the log convolution is
guarded by integrability and positivity at each strict positive time. -/
def is_physical_height_with_drift (z : NormalizedGreenFunction) (F : KPZErgodicity.HeightProfile)
    (θ : ℝ) (h : HeightPath) : Prop :=
  (∀ x : ℝ, h (⟨0, le_rfl⟩, x) = F.1 x + θ * x) ∧
  (∀ (t : ℝ) (ht : 0 < t) (x : ℝ),
    let integrand := fun y => physicalGreen z t x 0 y ht * Real.exp (F.1 y + θ * y)
    Integrable integrand ∧ 0 < (∫ y, integrand y) ∧
      h (⟨t, ht.le⟩, x) = Real.log (∫ y, integrand y))

end PathLaws.KS

end
