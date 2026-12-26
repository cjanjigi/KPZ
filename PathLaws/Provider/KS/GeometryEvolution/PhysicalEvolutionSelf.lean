module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- Diagonal evaluation of the physical evolution is its initial profile.
Dunlap–Sørensen, §2.2–2.3, `eq:SHE` and `eq:KPZ`. -/
theorem physicalEvolution_self_provider (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (f : ↥ckpz) (s : ℝ) :
    physicalEvolution z hz (f, ⟨(s, s), le_rfl⟩) = f := by
  simp [physicalEvolution]

end PathLaws.KS

end
