module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- On the unique-evolution locus, the guarded map is the unique jointly continuous
physical evolution of Dunlap–Sørensen, `eq:KPZ` (lines 859–874). -/
theorem physicalEvolution_characterization_of_unique_provider
    (z : NormalizedGreenFunction) (hz : HasUniquePhysicalEvolution z) :
    is_physical_evolution z (physicalEvolution z hz) ∧
      ∀ H : PhysicalHeightEvolution, is_physical_evolution z H → H = physicalEvolution z hz := by
  obtain ⟨H, hH, huniq⟩ := (show ∃! H : PhysicalHeightEvolution, is_physical_evolution z H from hz)
  have heq : physicalEvolution z hz = H := by
    funext input
    obtain ⟨f, ⟨⟨s, t⟩, hst⟩⟩ := input
    by_cases h : s < t
    · apply Subtype.ext
      funext x
      simpa only [physicalEvolution, dite_eq_left h] using (hH.2.1 f s t h x).2.2.symm
    · have e : s = t := le_antisymm hst (le_of_not_gt h)
      subst t
      simpa [physicalEvolution] using (hH.1 f s).symm
  rw [heq]
  exact ⟨hH, huniq⟩

end PathLaws.KS

end
