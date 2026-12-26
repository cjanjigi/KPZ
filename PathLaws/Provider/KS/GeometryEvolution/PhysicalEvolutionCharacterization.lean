module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

open PathLaws.KS renaming
  physical_evolution_existsUnique_ae_provider → physical_evolution_existsUnique_ae,
  physicalEvolution_characterization_of_unique_provider → physicalEvolution_characterization_of_unique

/-- The guarded map is the unique physical evolution almost surely for the shared
Green field, as in Dunlap–Sørensen, `eq:KPZ` (lines 859–874). -/
theorem physicalEvolution_characterization_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      is_physical_evolution (Z ω) (physicalEvolution (Z ω) hz) ∧
      ∀ H : PhysicalHeightEvolution,
        is_physical_evolution (Z ω) H → H = physicalEvolution (Z ω) hz := by
  filter_upwards [physical_evolution_existsUnique_ae P W hW Z hZ] with ω hz
  exact ⟨hz, physicalEvolution_characterization_of_unique (Z ω) hz⟩

end PathLaws.KS

end
