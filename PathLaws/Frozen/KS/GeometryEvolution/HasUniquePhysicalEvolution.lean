module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The unique-evolution locus for the physical KPZ map in Dunlap–Sørensen, lines 859–874,
certified almost surely by `physical_evolution_existsUnique_ae`. -/
def HasUniquePhysicalEvolution (z : NormalizedGreenFunction) : Prop :=
  ∃! H : PhysicalHeightEvolution, is_physical_evolution z H

end PathLaws.KS

end
