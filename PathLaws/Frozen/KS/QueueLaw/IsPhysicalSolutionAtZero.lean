module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The physical KPZ solution from a single time-zero height (S, `eq:KPZ` and
the convolution formula in `sec:preliminaries`, lines 868–874). -/
def is_physical_solution_at_zero (z : NormalizedGreenFunction) (f : HeightProfile)
    (h : Ici (0 : ℝ) → HeightProfile) : Prop :=
  h ⟨0, le_rfl⟩ = f ∧
    ∀ (t : ℝ) (ht : 0 < t) (x : ℝ),
      let integrand := fun y => physicalGreen z t x 0 y ht * Real.exp (f.1 y)
      Integrable integrand ∧ 0 < (∫ y, integrand y) ∧
        (h ⟨t, ht.le⟩).1 x = Real.log (∫ y, integrand y)

end PathLaws.KS

end
