module

public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridEqBridge
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridComp

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set

/-- The grid heat kernel is nonnegative and bounded by the free heat kernel,
by Dunlap–Sørensen's `eq:BBrep` and `eq:Gestimate` with KS-E41. -/
theorem GPlusGrid_le_heat_provider (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t) :
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      0 ≤ GPlusGrid ε t x s y hst h ∧
        GPlusGrid ε t x s y hst h ≤ G ⟨t - s, sub_pos.mpr hst⟩ (x - y) := by
  -- The bridge formula supplies the integrability witness and the normalized kernel.
  obtain ⟨_, h, hBridge⟩ := GPlusGrid_eq_bridge ε t x s y hst
  -- Positive elapsed time lets us clear the free heat kernel denominator.
  have hHeat : 0 < G ⟨t - s, sub_pos.mpr hst⟩ (x - y) :=
    HeatKernel.heat_pos (sub_pos.mpr hst) (x - y)
  have hKernel := (div_eq_iff hHeat.ne').mp hBridge
  -- The bridge event has probability between zero and one.
  refine ⟨h, ?_, ?_⟩
  · rw [hKernel]
    exact mul_nonneg measureReal_nonneg hHeat.le
  · rw [hKernel]
    exact mul_le_of_le_one_left hHeat.le measureReal_le_one

end PathLaws.KS
