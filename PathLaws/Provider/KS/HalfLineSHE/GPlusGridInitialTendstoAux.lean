module

public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set

/-- With the mesh and terminal point fixed, the grid kernel in
Dunlap–Sørensen `eq:Gepsdef` is almost everywhere strongly measurable in the starting point. -/
theorem GPlusGrid_initial_measurable (ε : Ioi (0 : ℝ)) (t x : ℝ) (ht : 0 < t)
    (hGrid : ∀ y, IntegrableOn (gridHeatWeight ε 0 ⟨t, ht⟩ y x) (positiveOrthant _)) :
    AEStronglyMeasurable (fun y => GPlusGrid ε t x 0 y ht (hGrid y))
      (volume.restrict (Ioi 0)) := by
  let n := (interiorMeshIndices ε 0 ⟨t, ht⟩).card
  -- The pinned coordinates depend continuously on the starting point and interior positions.
  have hq : Measurable (fun p : ℝ × (Fin n → ℝ) => pinnedCoordinates p.1 x p.2) :=
    (continuous_fst.finCons (continuous_snd.finSnoc (A := fun _ => ℝ)
      continuous_const)).measurable
  -- Each heat factor is measurable, so the finite product is jointly measurable.
  have hw : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      gridHeatWeight ε 0 ⟨t, ht⟩ p.1 x p.2) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hm := ((measurable_pi_apply i.succ).comp hq).sub
      ((measurable_pi_apply i.castSucc).comp hq)
    exact measurable_heat.comp (measurable_const.prodMk hm)
  -- Integrate out the interior positions over the positive orthant.
  exact (hw.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin n → ℝ)).restrict (positiveOrthant n))).aestronglyMeasurable

end PathLaws.KS

end
