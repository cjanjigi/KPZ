module

public import GreensCDRP.Analysis.HeatMeasurable
public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Polymer.HeatGridConvolution
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The free heat product in Dunlap–Sørensen's `eq:Gepsdef` is integrable
on the positive orthant by the full-grid normalization
`GreensCDRP.fullGrid_map_subgrid` with `GreensCDRP.heat_chapmanKolmogorov`. -/
theorem gridHeatWeight_integrableOn
    (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (y x : ℝ) :
    IntegrableOn (gridHeatWeight ε s t y x) (positiveOrthant _) := by
  let n := (interiorMeshIndices ε s t).card
  let τ := gridTimes ε s t
  have hτ := gridTimes_strictMono ε s t
  let H := heat (τ (Fin.last (n + 1)) - τ 0) (x - y)
  have hH : 0 < H := HeatKernel.heat_pos (sub_pos.mpr (hτ (Fin.castSucc_lt_last 0))) _
  let Q := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  -- The normalized heat product on the full mesh is a probability density.
  have hQ : IsProbabilityMeasure Q :=
    (fullGrid_map_subgrid (m := 0) 1 0 y x
      (by intro s y t x h; exact zero_lt_one) heat_chapmanKolmogorov τ hτ).1
  have hmass := hQ.measure_univ
  simp only [Q, p2pFiniteDimLaw, ContinuousMap.one_apply, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  change (∫⁻ w, ENNReal.ofReal (gridHeatWeight ε s t y x w / H)) = 1 at hmass
  -- The nonnegative real density is integrable because its mass is finite.
  have hmeas : Measurable (gridHeatWeight ε s t y x) := by
    unfold gridHeatWeight
    refine Finset.measurable_prod _ fun i _ => measurable_heat.comp (measurable_const.prodMk ?_)
    exact ((measurable_pi_apply i.succ).comp (measurable_pinnedCoordinates y x)).sub
      ((measurable_pi_apply i.castSucc).comp (measurable_pinnedCoordinates y x))
  have hnonneg (w : Fin n → ℝ) : 0 ≤ gridHeatWeight ε s t y x w :=
    Finset.prod_nonneg fun i _ => HeatKernel.heat_nonneg _ _
  have hnorm : Integrable (fun w => gridHeatWeight ε s t y x w / H) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hmeas.div_const H).aestronglyMeasurable
      (ae_of_all _ fun w => div_nonneg (hnonneg w) hH.le)).1
    rw [hmass]
    exact ENNReal.one_ne_top
  -- Restore the endpoint heat factor and restrict to positive coordinates.
  have hfree : Integrable (gridHeatWeight ε s t y x) := by
    simpa only [div_mul_cancel₀ _ hH.ne'] using hnorm.mul_const H
  exact hfree.integrableOn

end PathLaws.KS

end
