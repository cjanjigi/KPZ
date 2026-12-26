module

public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
import PathLaws.Frozen.KS.BridgeReflection.HeatMulBridgeNonnegativeSurvival
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridEqBridge
import PathLaws.Provider.KS.HalfLineSHE.GPlusGridTendstoAux

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set Topology

/-- The interior-grid heat kernels converge pointwise to the killed heat kernel,
as in Dunlap–Sørensen `eq:Gepslimit`. -/
theorem GPlusGrid_tendsto_provider (t x s y : ℝ) (hst : s < t) :
    ∃ hGrid : ∀ ε : Ioi (0 : ℝ),
        IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      Tendsto (fun ε => GPlusGrid ε t x s y hst (hGrid ε))
        (Filter.comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) (𝓝 (GPlus t x s y hst)) := by
  classical
  -- The bridge representation supplies integrability and identifies the normalized kernels.
  choose hGrid hBridge using fun ε => (GPlusGrid_eq_bridge ε t x s y hst).2
  refine ⟨hGrid, ?_⟩
  have hHeat : 0 < G ⟨t - s, sub_pos.mpr hst⟩ (x - y) :=
    GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _
  have hKernel (ε : Ioi (0 : ℝ)) :
      GPlusGrid ε t x s y hst (hGrid ε) =
        G ⟨t - s, sub_pos.mpr hst⟩ (x - y) *
          (bridgeLaw t x s y hst).toMeasure.real (bridgeGridNonnegative ε s ⟨t, hst⟩) :=
    ((div_eq_iff hHeat.ne').mp (hBridge ε)).trans (mul_comm _ _)
  -- Multiply the probability limit by the free heat kernel and use reflection.
  have hProb := bridge_grid_probability_tendsto t x s y hst
  rw [← heat_mul_bridge_nonnegative_survival t s x y hst]
  exact (tendsto_const_nhds.mul hProb).congr fun ε => (hKernel ε).symm

end PathLaws.KS

end
