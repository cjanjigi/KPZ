module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

private theorem continuous_heightPath :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ TopologicalSpace.induced _ _
  rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem continuous_gap :
    Continuous (Function.uncurry (fun p : HeightProfile × HeightProfile => gap p.1 p.2)) :=
  ((continuous_heightPath.comp (continuous_snd.comp continuous_fst)).eval continuous_snd).sub
    ((continuous_heightPath.comp (continuous_fst.comp continuous_fst)).eval continuous_snd)

end PathLaws.KS.TiltedShockLawLocal

end
