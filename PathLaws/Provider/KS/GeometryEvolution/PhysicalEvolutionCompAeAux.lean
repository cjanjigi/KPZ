module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
import GreensCDRP.SHE.SolutionFromDataAux
import GreensCDRP.Topology.ICM.Basic

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- The exponential initial density in Dunlap–Sørensen's physical solution
formula for `eq:KPZ` defines a locally finite measure by
`she_initial_data_withDensity_mem_icm` and `isFiniteMeasureOnCompacts_of_mem_icm_union_zero`. -/
theorem ckpz_exp_density_locallyFinite (f : ↥ckpz) :
    IsLocallyFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (Real.exp (f.1 x)))) := by
  -- The profile's Gaussian tests give the integrable, positive SHE density.
  have hf : she_initial_data (fun x => Real.exp (f.1 x)) := by
    refine ⟨(Real.continuous_exp.comp f.2.1).aemeasurable, fun x => Real.exp_pos _, ?_⟩
    intro a ha
    refine ⟨((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul
      (Real.continuous_exp.comp f.2.1)).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)).mpr (f.2.2 a ha)
  -- The initial-measure criterion gives finiteness on compact sets.
  have hm := she_initial_data_withDensity_mem_icm _ hf
  have := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl hm)
  infer_instance

end PathLaws.KS

end
