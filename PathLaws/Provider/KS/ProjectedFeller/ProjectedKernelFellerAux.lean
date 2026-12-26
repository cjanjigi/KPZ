module

public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
public import PathLaws.Provider.KS.Spaces.GaussianCoordinates
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
public import PathLaws.Frozen.KS.ProjectedFeller.Project
public import PathLaws.Frozen.KS.ProjectedFeller.Evolve
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory Topology

/-- Adding a constant is jointly continuous in the height topology, by its
compact-open and Gaussian coordinates (`prop:projected-feller`). -/
theorem continuous_addHeightConstant :
    Continuous[@instTopologicalSpaceProd ↥ckpz ℝ ckpzTopology inferInstance, ckpzTopology]
      (fun p : ↥ckpz × ℝ => addHeightConstant p.1 p.2) := by
  let _ : TopologicalSpace ↥ckpz := ckpzTopology
  -- Both coordinate maps are continuous in the height topology.
  have hCompactOpen : Continuous (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  have hGaussian (a : {a : ℝ // 0 < a}) : Continuous (fun f : ↥ckpz =>
      ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_right.trans (iInf_le _ a)
  apply PathLaws.Provider.continuous_ckpz_of_coordinates
  · -- In the compact-open coordinate, evaluate the profile and add the constant.
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((hCompactOpen.comp (continuous_fst.comp continuous_fst)).eval continuous_snd).add
      (continuous_snd.comp continuous_fst)
  · -- Each Gaussian integral is multiplied by the exponential of the constant.
    intro a
    have hScale (p : ↥ckpz × ℝ) : (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
        Real.exp ((addHeightConstant p.1 p.2).1 x)) =
        Real.exp p.2 * (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * Real.exp (p.1.1 x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-(a.1 * x ^ 2)) * Real.exp (p.1.1 x + p.2) = _
        rw [Real.exp_add]
        ring
    simp_rw [hScale]
    exact (Real.continuous_exp.comp continuous_snd).mul ((hGaussian a).comp continuous_fst)

/-- The projection in Proposition 2.1 (`prop:projected-feller`) is continuous
when its centering map is continuous. -/
theorem continuous_project {N : ℕ} (g : HeightTuple N → Fin N → ℝ)
    (hg : Continuous g) : Continuous (project g) := by
  apply continuous_pi
  intro i
  exact continuous_addHeightConstant.comp
    ((continuous_apply i).prodMk (((continuous_apply i).comp hg).neg))

/-- On each regular sample the common physical evolution is continuous in
the initial tuple, by applying `physicalEvolution_characterization_of_unique`
coordinatewise, as in `cor:KPZ` and `prop:projected-feller`. -/
theorem continuous_evolve {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {Z : NormalizedGreenField Ω} (ω : physicalSamples P Z)
    (st : {st : ℝ × ℝ // st.1 ≤ st.2}) :
    Continuous (evolve (N := N) ω st) := by
  apply continuous_pi
  intro i
  have hPhysical := (physicalEvolution_characterization_of_unique (Z ω.1)
    (sample_has_evolution ω)).1.2.2
  exact hPhysical.comp ((continuous_apply i).prodMk continuous_const)

end PathLaws.KS.ProjectedFeller
end
