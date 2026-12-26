module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
import GreensCDRP.Continuity.RnPolynomialReadouts
import GreensCDRP.Frozen.Continuity.NormalizedGreenFieldQuarticBoundsAe
import GreensCDRP.Frozen.KPZ.HeightContinuity
import GreensCDRP.SHE.SolutionFromDataAux

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

-- The exponential is measurable and positive, and the defining Gaussian integral
-- of `ckpz` supplies the initial-data integrability condition.
private theorem ckpz_exp_she_initial_data (f : ↥ckpz) :
    she_initial_data (fun x => Real.exp (f.1 x)) := by
  refine ⟨(Real.continuous_exp.comp f.2.1).aemeasurable, fun x => Real.exp_pos _, ?_⟩
  intro a ha
  refine ⟨((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul
    (Real.continuous_exp.comp f.2.1)).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)).mpr (f.2.2 a ha)

/-- For the CDRP at inverse temperature one, the physical KPZ height evolution exists,
is jointly continuous, and is unique on a single full-probability event.
Dunlap–Sørensen, `eq:KPZ` in `sec:preliminaries`, uses the Green paper's
Corollary `cor:KPZ` (`GreensCDRP.kpz_height_continuous_ae`). -/
theorem physical_evolution_existsUnique_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃! H : PhysicalHeightEvolution, is_physical_evolution (Z ω) H := by
  -- Use one event for joint height continuity and the reciprocal Green field bound.
  filter_upwards [kpz_height_continuous_ae Ω P W hW Z hZ,
    normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ] with ω hheight hbounds
  obtain ⟨hfinite, F, hFstrict, hFinitial, hFcontinuous⟩ := hheight
  have hGreenPos := (GreensCDRP.Continuity.polynomial_bounds_readout (Z ω) hbounds).1
  -- Restrict the Green height map and its continuity to inverse temperature one.
  let H : PhysicalHeightEvolution := fun p => F (1, p)
  let : TopologicalSpace ↥ckpz := ckpzTopology
  have hHcontinuous : Continuous H :=
    hFcontinuous.comp (continuous_const.prodMk continuous_id)
  -- The diagonal of the Green height map gives the initial value.
  have hHinitial (f : ↥ckpz) (s : ℝ) : H (f, ⟨(s, s), le_rfl⟩) = f :=
    Subtype.ext (hFinitial 1 f s)
  have hH : is_physical_evolution (Z ω) H := by
    refine ⟨hHinitial, ?_, hHcontinuous⟩
    intro f s t hst x
    -- Identify the finite superposition with the positive real SHE convolution.
    have hsolution := she_solution_value_of_pos_finite (Z ω) 1 s t x hst
      (fun y => Real.exp (f.1 y)) (ckpz_exp_she_initial_data f)
      (fun y => hGreenPos s y t x 1 hst.le) (hfinite f s t x 1 hst).2
    obtain ⟨-, -, -, hintegrable, hpositive, -, hvalue⟩ := hsolution
    rw [hvalue] at hpositive
    have hlog := congrFun (hFstrict 1 f s t hst) x
    exact ⟨hintegrable, hpositive, hlog.trans (congrArg Real.log hvalue)⟩
  -- The strict-time formula and the initial condition determine every value.
  refine ⟨H, hH, ?_⟩
  intro H' hH'
  funext p
  rcases p with ⟨f, ⟨⟨s, t⟩, hst⟩⟩
  change s ≤ t at hst
  rcases hst.lt_or_eq with hlt | rfl
  · apply Subtype.ext
    funext x
    exact (hH'.2.1 f s t hlt x).2.2.trans ((hH.2.1 f s t hlt x).2.2.symm)
  · exact (hH'.1 f s).trans (hHinitial f s).symm

end PathLaws.KS

end
