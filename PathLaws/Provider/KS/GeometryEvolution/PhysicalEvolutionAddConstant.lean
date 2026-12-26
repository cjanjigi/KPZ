module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- Constant shifts pass through the physical evolution, by the convolution formula
in Dunlap–Sørensen, `eq:KPZ` and `prop:projected-feller`. -/
theorem physicalEvolution_add_constant_provider (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (f : ↥ckpz) (c s t : ℝ) (hst : s ≤ t) :
    physicalEvolution z hz (addHeightConstant f c, ⟨(s, t), hst⟩) =
      addHeightConstant (physicalEvolution z hz (f, ⟨(s, t), hst⟩)) c := by
  -- Separate positive time gaps from the initial-value case.
  by_cases h : s < t
  · apply Subtype.ext
    funext x
    -- The solution certificate gives the positive convolution formula.
    have hc := (physicalEvolution_characterization_of_unique_provider z hz).1.2.1 f s t h x
    -- Factor the constant exponential from the integrand and its integral.
    have hf : (fun y => physicalGreen z t x s y h * Real.exp ((addHeightConstant f c).1 y)) =
        (fun y => Real.exp c * (physicalGreen z t x s y h * Real.exp (f.1 y))) := by
      funext y
      simp only [addHeightConstant, Real.exp_add]
      ring
    have hi : (∫ y, physicalGreen z t x s y h * Real.exp ((addHeightConstant f c).1 y)) =
        Real.exp c * (∫ y, physicalGreen z t x s y h * Real.exp (f.1 y)) := by
      rw [hf, integral_const_mul]
    -- Apply both convolution formulas and split the logarithm.
    have hp := (physicalEvolution_characterization_of_unique_provider z hz).1.2.1 (addHeightConstant f c) s t h x
    change (physicalEvolution z hz (addHeightConstant f c, ⟨(s,t), hst⟩)).1 x =
      (physicalEvolution z hz (f, ⟨(s,t), hst⟩)).1 x + c
    rw [hp.2.2, hc.2.2, hi, Real.log_mul (ne_of_gt (Real.exp_pos c)) (ne_of_gt hc.2.1), Real.log_exp]
    ring
  · have heq : s = t := le_antisymm hst (le_of_not_gt h)
    subst t
    simp [physicalEvolution]

end PathLaws.KS
end
