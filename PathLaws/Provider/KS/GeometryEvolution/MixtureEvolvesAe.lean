module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.Mixing.MixingV
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe

@[expose] public section

namespace PathLaws.KS.GeometryEvolution
open GreensCDRP MeasureTheory

/-- The log-sum of two shared-noise evolutions evolves from their log-sum;
Dunlap–Sørensen, Proposition `prop:Vsolves`. -/
theorem mixture_evolves_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (s : ℝ) (p : ↥ckpz × ↥ckpz) (t : ℝ) (hst : s ≤ t),
        let H := physicalEvolution (Z ω) hz
        mixingV (H (p.1, ⟨(s, t), hst⟩)) (H (p.2, ⟨(s, t), hst⟩)) =
          H (mixingV p.1 p.2, ⟨(s, t), hst⟩) := by
  -- Use the common event on which the physical evolution exists uniquely.
  filter_upwards [physical_evolution_existsUnique_ae_provider P W hW Z hZ] with ω hz
  refine ⟨hz, ?_⟩
  intro s p t hst
  have hH := (physicalEvolution_characterization_of_unique_provider (Z ω) hz).1
  -- At strict times use the convolution formula; on the diagonal use the initial value.
  rcases hst.lt_or_eq with hlt | rfl
  · apply Subtype.ext
    funext x
    have h1 := hH.2.1 p.1 s t hlt x
    have h2 := hH.2.1 p.2 s t hlt x
    have hm := hH.2.1 (mixingV p.1 p.2) s t hlt x
    change Real.log ((1 / 2 : ℝ) * Real.exp ((physicalEvolution (Z ω) hz (p.1, ⟨(s,t),hst⟩)).1 x) +
      (1 - 1 / 2 : ℝ) * Real.exp ((physicalEvolution (Z ω) hz (p.2, ⟨(s,t),hst⟩)).1 x)) = _
    rw [h1.2.2, h2.2.2, hm.2.2, Real.exp_log h1.2.1, Real.exp_log h2.2.1]
    congr 1
    -- Exponentiating the mixture turns its convolution into the sum of two integrable convolutions.
    have hi : (fun y => physicalGreen (Z ω) t x s y hlt * Real.exp ((mixingV p.1 p.2).1 y)) =
        (fun y => (1 / 2 : ℝ) * (physicalGreen (Z ω) t x s y hlt * Real.exp (p.1.1 y)) +
          (1 / 2 : ℝ) * (physicalGreen (Z ω) t x s y hlt * Real.exp (p.2.1 y))) := by
      funext y
      change _ * Real.exp (Real.log ((1 / 2 : ℝ) * Real.exp (p.1.1 y) + (1 - 1 / 2 : ℝ) * Real.exp (p.2.1 y))) = _
      rw [Real.exp_log (by positivity)]
      ring
    rw [hi, integral_add (h1.1.const_mul _) (h2.1.const_mul _), integral_const_mul, integral_const_mul]
    ring
  · simp only [hH.1]

end PathLaws.KS.GeometryEvolution
end
