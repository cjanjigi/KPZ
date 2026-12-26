module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCompAeAux
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.InitialConditions.Provider.Semigroup

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

private theorem superposition_eq_ofReal_physical_convolution
    (z : NormalizedGreenFunction) (f : ↥ckpz) (s t x : ℝ) (hst : s < t)
    (hK : ∀ y, 0 ≤ physicalGreen z t x s y hst)
    (hint : Integrable (fun y => physicalGreen z t x s y hst * Real.exp (f.1 y))) :
    superposition z 1 s t x hst
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) =
      ENNReal.ofReal (∫ y, physicalGreen z t x s y hst * Real.exp (f.1 y)) := by
  -- Measurability comes from continuity of the fixed-time kernel and profile.
  have hkernel : Continuous (fun y => physicalGreen z t x s y hst) :=
    (continuous_heat_mul_rnField_space z s t 1 hst).comp
      (continuous_const.prodMk continuous_id)
  have hdensity : Measurable (fun y => ENNReal.ofReal (Real.exp (f.1 y))) :=
    (Real.continuous_exp.comp f.2.1).measurable.ennreal_ofReal
  -- Move the density into the lower integral and use the integrable real convolution.
  change (∫⁻ y, ENNReal.ofReal (physicalGreen z t x s y hst) ∂
    (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hdensity hkernel.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => mul_nonneg (hK y) (Real.exp_pos _).le)]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (hK y)]

/-- The physical KPZ evolution composes on one event for the shared Green field.
This is the composition consequence of Dunlap–Sørensen's physical solution
formula for `eq:KPZ` in `sec:preliminaries` and
`GreensCDRP.Provider.superposition_semigroup` (the Green paper's `prop:IC:semi-group`). -/
theorem physicalEvolution_comp_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (f : ↥ckpz) (s r t : ℝ) (hsr : s ≤ r) (hrt : r ≤ t),
        let H := physicalEvolution (Z ω) hz
        H (H (f, ⟨(s, r), hsr⟩), ⟨(r, t), hrt⟩) = H (f, ⟨(s, t), hsr.trans hrt⟩) := by
  -- All three inputs hold simultaneously for the same realization.
  filter_upwards [physical_evolution_existsUnique_ae_provider P W hW Z hZ,
    GreensCDRP.Provider.superposition_semigroup Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hz hsemi hpos
  refine ⟨hz, ?_⟩
  let H := physicalEvolution (Z ω) hz
  have hH : is_physical_evolution (Z ω) H :=
    (physicalEvolution_characterization_of_unique_provider (Z ω) hz).1
  intro f s r t hsr hrt
  change H (H (f, ⟨(s, r), hsr⟩), ⟨(r, t), hrt⟩) = H (f, ⟨(s, t), hsr.trans hrt⟩)
  -- A cut at either endpoint uses the diagonal initial-value identity.
  by_cases hsrEq : s = r
  · subst r
    rw [hH.1 f s]
  by_cases hrtEq : r = t
  · subst t
    rw [hH.1 (H (f, ⟨(s, r), hsr⟩)) r]
  have hsr' := hsr.lt_of_ne hsrEq
  have hrt' := hrt.lt_of_ne hrtEq
  have hst := hsr'.trans hrt'
  have hK (a b x y : ℝ) (hab : a < b) : 0 ≤ physicalGreen (Z ω) b x a y hab :=
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos a y b x 1 hab.le).le
  let g := H (f, ⟨(s, r), hsr⟩)
  let μ := (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))
  let : IsLocallyFiniteMeasure μ := ckpz_exp_density_locallyFinite f
  -- Apply the forward Green semigroup to the initial density at temperature one.
  apply Subtype.ext
  funext x
  have hSemigroup :
      superposition (Z ω) 1 s t x hst μ =
        ∫⁻ y, ENNReal.ofReal (physicalGreen (Z ω) t x r y hrt') *
          superposition (Z ω) 1 s r y hsr' μ :=
    (hsemi μ s 0 t x 1 r hsr' hrt').1
  -- Exponentiating the height at the cut recovers the positive first convolution.
  have hCut (y : ℝ) :
      superposition (Z ω) 1 s r y hsr' μ = ENNReal.ofReal (Real.exp (g.1 y)) := by
    obtain ⟨hint, hpositive, hlog⟩ := hH.2.1 f s r hsr' y
    change g.1 y = _ at hlog
    rw [hlog, Real.exp_log hpositive]
    exact superposition_eq_ofReal_physical_convolution (Z ω) f s r y hsr'
      (hK s r y · hsr') hint
  -- The cut profile supplies the density of the second convolution.
  obtain ⟨hLaterInt, hLaterPos, hLaterLog⟩ := hH.2.1 g r t hrt' x
  obtain ⟨hFullInt, hFullPos, hFullLog⟩ := hH.2.1 f s t hst x
  have hLater :
      (∫⁻ y, ENNReal.ofReal (physicalGreen (Z ω) t x r y hrt') *
        superposition (Z ω) 1 s r y hsr' μ) =
        ENNReal.ofReal (∫ y, physicalGreen (Z ω) t x r y hrt' * Real.exp (g.1 y)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hLaterInt
      (ae_of_all _ fun y => mul_nonneg (hK r t x y hrt') (Real.exp_pos _).le)]
    refine lintegral_congr fun y => ?_
    rw [hCut y, ENNReal.ofReal_mul (hK r t x y hrt')]
  have hFull := superposition_eq_ofReal_physical_convolution (Z ω) f s t x hst
    (hK s t x · hst) hFullInt
  -- Return to the real convolutions before taking their logarithms.
  have hConvolution := (ENNReal.ofReal_eq_ofReal_iff hLaterPos.le hFullPos.le).mp
    (hLater.symm.trans (hSemigroup.symm.trans hFull))
  exact hLaterLog.trans ((congrArg Real.log hConvolution).trans hFullLog.symm)

end PathLaws.KS

end
