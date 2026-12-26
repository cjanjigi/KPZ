module

public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.OneTimeLaw
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolutionMarkov
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- The projected forward one-time weak limit is invariant, as used in
Dunlap–Sørensen, `prop:spatially-homog-convergence`. -/
theorem projected_pointwise_limit_invariant_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g)
    (f : HeightTuple N) (μ : ProbabilityMeasure (State g))
    (hlim : Tendsto (oneTimeLaw D g hD hg P Z W hW hZ hgc ⟨Measure.dirac f, inferInstance⟩)
      atTop (𝓝 μ)) :
    IsInvariantMeasure (kernel D g hD hg P Z W hW hZ hgc) μ := by
  let ν : ProbabilityMeasure (HeightTuple N) := ⟨Measure.dirac f, inferInstance⟩
  let p := oneTimeLaw D g hD hg P Z W hW hZ hgc ν
  let K := kernel D g hD hg P Z W hW hZ hgc
  have hMarkov := (projectedEvolution_markov D g hD hg P Z W hW hZ hgc ν).2
  let : IsMarkovKernel K := hMarkov.2.1
  let : PolishSpace (State g) := (isClosed_eq hgc continuous_const).polishSpace
  intro a
  change μ.toMeasure.bind (timeSlice K a) = μ.toMeasure
  let : IsMarkovKernel (timeSlice K a) :=
    Kernel.IsMarkovKernel.comap K (measurable_const.prodMk measurable_id)
  -- Apply the Markov identity to the whole sample space to evolve the one-time law.
  have hStep (s : ℝ≥0) : (p (s + a)).toMeasure = (p s).toMeasure.bind (timeSlice K a) := by
    let M := ν.toMeasure.prod (regularSampleLaw P Z W hW hZ).toMeasure
    change M.map (process D g hD hg P Z (s + a)) =
      (M.map (process D g hD hg P Z s)).bind (timeSlice K a)
    have h := hMarkov.2.2.2 s (s + a) (le_add_right le_rfl) univ MeasurableSet.univ
    simpa only [Measure.restrict_univ, add_tsub_cancel_left] using h
  -- The fixed positive or zero lag preserves divergence to infinity.
  have hShift : Tendsto (fun s : ℝ≥0 => s + a) atTop atTop :=
    tendsto_atTop_mono (fun s => show s ≤ s + a from le_add_right le_rfl) tendsto_id
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  -- Bounded continuous tests determine the evolved limit law.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  obtain ⟨G, hG⟩ := projectedKernel_feller D g hD hg P Z W hW hZ hgc a F
  -- The kernel integral equals the integral of the Feller test against the initial law.
  have hTest (ρ : ProbabilityMeasure (State g)) :
      (∫ y, F y ∂(ρ.toMeasure.bind (timeSlice K a))) = ∫ x, G x ∂ρ.toMeasure := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (F.integrable _),
      Kernel.const_apply]
    exact integral_congr_ae (Eventually.of_forall fun x => (hG x).symm)
  -- Compare the shifted original test and the Feller test along the same laws.
  have hTime : (fun s : ℝ≥0 => ∫ y, F y ∂(p (s + a)).toMeasure) =
      fun s => ∫ x, G x ∂(p s).toMeasure := by
    funext s
    rw [hStep s, hTest (p s)]
  have hLag := (hWeak F).comp hShift
  change Tendsto (fun s : ℝ≥0 => ∫ y, F y ∂(p (s + a)).toMeasure) atTop
    (𝓝 (∫ y, F y ∂μ.toMeasure)) at hLag
  rw [hTime] at hLag
  -- Uniqueness of the weak test limit identifies the evolved and original integrals.
  exact (hTest μ).trans (tendsto_nhds_unique (hWeak G) hLag)

end PathLaws.KS.ProjectedFeller
