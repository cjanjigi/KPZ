module

public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
import PathLaws.Frozen.KS.ProjectedFeller.ProcessMeasurable
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelFellerAux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory
open scoped NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- In Proposition 2.1(ii) (`prop:projected-feller`), the projected transition kernel
sends bounded continuous tests on the projected state space to bounded continuous tests.
The shared Green evolution gives continuity on each regular sample (KS-E7, KS-E9). -/
theorem projectedKernel_feller_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    @IsFeller _ _ _ _ (kernel D g hD hg P Z W hW hZ hgc)
      (kernel_probability D g hD hg P Z W hW hZ hgc) := by
  let K := kernel D g hD hg P Z W hW hZ hgc
  let : IsMarkovKernel K := kernel_probability D g hD hg P Z W hW hZ hgc
  change IsFeller K
  intro t F
  let Q : Measure (physicalSamples P Z) := regularSampleLaw P Z W hW hZ
  let X (f : State g) (ω : physicalSamples P Z) := process D g hD hg P Z t (f.1, ω)
  -- Restrict the shared evolution to starts in the projected state space.
  have hSampleContinuous (ω : physicalSamples P Z) : Continuous (fun f => X f ω) := by
    have hProject : Continuous (projectState D g hD hg) :=
      (continuous_project g hgc).subtype_mk (fun f => (projectState D g hD hg f).2)
    exact hProject.comp
      ((continuous_evolve ω ⟨(0, t), t.2⟩).comp continuous_subtype_val)
  -- Integrate the test against the pushforward of the regular sample law.
  have hSampleMeasurable (f : State g) : Measurable (X f) :=
    (process_measurable D g hD hg P Z hZ.1 hgc).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hExpectation (f : State g) :
      Integrable (F ∘ X f) Q ∧ kernelAction K t F f = ∫ ω, F (X f ω) ∂Q := by
    have hIntegrable : Integrable F (Q.map (X f)) := F.integrable (K (t, f))
    refine ⟨hIntegrable.comp_measurable (hSampleMeasurable f), ?_⟩
    change (∫ y, F y ∂Q.map (X f)) = _
    exact integral_map (hSampleMeasurable f).aemeasurable hIntegrable.aestronglyMeasurable
  -- Take the limit under the expectation using the uniform bound of the test.
  have hContinuous : Continuous (kernelAction K t F) := by
    apply continuous_iff_seqContinuous.mpr
    intro u f hu
    simp_rw [Function.comp_def, fun v => (hExpectation v).2]
    exact tendsto_integral_filter_of_norm_le_const (μ := Q)
      (Eventually.of_forall fun n => (hExpectation (u n)).1.aestronglyMeasurable)
      ⟨‖F‖, Eventually.of_forall fun n =>
        Eventually.of_forall fun ω => F.norm_coe_le_norm (X (u n) ω)⟩
      (Eventually.of_forall fun ω => (F.continuous.comp (hSampleContinuous ω)).seqContinuous hu)
  -- The transition probability preserves the same uniform bound.
  have hBound (f : State g) : ‖kernelAction K t F f‖ ≤ ‖F‖ :=
    F.norm_integral_le_norm (K (t, f))
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hContinuous ‖F‖ hBound,
    fun _ => rfl⟩

end PathLaws.KS.ProjectedFeller
end
