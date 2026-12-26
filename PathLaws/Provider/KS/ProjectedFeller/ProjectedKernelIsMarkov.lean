module

public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelIsMarkovAux

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- Proposition 2.1(i), `prop:projected-feller`, with KS-E7 and KS-E9.
The projected kernel has unit mass on the projection image, and its slab law
equals the forward law at the elapsed time. -/
theorem projectedKernel_isMarkov_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    IsMarkovKernel (kernel D g hD hg P Z W hW hZ hgc) ∧
      ∀ (s t : ℝ) (hst : s ≤ t) (f : State g),
        slabTransitionLaw D g hD hg P Z W hW hZ hgc ⟨(s, t), hst⟩ f =
          forwardTransitionLaw D g hD hg P Z W hW hZ hgc ⟨t - s, sub_nonneg.mpr hst⟩ f := by
  -- The sealed kernel probability theorem supplies unit mass.
  have hmarkov := kernel_probability D g hD hg P Z W hW hZ hgc
  -- Time translation identifies the shared-slab law with the law from time zero.
  exact ⟨hmarkov, slabTransitionLaw_eq_forwardTransitionLaw D g hD hg P Z W hW hZ hgc⟩

end PathLaws.KS.ProjectedFeller

end
