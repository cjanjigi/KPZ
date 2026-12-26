module

public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarKernel
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelIsMarkov
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelSemigroup
import PathLaws.Provider.KS.ProjectedFeller.CoordinateCenterFellerAux

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped NNReal PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- The scalar pinned semigroup used in Dunlap–Sørensen, `enu:convtomixture`,
is Markov and Feller by transport of Proposition 2.1 (`prop:projected-feller`)
through `scalarStateHomeomorph`. -/
theorem pinnedScalar_feller_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    let K := pinnedScalarKernel P Z W hW hZ
    ∃ hK : IsMarkovKernel K, timeSlice K 0 = Kernel.id ∧
      (∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s)) ∧
      @IsFeller _ _ _ _ K hK := by
  let C := coordinateKernel (N := 1) P Z W hW hZ
  let K := pinnedScalarKernel P Z W hW hZ
  let e := scalarStateHomeomorph.toMeasurableEquiv
  change ∃ hK : IsMarkovKernel K, timeSlice K 0 = Kernel.id ∧
    (∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s)) ∧
    @IsFeller _ _ _ _ K hK
  -- Apply Proposition 2.1 with g[f] = f(0) in the single coordinate.
  have hD (f : HeightTuple 1) : coordinateCenter f ∈ (⊤ : Submodule ℝ (Fin 1 → ℝ)) :=
    Submodule.mem_top
  have hg (f : HeightTuple 1) (c : Fin 1 → ℝ)
      (_ : c ∈ (⊤ : Submodule ℝ (Fin 1 → ℝ))) :
      coordinateCenter (shift f c) = coordinateCenter f + c := rfl
  have hgc : Continuous (coordinateCenter (N := 1)) := coordinateCenter_continuous
  let hC : IsMarkovKernel C :=
    (projectedKernel_isMarkov ⊤ coordinateCenter hD hg P Z W hW hZ hgc).1
  have hSemigroup : timeSlice C 0 = Kernel.id ∧
      ∀ s t, timeSlice C (s + t) = (timeSlice C t) ∘ₖ (timeSlice C s) :=
    projectedKernel_semigroup ⊤ coordinateCenter hD hg P Z W hW hZ hgc
  have hFeller : IsFeller C :=
    projectedKernel_feller ⊤ coordinateCenter hD hg P Z W hW hZ hgc
  -- Transport the semigroup and Feller property along the scalar homeomorphism.
  have hs := timeSlice_semigroup_measurableEquiv e C hSemigroup.1 hSemigroup.2
  have hf := feller_homeomorph scalarStateHomeomorph C hFeller
  exact ⟨_, hs.1, hs.2, hf⟩

end PathLaws.KS.ProjectedFeller
end
