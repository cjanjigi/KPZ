module

public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedTupleKernel
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelIsMarkov
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelSemigroup
import PathLaws.Provider.KS.ProjectedFeller.CoordinateCenterFellerAux

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- The coordinatewise centering of `eq:pidef` gives a Markov and Feller semigroup
on height tuples pinned at zero, by `prop:projected-feller`. -/
theorem coordinateCenter_feller_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    let K := pinnedTupleKernel (N := N) P Z W hW hZ
    ∃ hK : IsMarkovKernel K, timeSlice K 0 = Kernel.id ∧
      (∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s)) ∧
      @IsFeller _ _ _ _ K hK := by
  intro K
  let K₀ := coordinateKernel (N := N) P Z W hW hZ
  -- Evaluation at zero intertwines every vector of constant shifts.
  have hmem (f : HeightTuple N) : coordinateCenter f ∈ (⊤ : Submodule ℝ (Fin N → ℝ)) :=
    Submodule.mem_top
  have hshift (f : HeightTuple N) (c : Fin N → ℝ) :
      coordinateCenter (shift f c) = coordinateCenter f + c := rfl
  have hcont : Continuous (coordinateCenter (N := N)) := coordinateCenter_continuous
  -- Apply the general projected-kernel results on the zero fiber of evaluation.
  have hMarkov : IsMarkovKernel K₀ :=
    (projectedKernel_isMarkov ⊤ coordinateCenter hmem (fun f c _ => hshift f c)
      P Z W hW hZ hcont).1
  have hsemigroup : timeSlice K₀ 0 = Kernel.id ∧
      ∀ s t, timeSlice K₀ (s + t) = timeSlice K₀ t ∘ₖ timeSlice K₀ s :=
    projectedKernel_semigroup ⊤ coordinateCenter hmem (fun f c _ => hshift f c)
      P Z W hW hZ hcont
  have hFeller : @IsFeller _ _ _ _ K₀ hMarkov :=
    projectedKernel_feller ⊤ coordinateCenter hmem (fun f c _ => hshift f c)
      P Z W hW hZ hcont
  -- The pinned kernel comaps the initial state and pushes forward the transition law.
  let : IsMarkovKernel K₀ := hMarkov
  have hPinnedMarkov : IsMarkovKernel K :=
    Kernel.IsMarkovKernel.map _ coordinateStateEquiv.measurable
  have hPinnedSemigroup : timeSlice K 0 = Kernel.id ∧
      ∀ s t, timeSlice K (s + t) = timeSlice K t ∘ₖ timeSlice K s :=
    timeSlice_semigroup_measurableEquiv coordinateStateEquiv K₀ hsemigroup.1 hsemigroup.2
  have hPinnedFeller : @IsFeller _ _ _ _ K hPinnedMarkov :=
    feller_homeomorph coordinateStateHomeomorph K₀ hFeller
  exact ⟨hPinnedMarkov, hPinnedSemigroup.1, hPinnedSemigroup.2, hPinnedFeller⟩

end PathLaws.KS.ProjectedFeller
end
