module

public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterKernel
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterContinuous
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterEquivariant
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelIsMarkov
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelSemigroup
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances

/-- The common-center semigroup in `prop:noVshaped`, following
`eq:hunderlinesconverging`, is Markov and Feller by `prop:projected-feller`. -/
theorem commonCenter_feller_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    let K := commonCenterKernel P Z W hW hZ
    ∃ hK : IsMarkovKernel K, timeSlice K 0 = Kernel.id ∧
      (∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s)) ∧
      @IsFeller _ _ _ _ K hK := by
  -- The average center is continuous and intertwines diagonal shifts.
  let hD : ∀ f, commonCenter f ∈ diagonalConstants := fun _ => rfl
  let hg := commonCenter_equivariant
  let hc := commonCenter_continuous
  -- Apply the Markov, semigroup, and Feller parts of Proposition 2.1.
  refine ⟨(projectedKernel_isMarkov diagonalConstants commonCenter hD hg P Z W hW hZ hc).1, ?_, ?_, ?_⟩
  · exact (projectedKernel_semigroup diagonalConstants commonCenter hD hg P Z W hW hZ hc).1
  · exact (projectedKernel_semigroup diagonalConstants commonCenter hD hg P Z W hW hZ hc).2
  · exact projectedKernel_feller diagonalConstants commonCenter hD hg P Z W hW hZ hc

end PathLaws.KS.ProjectedFeller
end
