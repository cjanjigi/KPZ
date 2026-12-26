module

public import KPZErgodicity.Proofs.RealizationTransfer.ActionAux

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory Filter HermiteSobolev

/-- S9 supplies covariance of the noise under the actions; the fixed-test projection identity follows by pulling back the realization identity through the measure-preserving action. -/
theorem fixed_action_comp_eq {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (ι : Inclusion) (π : Ω → HDual)
    (hπ : ∀ f : H, A.noise (ι.1 f) =ᵐ[A.probability] evaluation f ∘ π)
    (R : TestActions ι A.U) (q : Symmetry) :
    π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π := by
  let : TopologicalSpace.SeparableSpace H := H.separableSpace
  -- Intersect the fixed-test identities over the countable dense family.
  have h := ae_all_iff.2 (fun n : ℕ =>
    fixed_action_evaluation A ι π hπ R q (TopologicalSpace.denseSeq H n))
  filter_upwards [h] with ω hω
  -- Continuity extends equality from the dense family to every test.
  apply ContinuousLinearMap.ext
  intro f
  have heq : (π (A.action q ω) : H → ℝ) = (dualSymmetry R q (π ω) : H → ℝ) := by
    apply (TopologicalSpace.denseRange_denseSeq H).equalizer
      (π (A.action q ω)).continuous (dualSymmetry R q (π ω)).continuous
    ext n
    exact hω n
  exact congrFun heq f

end KPZErgodicity.RealizationTransfer.Proofs
