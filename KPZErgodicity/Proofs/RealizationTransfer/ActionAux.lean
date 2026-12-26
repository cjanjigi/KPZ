module

public import KPZErgodicity.Main.Provider.RealizationTransfer.AdmissibleRealizationActionPreserving
public import HermiteSobolev.Space.DualBorel
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory Filter HermiteSobolev

/-- S9 gives noise-action covariance, while `IsTestAction` identifies the transformed test; together they derive the fixed-test projection identity. -/
theorem fixed_action_evaluation {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (ι : Inclusion) (π : Ω → HDual)
    (hπ : ∀ f : H, A.noise (ι.1 f) =ᵐ[A.probability] evaluation f ∘ π)
    (R : TestActions ι A.U) (q : Symmetry) (f : H) :
    (fun ω => evaluation f (π (A.action q ω))) =ᵐ[A.probability]
      (fun ω => evaluation f (dualSymmetry R q (π ω))) := by
  -- Pull back the fixed-test realization identity through the action.
  have hp := (A.action_preserving_provider q).quasiMeasurePreserving.ae (hπ f)
  have hc := A.hypotheses.2.2.2.2.2.2.1 q (ι.1 f)
  have ht := hπ (R.1 (inverseSymmetry q) f)
  filter_upwards [hp, hc, ht] with ω hp hc ht
  change A.noise (ι.1 f) (A.action q ω) = evaluation f (π (A.action q ω)) at hp
  change A.noise (ι.1 (R.1 (inverseSymmetry q) f)) ω = _ at ht
  rw [R.2] at ht
  exact hp.symm.trans (hc.trans ht)

end KPZErgodicity.RealizationTransfer.Proofs
