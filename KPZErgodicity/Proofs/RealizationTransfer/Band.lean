module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import GreensCDRP.Noise.SigmaBasic

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The raw noise band pulls back along a noise-preserving map (`sec:prob-space`). -/
theorem noise_band_comap_le_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (π : Ω → Ω') (hπ : MeasurePreserving π A.probability A'.probability)
    (hW : ∀ f, A.noise f =ᵐ[A.probability] A'.noise f ∘ π) (a b : EReal) (hab : a < b) :
    (GreensCDRP.noiseSigma A'.probability A'.noise a b hab).comap π ≤
      GreensCDRP.noiseSigma A.probability A.noise a b hab := by
  -- Pull ambient measurable null sets back through the preserving map.
  have hnull : (GreensCDRP.nullSigmaAlgebra A'.probability).comap π ≤
      GreensCDRP.nullSigmaAlgebra A.probability := by
    rw [GreensCDRP.nullSigmaAlgebra, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hπ.measurable hS.1, (hπ.measure_preimage hS.1.nullMeasurableSet).trans hS.2⟩
  -- Each supported test agrees almost everywhere with a band-measurable test.
  unfold GreensCDRP.noiseSigma at ⊢
  rw [MeasurableSpace.comap_sup]
  refine sup_le ?_ (hnull.trans le_sup_right)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun f hf => ?_
  apply (GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le A.probability
    (GreensCDRP.nullSigmaAlgebra_le_noiseSigma A.probability A.noise a b hab)
    (GreensCDRP.measurable_noiseSigma_of_mem_timeBandL2 A.probability A.noise a b hab f hf)
    ((A'.hypotheses.2.2.2.2.1.1 f).comp hπ.measurable) (hW f).symm).comap_le

end KPZErgodicity.RealizationTransfer.Proofs
end
