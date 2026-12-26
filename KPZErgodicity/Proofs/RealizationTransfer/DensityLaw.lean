module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityPathLaw
public import KPZErgodicity.Main.Green.BusemannStatePathFactor

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The tuple readout of `thm:inv-n.i` is measurable by `busemannTupleState_measurable`. -/
theorem densityTuple_measurable_provider {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {B : Ω → SignedCocycle} (hB : Measurable B)
    (lam : Fin n → ℝ) : Measurable (densityTuple B lam) := by
  -- The sampled signed cocycle maps measurably into the tuple domain.
  exact (busemannTupleState_measurable lam).comp ((hB.comp measurable_subtype_coe).subtype_mk)

/-- The restricted tuple path law in `thm:inv-n.i` is preserved by a measurable factor. -/
theorem density_path_law_eq_of_comp {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {n : ℕ}
    {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π μ ν) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
    (hBπ : B =ᵐ[μ] B' ∘ π) (lam : Fin n → ℝ)
    (hm : Measurable B) (hm' : Measurable B')
    (hd : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam})
    (hd' : MeasurableSet {ω | B' ω ∈ busemannTupleDomain lam}) :
    densityPathLaw μ B lam hm hd = densityPathLaw ν B' lam hm' hd' := by
  -- Compare the two restricted measures on each measurable path event.
  apply Measure.ext
  intro s hs
  rw [densityPathLaw, densityPathLaw,
    Measure.map_apply (densityTuple_measurable_provider hm lam) hs,
    Measure.map_apply (densityTuple_measurable_provider hm' lam) hs]
  change Measure.comap Subtype.val μ _ = Measure.comap Subtype.val ν _
  have hleft := comap_subtype_coe_apply hd μ (densityTuple B lam ⁻¹' s)
  have hright := comap_subtype_coe_apply hd' ν (densityTuple B' lam ⁻¹' s)
  refine hleft.trans (Eq.trans ?_ hright.symm)
  have ht : MeasurableSet ((Subtype.val : TupleSample B' lam → Ω') ''
      (densityTuple B' lam ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hd').measurableSet_image'
      ((densityTuple_measurable_provider hm' lam) hs)
  rw [← hπ.map_eq]
  refine Eq.trans ?_ (Measure.map_apply hπ.measurable ht).symm
  apply measure_congr
  filter_upwards [hBπ] with ω hω
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, densityTuple, Function.comp_apply] at *
  apply propext
  constructor
  · rintro ⟨a, h, hs, ha⟩
    subst a
    refine ⟨π ω, ?_, ?_, rfl⟩
    · simpa only [Set.mem_ofPred_eq, hω] using h
    · simpa only [hω] using hs
  · rintro ⟨a, h, hs, ha⟩
    subst a
    refine ⟨ω, ?_, ?_, rfl⟩
    · simpa only [Set.mem_ofPred_eq, hω] using h
    · simpa only [hω] using hs

end KPZErgodicity.RealizationTransfer.Proofs

end
