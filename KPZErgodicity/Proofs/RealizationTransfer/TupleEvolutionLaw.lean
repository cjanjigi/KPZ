module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Frozen.Main.TupleClassification.TuplePathLaw
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem measurable_greenRadonEvolution (st : ForwardTimes) :
    Measurable (fun p : GreensCDRP.NormalizedGreenFunction × AppendixD.Radon =>
      radonEvolution p.1 st p.2) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  -- Forget the full-support and compact-finiteness certificates measurably.
  have hval : Continuous (Subtype.val : AppendixD.FullSupportMeasure →
      AppendixD.PositiveRadonMeasure) := continuous_induced_dom
  have hmeasure : Measurable (fun μ : AppendixD.FullSupportMeasure => μ.1.1) :=
    AppendixD.measurable_positiveRadon_to_measure.comp hval.measurable
  have hleft : Measurable (fun p : GreensCDRP.NormalizedGreenFunction ×
      AppendixD.FullSupportMeasure => radonEvolution p.1 st (Sum.inl p.2)) := by
    exact measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure measurable_fst
        (hmeasure.comp measurable_snd) (fun p => p.2.1.2) st.1.1 st.1.2 st.2)
  have hright : Measurable (fun p : GreensCDRP.NormalizedGreenFunction × Unit =>
      radonEvolution p.1 st (Sum.inr p.2)) := measurable_const
  -- Closed branch embeddings retain the frozen Radon Borel sigma field.
  have hinl : MeasurableEmbedding (Sum.inl : AppendixD.FullSupportMeasure →
      AppendixD.Radon) := Topology.IsClosedEmbedding.inl.measurableEmbedding
  have hinr : MeasurableEmbedding (Sum.inr : Unit → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inr.measurableEmbedding
  have hcover : univ ⊆
      range (Prod.map (id : GreensCDRP.NormalizedGreenFunction → _)
        (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon)) ∪
      range (Prod.map (id : GreensCDRP.NormalizedGreenFunction → _)
        (Sum.inr : Unit → AppendixD.Radon)) := by
    rintro ⟨z, μ | u⟩ _
    · exact Or.inl ⟨(z, μ), rfl⟩
    · exact Or.inr ⟨(z, u), rfl⟩
  exact Measurable.of_union_range_cover (MeasurableEmbedding.id.prodMap hinl)
    (MeasurableEmbedding.id.prodMap hinr) hcover hleft hright

private theorem map_prod_map_id_of_aemeasurable
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    {μ : Measure X} {ν : Measure E} [SFinite ν] {f : X → Y} (hf : AEMeasurable f μ) :
    Measure.map (Prod.map f id) (μ.prod ν) = (Measure.map f μ).prod ν := by
  -- Integrate the sections against the initial law, then change the first marginal.
  have hm : AEMeasurable (Prod.map f (id : E → E)) (μ.prod ν) :=
    hf.comp_fst.prodMk measurable_snd.aemeasurable
  ext U hU
  rw [Measure.map_apply_of_aemeasurable hm hU,
    Measure.prod_apply₀ (hm.nullMeasurableSet_preimage hU),
    Measure.prod_apply hU, lintegral_map' (measurable_measure_prodMk_left hU).aemeasurable hf]
  rfl

/-- The shared-noise, coordinatewise forward evolution is the formula recorded
in `Sols-n`. A Borel section of the Radon quotient and the supplied `IsSols`
graphs give a common measurable readout, so equal Green laws and one common
initial tuple law yield equal path laws. -/
theorem tuple_path_law_eq_of_green_law {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (μ' : Measure Ω') {n : ℕ}
    (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : IdentDistrib Z Z' μ μ')
    {S : QuotientEvolution Ω} {S' : QuotientEvolution Ω'}
    (hS : IsSols Z S) (hS' : IsSols Z' S') :
    tuplePathLaw μ ν S = tuplePathLaw μ' ν S' := by
  -- Choose representatives once and evolve all coordinates with the same field.
  obtain ⟨σ, hσ, hsection⟩ := exists_borel_radon_section_provider
  let F : GreensCDRP.NormalizedGreenFunction × RadonTuple n → ℝ≥0 → RadonTuple n :=
    fun p t i => AppendixD.quotientProjection
      (radonEvolution p.1 ⟨(0, t), t.2⟩ (σ (p.2 i)))
  have hF : Measurable F := by
    have hπ : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
    refine Measurable.of_eval fun t => Measurable.of_eval fun i => hπ.measurable.comp ?_
    exact (measurable_greenRadonEvolution ⟨(0, t), t.2⟩).comp
      (measurable_fst.prodMk (hσ.comp ((measurable_pi_apply i).comp measurable_snd)))
  -- Apply each quotient graph at every time and coordinate to the chosen representative.
  have hleft : (fun p : Ω × RadonTuple n =>
      fun t : ℝ≥0 => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) = F ∘ Prod.map Z id := by
    funext p t i
    exact (hS.1 p.1 _ _ _).mp ⟨σ (p.2 i), hsection _, rfl⟩
  have hright : (fun p : Ω' × RadonTuple n =>
      fun t : ℝ≥0 => tupleEvolution S' p.1 ⟨(0, t), t.2⟩ p.2) = F ∘ Prod.map Z' id := by
    funext p t i
    exact (hS'.1 p.1 _ _ _).mp ⟨σ (p.2 i), hsection _, rfl⟩
  -- Both path laws are pushforwards of the same Green law times the same initial law.
  have hZm : AEMeasurable (Prod.map Z id) (μ.prod ν) :=
    hZ.aemeasurable_fst.comp_fst.prodMk measurable_snd.aemeasurable
  have hZm' : AEMeasurable (Prod.map Z' id) (μ'.prod ν) :=
    hZ.aemeasurable_snd.comp_fst.prodMk measurable_snd.aemeasurable
  rw [tuplePathLaw, tuplePathLaw, hleft, hright,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hZm,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hZm',
    map_prod_map_id_of_aemeasurable hZ.aemeasurable_fst,
    map_prod_map_id_of_aemeasurable hZ.aemeasurable_snd, hZ.map_eq]

/-- The shared-noise evolution formula in `Sols-n` gives a common path readout
using the Borel Radon section and the supplied `IsSols` graphs. The Green-law
input is `normalizedGreenField_identDistrib_of_whiteNoise`; applying the
readout to that law and the same initial tuple law proves the path-law equality. -/
theorem tuple_path_law_eq_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z') {n : ℕ}
    (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
    (S : QuotientEvolution Ω) (S' : QuotientEvolution Ω')
    (hS : IsSols Z S) (hS' : IsSols Z' S') :
    tuplePathLaw A.probability ν S = tuplePathLaw A'.probability ν S' := by
  -- Read the probability and white-noise assumptions from each realization.
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : IsProbabilityMeasure A'.probability := A'.hypotheses.2.2.2.1
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider _ _).mp
    A.hypotheses.2.2.2.2.1
  have hW' := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider _ _).mp
    A'.hypotheses.2.2.2.2.1
  -- Transfer the normalized Green law and retain the original initial law.
  have hgreen := normalizedGreenField_identDistrib_of_whiteNoise
    A.probability A'.probability A.noise A'.noise hW hW' Z Z' hZ hZ'
  exact tuple_path_law_eq_of_green_law A.probability A'.probability ν hgreen hS hS'

end KPZErgodicity.RealizationTransfer.Proofs

end
