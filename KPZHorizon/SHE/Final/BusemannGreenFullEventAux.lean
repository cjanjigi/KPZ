module

public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZHorizon

/-- Compact graph approximation turns an almost-sure sample property into an
almost-sure property on the pushforward law. -/
theorem ae_exists_of_map {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [PolishSpace β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ b ∂μ.map f, ∃ a, p a ∧ f a = b := by
  -- Replace the exceptional set by a measurable null set and form the graph law.
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let g : α → α × β := fun a => (a, f a)
  have hg : Measurable g := measurable_id.prodMk hf
  let ρ := μ.map g
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let A : Set (α × β) := {q | q.1 ∉ N ∧ f q.1 = q.2}
  have hA : MeasurableSet A :=
    (hNm.compl.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst)
      measurable_snd)
  have hAone : ρ A = 1 := by
    rw [Measure.map_apply hg hA]
    have heq : g ⁻¹' A = Nᶜ := by
      ext a
      change (a ∉ N ∧ f a = f a) ↔ a ∉ N
      exact ⟨And.left, fun h => ⟨h, rfl⟩⟩
    rw [heq]
    exact (prob_compl_eq_one_iff hNm).2 hNzero
  -- Inner regularity gives compact graph pieces with masses tending to one.
  obtain ⟨u, _, hu, hulim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hK (n : ℕ) : ∃ K, K ⊆ A ∧ IsCompact K ∧ u n < ρ K :=
    hA.exists_lt_isCompact_of_ne_top (measure_ne_top ρ A) (hAone ▸ (hu n).2)
  choose K hKA hKc hKu using hK
  let S : Set β := ⋃ n, Prod.snd '' K n
  have hS : MeasurableSet S :=
    MeasurableSet.iUnion fun n => ((hKc n).image continuous_snd).measurableSet
  -- Their compact projections form a measurable full set of good images.
  have hone : μ.map f S = 1 := by
    let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    apply le_antisymm (prob_le_one)
    apply le_of_tendsto_of_tendsto hulim tendsto_const_nhds
    exact Eventually.of_forall fun n => (hKu n).le.trans (calc
      ρ (K n) ≤ ρ (Prod.snd ⁻¹' S) := measure_mono fun q hq =>
        mem_iUnion.2 ⟨n, q, hq, rfl⟩
      _ = μ.map f S := by
        rw [← Measure.map_apply measurable_snd hS, Measure.map_map measurable_snd hg]
        rfl)
  filter_upwards [(mem_ae_iff_prob_eq_one hS).2 hone] with b hb
  obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.1 hb
  exact ⟨q.1, Classical.byContradiction fun hn => (hKA n hq).1 (hN hn), (hKA n hq).2⟩

end KPZHorizon
