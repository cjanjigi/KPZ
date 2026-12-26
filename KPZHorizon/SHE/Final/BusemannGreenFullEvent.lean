module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import KPZHorizon.SHE.Final.BusemannGreenFullEventAux
public import HermiteSobolev.Space.DualBorel
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZHorizon

/-- This supplies the omitted Borel event-selection step needed to transfer
the sample-space event of H `thm:SHEbuse` under the joint law `Zbeq`. It
selects a Borel full-measure set of Green fields even when the simultaneous
property is not measurable; KH-E33 applies it to the full static clause. -/
theorem exists_borel_she_green_full_event
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (G : HermiteSobolev.HDual → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (hG : Measurable G)
    (good : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → Prop)
    (hgood : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, good (G ω)) :
    ∃ E : Set C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
      MeasurableSet E ∧ P.map G E = 1 ∧ ∀ g ∈ E, good g := by
  classical
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  have hp : ∀ᵐ ω ∂P, good (G ω) := hgood
  -- Countably many evaluations determine the continuous Green field.
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense
    ↥GreensCDRP.strictTimeOrderedQuadruples
  let : Countable D := hDc.to_subtype
  let eval : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → D → ℝ :=
    fun g q => g q.1
  have heval : Measurable eval :=
    measurable_pi_iff.2 fun q => ContinuousMap.measurable_eval q.1
  -- Compact pieces of the graph supply a full set of good evaluation codes.
  have ha := ae_exists_of_map (heval.comp hG) hp
  have hg : ∀ᵐ g ∂P.map G, good g := by
    have hc : ∀ᵐ g ∂P.map G, ∃ ω, good (G ω) ∧ eval (G ω) = eval g := by
      have hm : (P.map G).map eval = P.map (eval ∘ G) := Measure.map_map heval hG
      rw [← hm] at ha
      exact (heval.quasiMeasurePreserving (P.map G)).ae ha
    filter_upwards [hc] with g ⟨ω, hω, heq⟩
    have he : G ω = g := ContinuousMap.ext fun q =>
      (show Set.EqOn (G ω) g D from fun x hx => congrFun heq ⟨x, hx⟩).closure
        (G ω).continuous g.continuous (hD q)
    exact he ▸ hω
  -- Take a measurable conull subset of the possibly nonmeasurable good set.
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  refine ⟨Nᶜ, hNm.compl, ?_, ?_⟩
  · let : IsProbabilityMeasure (P.map G) :=
      (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
    exact (prob_compl_eq_one_iff hNm).2 hNzero
  · intro g hg'
    exact Classical.byContradiction fun hn => hg' (hN hn)

end KPZHorizon
