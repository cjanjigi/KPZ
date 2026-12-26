module

public import KPZErgodicity.Main.Provider.RealizationTransfer.ErgodicHeightTupleClassification
public import KPZErgodicity.Frozen.Main.HeightClassification.IsErgodicHeightInitial
import KPZErgodicity.Main.Provider.MarkovEvolution.HeightEvolutionConjugacy
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory Filter AppendixCExtension
open scoped Topology

-- Exponentiating the selected coordinate commutes with the forward dynamics.
private theorem projected_height_path {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν]
    (i : Fin n) :
    (heightTuplePathLaw M ν).map (fun p t => expHeightState (p t i)) =
      forwardStateLaw M (ν.map fun h => expHeightState (h i)) := by
  let := (sample_probability_provider M).2.1
  obtain ⟨_, _, _, _, _, _, hexp, hlog⟩ := exp_log_homeomorphisms_provider
  let e : HeightTuple n → State := fun h => expHeightState (h i)
  have he : Measurable e := hexp.measurable.comp (measurable_pi_apply i)
  let G : (Set.Ici (0 : ℝ) → HeightTuple n) → Set.Ici (0 : ℝ) → State :=
    fun p t => e (p t)
  have hG : Measurable G := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  let H : Sample M × HeightTuple n → Set.Ici (0 : ℝ) → HeightTuple n :=
    fun z t => heightTupleEvolution M 0 t z.1 z.2
  let Y : Sample M × State → Set.Ici (0 : ℝ) → State := fun z t => sols M 0 t z.1 z.2
  let b : Sample M × HeightTuple n → Sample M × State := Prod.map id e
  have hY : Measurable Y := Measurable.of_eval ((readouts_measurable_provider M).1 0).2
  have hH : Measurable H := by
    refine Measurable.of_eval fun t => Measurable.of_eval fun j => ?_
    have hj : Measurable (fun z : Sample M × HeightTuple n => expHeightState (z.2 j)) :=
      hexp.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
    let a : Sample M × HeightTuple n → Sample M × State :=
      fun z => (z.1, expHeightState (z.2 j))
    let f : Sample M × State → State := fun z => sols M 0 t z.1 z.2
    have hf : Measurable f := ((readouts_measurable_provider M).1 0).2 t
    change Measurable (logDensityState ∘ f ∘ a)
    exact hlog.measurable.comp (hf.comp (measurable_fst.prodMk hj))
  have hcomm : G ∘ H = Y ∘ b := by
    funext z t
    exact (height_evolution_conjugacy_provider M 0 t z.1 (z.2 i)).2.1
  -- Preserve the independent noise sample while projecting only the initial data.
  have hprod := Measure.map_prod_map (sampleProbability M) ν
    (measurable_id : Measurable (id : Sample M → Sample M)) he
  rw [Measure.map_id] at hprod
  unfold heightTuplePathLaw forwardStateLaw
  change ((Measure.map H _).map G) = Measure.map Y _
  have hb : Measurable b := measurable_id.prodMap he
  rw [Measure.map_map hG hH, hcomm, ← Measure.map_map hY hb]
  exact congrArg (Measure.map Y) hprod.symm

/-- Marginal step in the omitted Brownian corollaries of `thm:KPZinv-n`
(1321–1345). Reading a single height from a stationary ergodic tuple gives
a stationary ergodic height for the same evolution. -/
theorem ergodic_height_tuple_initial_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} {ν : Measure (HeightTuple n)} [IsProbabilityMeasure ν]
    (hν : is_ergodic_height_tuple_initial M ν) (i : Fin n) :
    is_ergodic_height_initial M (ν.map fun h => h i) := by
  obtain ⟨hinv, R, hR, hshift, hforward, herg⟩ := hν
  obtain ⟨_, _, _, _, _, _, hexp, _⟩ := exp_log_homeomorphisms_provider
  let e : HeightTuple n → State := fun h => expHeightState (h i)
  have he : Measurable e := hexp.measurable.comp (measurable_pi_apply i)
  let F : (ℝ → HeightTuple n) → ℝ → State := fun p t => e (p t)
  let G : (Set.Ici (0 : ℝ) → HeightTuple n) → Set.Ici (0 : ℝ) → State :=
    fun p t => e (p t)
  have hF : Measurable F := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  have hG : Measurable G := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  have hpath : (heightTuplePathLaw M ν).map G = forwardStateLaw M (ν.map e) :=
    projected_height_path M ν i
  unfold is_ergodic_height_initial
  rw [Measure.map_map hexp.measurable (measurable_pi_apply i)]
  change is_ergodic_initial M (ν.map e)
  refine ⟨?_, R.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hR, ?_, ?_, ?_⟩
  · -- Read out a single time from the forward law and use tuple invariance.
    intro t ht
    let u : Set.Ici (0 : ℝ) := ⟨t, ht⟩
    have hread := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p u)) hpath
    rw [Measure.map_map (measurable_pi_apply u) hG,
      show (fun p : Set.Ici (0 : ℝ) → State => p u) ∘ G =
        e ∘ (fun p : Set.Ici (0 : ℝ) → HeightTuple n => p u) from rfl,
      ← Measure.map_map he (measurable_pi_apply u), hinv u, forwardStateLaw,
      Measure.map_map (measurable_pi_apply u)
        (Measurable.of_eval ((readouts_measurable_provider M).1 0).2)] at hread
    exact hread.symm
  · -- Evaluation and exponentiation commute with all time shifts.
    intro r
    have htime : Measurable (tupleTimeShift r : (ℝ → HeightTuple n) → _) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    have hstate : Measurable (stateShift r) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    rw [Measure.map_map hstate hF, show stateShift r ∘ F = F ∘ tupleTimeShift r from rfl,
      ← Measure.map_map hF htime, hshift r]
  · -- Restricting to forward times gives exactly the projected forward law.
    let V : (ℝ → HeightTuple n) → Set.Ici (0 : ℝ) → HeightTuple n := fun p t => p t
    have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply t.1
    have hres : Measurable (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) :=
      Measurable.of_eval fun t => measurable_pi_apply t.1
    rw [Measure.map_map hres hF]
    change R.map (G ∘ V) = _
    rw [← Measure.map_map hG hV, show R.map V = _ from hforward, hpath]
  · -- Recover the state from its class on the continuous slice. This lets us test
    -- invariant state events against the ergodic quotient path in the tuple definition.
    let : PolishSpace State := normalized_profile_polish.1
    let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
    obtain ⟨q, _⟩ := (ae_of_all ν fun _ => True.intro).exists
    let : Nonempty State := ⟨e q⟩
    have emb := continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
    let C : (ℝ → HeightTuple n) → ℝ → RadonTuple n := fun p t j => heightStateClass (p t j)
    have hC : Measurable C := Measurable.of_eval fun t => Measurable.of_eval fun j =>
      (continuous_continuousStateClass.comp hexp).measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply t))
    let D : (ℝ → RadonTuple n) → ℝ → State :=
      fun p t => emb.invFun (p t i)
    have hD : Measurable D := Measurable.of_eval fun t =>
      emb.measurable_invFun.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply t))
    have hDC : D ∘ C = F := by
      funext p t
      exact emb.leftInverse_invFun (e (p t))
    -- Pull back the event and its almost sure invariance for each fixed shift.
    intro E hE hstable
    rw [← hDC, ← Measure.map_map hD hC, Measure.map_apply hD hE]
    apply herg _ (hD hE)
    intro r
    refine ae_of_ae_map (μ := R.map C) (p := fun x => stateShift r x ∈ E ↔ x ∈ E)
      hD.aemeasurable ?_
    rw [Measure.map_map hD hC, hDC]
    exact hstable r

end KPZErgodicity.RealizationTransfer

end
