module

public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.AppendixC.FieldCarriers
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Green
public import GreensCDRP.Frozen.SHE.SheGreen
import PathLaws.Measure.FiniteEvaluationExt
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory AppendixCExtension

/-- The Green marginal of the extension in `UUdef` and `b379` is the physical
 temperature-one Green law on the full strict-time domain. -/
theorem stationary_extension_green_marginal
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
      Measurable G ∧
      (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
        G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
      Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
        Measure.map G M.probability := by
  classical
  let G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) := fun ω =>
    GreensCDRP.sheGreen (M.green ω) 1
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun ω => GreensCDRP.heat (q.1.2.2.1 - q.1.1)
      (q.1.2.2.2 - q.1.2.1) * M.green ω (⟨q.1, by change q.1.1 ≤ q.1.2.2.1; exact le_of_lt q.2⟩, 1))
    exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp M.rnField.1)
  refine ⟨G, hG, fun _ _ => rfl, ?_⟩
  let := hν.1
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  -- Every finite mesh is contained in one future window.
  apply (PathLaws.identDistrib_continuous_of_fin_eval measurable_fst.aemeasurable hG.aemeasurable ?_).map_eq
  intro n q
  obtain ⟨S, hS⟩ := (Set.finite_range (fun i : Fin n => (q i).1.1)).bddBelow
  let e : GammaS S → Fin n → ℝ := fun z i => z.1 ⟨(q i).1, hS ⟨i, rfl⟩, (q i).2⟩
  have he : Measurable e := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp measurable_fst
  have hJ := ((readouts_measurable_provider M).1 S).1
  refine ⟨(Measurable.of_eval fun i => (ContinuousMap.measurable_eval (q i)).comp measurable_fst).aemeasurable,
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval (q i)).comp hG).aemeasurable, ?_⟩
  -- The window readout has the prescribed joint law; discard the independent state.
  calc
    Measure.map (fun γ : Gamma => fun i => γ.1 (q i)) ν =
        Measure.map e (Measure.map (restrictS S) ν) := by
          rw [Measure.map_map he (continuous_restrictS S).measurable]
          rfl
    _ = Measure.map e (pS M P S) := by rw [hν.2 S]
    _ = (Measure.map (fun z : Sample M × State => G z.1.1) ((sampleProbability M).prod P)).map (fun f => fun i => f (q i)) := by
          rw [pS, Measure.map_map he hJ]
          have hm : Measurable (fun z : Sample M × State => G z.1.1) :=
            hG.comp (measurable_subtype_coe.comp measurable_fst)
          rw [Measure.map_map (Measurable.of_eval fun i => ContinuousMap.measurable_eval (q i)) hm]
          rfl
    _ = Measure.map (fun ω => fun i => G ω (q i)) M.probability := by
          have hv : Measurable (fun ω => fun i => G ω (q i)) :=
            Measurable.of_eval fun i => (ContinuousMap.measurable_eval (q i)).comp hG
          have hf : Measurable (fun f : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => fun i => f (q i)) :=
            Measurable.of_eval fun i => ContinuousMap.measurable_eval (q i)
          have hm : Measurable (fun z : Sample M × State => G z.1.1) :=
            hG.comp (measurable_subtype_coe.comp measurable_fst)
          rw [Measure.map_map hf hm]
          change Measure.map (((fun ω => fun i => G ω (q i)) ∘ Subtype.val) ∘ Prod.fst) _ = _
          rw [← Measure.map_map (hv.comp measurable_subtype_coe) measurable_fst,
            measurePreserving_fst.map_eq, ← Measure.map_map hv measurable_subtype_coe,
            (sample_probability_provider M).2.2.1]

end KPZErgodicity

end
