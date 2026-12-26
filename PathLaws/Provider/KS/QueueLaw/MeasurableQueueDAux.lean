module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput
public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import PathLaws.Provider.KS.Spaces.GaussianCoordinatesAux
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace PathLaws.KS

open Set MeasureTheory PathLaws.Queues GreensCDRP
open scoped Topology

private theorem continuous_value :
    Continuous[ckpzTopology, _] (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

/-- The input conversion for S, `eq:Ddef`, is measurable in the continuous-path coordinates. -/
theorem measurable_queueInput {θ : Ioi (0 : ℝ)} : Measurable (queueInput (θ := θ)) := by
  -- The compact-open readout makes both input coordinates measurable.
  have hv : Measurable (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_value.measurable
  apply Measurable.subtype_mk
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    exact hv.comp (measurable_fst.comp measurable_subtype_coe)
  · apply Measurable.subtype_mk
    exact hv.comp (measurable_snd.comp measurable_subtype_coe)

private theorem heightPath_embedding :
    MeasurableEmbedding (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  -- Polishness and injectivity let the continuous readout detect Borel sets.
  let _ : PolishSpace ↥ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  exact continuous_value.measurableEmbedding (fun _ _ h => Subtype.ext (congrArg DFunLike.coe h))

private theorem measurable_queue_workload_eval (θ : Ioi (0 : ℝ)) (x : ℝ) :
    Measurable (fun f : Y0 θ => q unitTemperature (queueInput f) x) := by
  -- Forget the integral witness and use the measurable KH workload map.
  let input : Y0 θ → QueueDomain := fun f => ⟨(queueInput f).1, (queueInput f).2.1⟩
  have hm : Measurable input := (measurable_subtype_coe.comp measurable_queueInput).subtype_mk
  obtain ⟨Q, _, _, hQ, hmeas, _, _⟩ := queue_maps_measurable_provider unitTemperature
  convert (ContinuousMap.measurable_eval x).comp (hmeas.comp hm) using 1
  funext f
  -- The KH characterization identifies its output with this input’s workload.
  obtain ⟨p, hp, he⟩ := (hQ (input f)).1
  have hp' : p = queueInput f := Subtype.ext hp
  exact ((he x).trans (congrArg (fun p => q unitTemperature p x) hp')).symm

/-- The queue output in S, `eq:Ddef`, is measurable. -/
theorem measurable_queueD_aux (θ : Ioi (0 : ℝ)) : Measurable (queueD θ) := by
  -- Recover measurability in the height topology from all continuous-path evaluations.
  have hm : Measurable (fun f : Y0 θ => (queueD θ f).1.2) := by
    apply heightPath_embedding.measurable_comp_iff.mp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have he := (ContinuousMap.measurable_eval x).comp (heightPath_embedding.measurable.comp
      (measurable_snd.comp (measurable_subtype_coe : Measurable (Subtype.val : Y0 θ → _))))
    -- The departure is the second input plus the workload increment.
    exact (he.add (measurable_queue_workload_eval θ x)).sub (measurable_queue_workload_eval θ 0)
  -- Pair the unchanged first coordinate with the departure and restrict to X0.
  exact ((measurable_fst.comp measurable_subtype_coe).prodMk hm).subtype_mk

end PathLaws.KS

end
