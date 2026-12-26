module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.QueueLaw.NuThetaPushforwardAux
import GreensCDRP.Topology.Provider.CKPZTopologyPolish
import GreensCDRP.Topology.Provider.CKPZTopologyEq

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set
open scoped Topology

private theorem heightPath_embedding :
    MeasurableEmbedding (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  -- The height topology is Polish and contains the compact-open topology.
  let _ : PolishSpace HeightProfile := GreensCDRP.Provider.ckpz_topology_polish.2
  have hcont : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  exact hcont.measurableEmbedding (fun _ _ h => Subtype.ext (congrArg DFunLike.coe h))

private theorem measurable_queue_heightPair (θ : Ioi (0 : ℝ)) :
    Measurable (X0.toHeightPair ∘ queueD θ) := by
  let toPath : HeightProfile → C(ℝ, ℝ) := fun f => ⟨f.1, f.2.1⟩
  have hpath : MeasurableEmbedding toPath := heightPath_embedding
  have hm₁ : Measurable (fun f : Y0 θ => f.1.1) := measurable_fst.comp measurable_subtype_coe
  have hm₂ : Measurable (fun f : Y0 θ => f.1.2) := measurable_snd.comp measurable_subtype_coe
  -- The two continuous-path readouts give a measurable input on the KH queue domain.
  let input : Y0 θ → QueueDomain := fun f => ⟨(queueInput f).1, (queueInput f).2.1⟩
  have hinput : Measurable input := by
    apply Measurable.subtype_mk
    exact ((hpath.measurable.comp hm₁).subtype_mk).prodMk
      ((hpath.measurable.comp hm₂).subtype_mk)
  obtain ⟨_, departure, _, hqueue, _, hdeparture, _⟩ :=
    queue_maps_measurable_provider unitTemperature
  have houtput : Measurable (fun f : Y0 θ => (queueD θ f).1.2) := by
    apply hpath.measurable_comp_iff.mp
    have heq : toPath ∘ (fun f : Y0 θ => (queueD θ f).1.2) =
        Subtype.val ∘ departure ∘ input := by
      funext f
      -- The KH departure characterization uses the same guarded queue input.
      obtain ⟨p, hp, hD⟩ := (hqueue (input f)).2.1
      have hp' : p = queueInput f := Subtype.ext hp
      ext x
      change d unitTemperature (queueInput f) x = departure (input f) x
      rw [hD x, hp']
    rw [heq]
    exact measurable_subtype_coe.comp (hdeparture.comp hinput)
  -- The first height is preserved and both output heights are pinned.
  exact hm₁.subtype_mk.prodMk houtput.subtype_mk

/-- Dunlap–Sørensen, Definition 2.9 and `eq:nuthetadef`: the pinned queue input
has the independent drifted Brownian product law and its queue output has law ν_θ. -/
theorem nuTheta_pushforward_provider (θ : Ioi (0 : ℝ)) :
    HasLaw (Y0.toHeightPair (θ := θ)) ((muTheta (-θ.1)).prod (muTheta θ.1))
      (queueBrownianInput θ) ∧
    HasLaw (X0.toHeightPair ∘ queueD θ) (nuTheta θ) (queueBrownianInput θ) := by
  -- The two Brownian slope events make the restriction to the input space lossless.
  have hinput := queueBrownianInput_hasLaw θ
  -- The measurable queue output has law ν_θ by its pushforward definition.
  have houtput := hasLaw_map (P := queueBrownianInput θ)
    (measurable_queue_heightPair θ).aemeasurable
  exact ⟨hinput, houtput⟩

end PathLaws.KS

end
