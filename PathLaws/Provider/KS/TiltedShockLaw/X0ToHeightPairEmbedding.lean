module

public import PathLaws.Frozen.KS.QueueLaw.X0ToHeightPair
import PathLaws.Frozen.KS.Spaces.X0Borel
import PathLaws.Provider.KS.TiltedShockLaw.Instances

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private theorem heightPair_embedding {A : Set (HeightProfile × HeightProfile)}
    (hA : MeasurableSet A) (h₁ : ∀ p : A, p.1.1.1 0 = 0) (h₂ : ∀ p : A, p.1.2.1 0 = 0) :
    MeasurableEmbedding (fun p : A => (⟨p.1.1, h₁ p⟩, ⟨p.1.2, h₂ p⟩) :
      A → HeightState × HeightState) := by
  let : StandardBorelSpace A := hA.standardBorel
  exact ((measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
    (measurable_snd.comp measurable_subtype_coe).subtype_mk).measurableEmbedding
    (fun a b h => Subtype.ext (congrArg (fun p : HeightState × HeightState => (p.1.1, p.2.1)) h))

/-- The inclusion of 𝒳₀(θ) is a Borel embedding (S, `eq:X0thetadef`, lines 836–839). -/
theorem X0_toHeightPair_embedding_provider (θ : Ioi (0 : ℝ)) :
    MeasurableEmbedding (X0.toHeightPair (θ := θ)) :=
  heightPair_embedding (X0_borel θ) (fun p => (X0.toHeightPair p).1.2)
    (fun p => (X0.toHeightPair p).2.2)

end PathLaws.KS.TiltedShockLawLocal

end
