-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
import PathLaws.Provider.KS.LargerBasin.LargerBasinAttraction

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Remark 2.12, lines 1132–1135: the common pullback and forward limits
extend to the signed stationary-data basin.

Proof outline: Apply the fixed-direction line limits on the signed stationary-data
class, then repeat the Gaussian domination, law identification, and forward-law
transfer used for Proposition 2.11. -/
theorem larger_basin_attraction (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ (F : Ω → HeightState × HeightState) (Q : ProbabilityMeasure (HeightState × HeightState)),
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
      HasLaw F Q.1 P ∧ Q.1 = nuTheta θ ∧
      (∀ᵐ ω ∂P, ∀ p ∈ pairAttractionBasin θ,
        Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω))) ∧
      ∀ p ∈ pairAttractionBasin θ, ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
        (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
        Tendsto L atTop (𝓝 Q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.larger_basin_attraction_provider θ P W hW Z hZ H hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
