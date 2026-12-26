-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ShockCenter.IsPhysicalPairFrom
public import PathLaws.Frozen.KS.ShockCenter.RepresentsShockCenter
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import Mathlib.Probability.IdentDistrib
import PathLaws.Provider.KS.ShockCenter.ShockCenterEvolutionIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Shock recentering before evolution preserves the law of the shock-centered
pair at every positive time (S, Lemma 2.16, `lem:idempotence`, lines 1234–1259).
KS-E15 drops the unused parameter, sets the initial time to zero, and uses
equality of the two initial heights at the crossing. Both pairs use one field.

Use Proposition 2.3 for membership in the shock domain. In `eq:h_shift0`, change
variables in both integrable convolutions and pull out the initial height factors.
Condition on the entire initial pair and use `eq:Z_shift` on the common future
Green field at its now fixed crossing shift. The initial height factors give one
common subtracted height after taking logarithms. Apply `eq:h_shift1` and
Lemma 2.15 to cancel the spatial and vertical shifts. Use continuity of evaluation
and centering to read the resulting law on the pinned pair space. -/
theorem shockCenter_evolution_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Set.Ioi (0 : ℝ))
    (F : Ω → ↥ckpz × ↥ckpz) (hF : AEMeasurable F P)
    (hF_mem : ∀ᵐ ω ∂P, F ω ∈ X θ)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P)
    (h hSh : Ω → Set.Ici (0 : ℝ) → ↥ckpz × ↥ckpz)
    (hsol : ∀ᵐ ω ∂P, ∃ H : PhysicalHeightEvolution,
      is_physical_evolution (Z ω) H ∧
      ∀ hf : F ω ∈ X θ,
        isPhysicalPairFrom H (F ω) (h ω) ∧
          isPhysicalPairFrom H (shockCenter θ (F ω) hf) (hSh ω)) :
    ∀ (t : ℝ) (ht : 0 < t),
      let time : Set.Ici (0 : ℝ) := ⟨t, ht.le⟩
      ∃ g gSh : Ω → KPZErgodicity.HeightState × KPZErgodicity.HeightState,
        (∀ᵐ ω ∂P, representsShockCenter θ (h ω time) (g ω) ∧
          representsShockCenter θ (hSh ω time) (gSh ω)) ∧
        IdentDistrib g gSh P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shockCenter_evolution_identDistrib_provider P W hW Z hZ θ F hF hF_mem hF_indep h hSh hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
