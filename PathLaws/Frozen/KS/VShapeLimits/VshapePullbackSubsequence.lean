-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.State.QuotientReadouts
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import PathLaws.Frozen.KS.Spaces.Y0Borel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw

public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedProfile
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedWeightedV

import PathLaws.Provider.KS.VShapeLimits.VshapePullbackSubsequence

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S Theorem 1.7, `thm:asconvergence` and `eq:asconvergence`, with KS-E3.
At fixed θ, take the shared limiting pair from Proposition 2.11 on its common
event. For each initial profile and time sequence, extract a convergent
subsequence of weights in [0, 1] and use continuity of the pinned mixture. -/
theorem vshape_pullback_subsequence
    (θ : Ioi (0 : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ fBar : Ω → HeightState × HeightState,
      @Measurable Ω _ (noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)) inferInstance fBar ∧
      HasLaw fBar (nuTheta θ) P ∧
      ∀ᵐ ω ∂P, (∀ p : ↥(Y θ),
        Tendsto (fun T : Ici (0 : ℝ) => pinnedEvolvedPair (H ω) p.1 (-T.1) 0
          (neg_nonpos.mpr T.2)) atTop (𝓝 (fBar ω))) ∧
      ∀ (f : ↥(V θ)) (T : ℕ → Ici (0 : ℝ)),
        Monotone T → Tendsto T atTop atTop →
          ∃ (φ : ℕ → ℕ) (ξ : Icc (0 : ℝ) 1), StrictMono φ ∧
            Tendsto (fun k => pinnedEvolvedProfile (H ω) f.1 (-(T (φ k)).1) 0
              (neg_nonpos.mpr (T (φ k)).2))
              atTop (𝓝 (pinnedWeightedV ξ (fBar ω))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.vshape_pullback_subsequence_provider θ P W hW Z hZ H hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
