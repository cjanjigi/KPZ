module

public import PathLaws.Frozen.KS.PairAttraction.PullbackPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedWeightedV
import PathLaws.Frozen.KS.Mixing.WeightedVContinuous
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

@[expose] public section

namespace PathLaws.KS

open Filter KPZErgodicity Set
open scoped Topology PathLaws.KS.SpaceInstances

/-- The limit in `eq:convergetofbar` of S, Proposition 2.11
(`prop:spatially-homog-convergence`), extends from the positive durations of
`PathLaws.KS.pullbackPair` to the nonnegative durations of
`PathLaws.KS.pinnedEvolvedPair`, as used in the proof of `thm:asconvergence`. -/
theorem pinnedEvolvedPair_tendsto_of_pullbackPair
    (H : PhysicalHeightEvolution) (p : HeightProfile × HeightProfile)
    (pBar : HeightState × HeightState)
    (hp : Tendsto (pullbackPair H p) atTop (𝓝 pBar)) :
    Tendsto (fun T : Ici (0 : ℝ) =>
      pinnedEvolvedPair H p (-T.1) 0 (neg_nonpos.mpr T.2)) atTop (𝓝 pBar) := by
  -- Every duration beyond a positive threshold is itself positive.
  refine tendsto_atTop'.mpr fun s hs => ?_
  obtain ⟨bound, hbound⟩ := tendsto_atTop'.mp hp s hs
  refine ⟨⟨bound.1, bound.2.le⟩, fun T hT => ?_⟩
  have hpos : 0 < T.1 := lt_of_lt_of_le bound.2 hT
  -- At that duration both definitions evaluate the same pinned pair.
  exact hbound ⟨T.1, hpos⟩ hT

/-- In the proof of S, Theorem 1.7 (`thm:asconvergence`), compactness of the
weight interval and continuity of the mixture `eq:tildeVdef` give
`eq:asconvergence` once the pinned pairs converge. The proof applies
`PathLaws.KS.weightedV_continuous` on the pinned height space. -/
theorem pinnedWeightedV_tendsto_subseq
    (w : ℕ → Icc (0 : ℝ) 1) (p : ℕ → HeightState × HeightState)
    (pBar : HeightState × HeightState) (hp : Tendsto p atTop (𝓝 pBar)) :
    ∃ (φ : ℕ → ℕ) (ξ : Icc (0 : ℝ) 1), StrictMono φ ∧
      Tendsto (fun k => pinnedWeightedV (w (φ k)) (p (φ k))) atTop
        (𝓝 (pinnedWeightedV ξ pBar)) := by
  -- Compactness gives a convergent subsequence of weights.
  obtain ⟨ξ, φ, hφ, hξ⟩ := CompactSpace.tendsto_subseq w
  -- The pair converges along the same subsequence.
  have hpSubseq := hp.comp hφ.tendsto_atTop
  -- Restrict the continuous mixture map to pinned inputs and outputs.
  have hprofiles : Continuous (fun q : Icc (0 : ℝ) 1 × (HeightState × HeightState) =>
      (q.1, (q.2.1.1, q.2.2.1))) :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hmixture : Continuous (fun q : Icc (0 : ℝ) 1 × (HeightState × HeightState) =>
      pinnedWeightedV q.1 q.2) :=
    (weightedV_continuous.comp hprofiles).subtype_mk fun q => (pinnedWeightedV q.1 q.2).2
  exact ⟨φ, ξ, hφ, (hmixture.tendsto (ξ, pBar)).comp (hξ.prodMk_nhds hpSubseq)⟩

end PathLaws.KS

end
