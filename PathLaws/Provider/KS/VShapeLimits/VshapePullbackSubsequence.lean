module

public import PathLaws.Frozen.KS.PairAttraction.PairAttraction
public import PathLaws.Frozen.KS.Spaces.V
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedProfile
public import PathLaws.Provider.KS.VShapeLimits.VshapePullbackSubsequenceAux
import PathLaws.Frozen.KS.VShapeLimits.EvolutionDecomposition
import PathLaws.Frozen.KS.VShapeLimits.EvolvedCenteredMixingV

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Theorem 1.7 (`thm:asconvergence`, `eq:asconvergence`), with KS-E3.
On the common event from `prop:spatially-homog-convergence`, every V-shaped
pullback sequence has a subsequence converging to a pinned mixture of the
shared limiting pair. The proof uses `lem:A_map`, `eq:VAid`, `prop:Vsolves`,
and the weighted mixture in `eq:tildeVdef` and `eq:tildeVreln`. -/
theorem vshape_pullback_subsequence_provider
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
              atTop (𝓝 (pinnedWeightedV ξ (fBar ω))) := by
  -- Proposition 2.11 supplies a shared past-measurable limit and identifies its law.
  obtain ⟨fBar, Q, hfBar, hLaw, hQ, hAttract, _⟩ := pair_attraction θ P W hW Z hZ H hH
  refine ⟨fBar, hfBar, hQ ▸ hLaw, ?_⟩
  filter_upwards [hH, hAttract] with ω hPhysical hPair
  -- The convergence in `eq:convergetofbar` extends to nonnegative durations.
  have hPinned (p : ↥(Y θ)) : Tendsto (fun T : Ici (0 : ℝ) =>
      pinnedEvolvedPair (H ω) p.1 (-T.1) 0 (neg_nonpos.mpr T.2))
      atTop (𝓝 (fBar ω)) :=
    pinnedEvolvedPair_tendsto_of_pullbackPair (H ω) p.1 (fBar ω) (hPair p.1 p.2)
  refine ⟨hPinned, ?_⟩
  intro f T _ hT
  -- Lemma 4.1 decomposes the initial V-shaped profile into a pair in the basin.
  let p : ↥(Y θ) := ⟨(decomposition θ f).1, (decomposition θ f).2.1⟩
  let e (n : ℕ) := evolvedPair (H ω) p.1 (-(T n).1) 0 (neg_nonpos.mpr (T n).2)
  let w (n : ℕ) := centeredMixingWeight (e n).1 (e n).2
  let q (n : ℕ) := pinnedEvolvedPair (H ω) p.1 (-(T n).1) 0 (neg_nonpos.mpr (T n).2)
  -- Evolve the two components, mix them, and pin the result as in `eq:tildeVreln`.
  have hMix (n : ℕ) : pinnedEvolvedProfile (H ω) f.1 (-(T n).1) 0
      (neg_nonpos.mpr (T n).2) = pinnedWeightedV (w n) (q n) := by
    have hEvolve := evolution_decomposition θ f (Z ω) (H ω) hPhysical
      (-(T n).1) 0 (neg_nonpos.mpr (T n).2)
    have hCenter := evolved_centered_mixingV (H ω) p.1.1 p.1.2
      (-(T n).1) 0 (neg_nonpos.mpr (T n).2)
    exact (congrArg (spatialCenterPinned 0) hEvolve).trans hCenter
  -- The pinned pair converges along the given sequence of durations.
  have hq : Tendsto q atTop (𝓝 (fBar ω)) := (hPinned p).comp hT
  -- Extract convergent weights and use mixture continuity on that subsequence.
  obtain ⟨φ, ξ, hφ, hLimit⟩ := pinnedWeightedV_tendsto_subseq w q (fBar ω) hq
  exact ⟨φ, ξ, hφ, hLimit.congr fun k => (hMix (φ k)).symm⟩

end PathLaws.KS

end
