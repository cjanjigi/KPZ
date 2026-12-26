module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBasinPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal
universe u

set_option linter.unusedVariables false in
/-- The basin pullback in `thm:1f1s.att`, assuming sampled line attraction from KM-PROVE-RT-SYNC-SAMPLED-WIRE. -/
theorem basin_pullback_ae_of_deps
    (h_sampled_line_attraction_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B)
          (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N) (hD : is_she_cocycle M N D)
          (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T),
      ∀ᵐ ω ∂M.probability, ∀ lam ∉ exceptionalSlopes (B ω), ∀ sig : BusemannSign,
            ∀ (f : T → AppendixCExtension.Profile),
              (fun t => positiveProfile (f t)) ∈ sampledInitialDataClass lam T →
              ∃ u : State, IsAttractorClass (B ω) lam sig u ∧
                Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
                  (AppendixCExtension.normalize (f t))) (sampledPositiveInfinity T) (𝓝 u)) {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam sig, lam ∉ exceptionalSlopes (B ω) →
      HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)
 := by
  filter_upwards [h_sampled_line_attraction_provider (Ω := Ω) M B hB N D hD T hT hunbounded, hA] with ω hs ha
  intro lam sig hlam g hg
  obtain ⟨f, hf, hclass⟩ := hg
  -- Apply sampled attraction to the profiles at the shifted samples.
  obtain ⟨u, hu, hlim⟩ := hs lam hlam sig (fun t => f (M.noiseShift (-(t.1 : ℝ)) ω)) (hclass ω)
  -- The normalized representative of an attractor class is unique.
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨q, hq, hqA⟩ := ha lam sig
  have hpq : p = q := by
    apply Subtype.ext
    funext x
    exact (hp x).trans (hq x).symm
  have huA : u = A ω lam sig := by
    rw [← hpu, ← hqA, hpq]
  rw [huA] at hlim
  simpa only [hf] using hlim

end KPZErgodicity.RealizationTransfer.Proofs
end
