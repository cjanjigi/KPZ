module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Uniqueness of the CDRP reconstruction from the supplied Green field. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Rational endpoint density identifies the Green-ratio cocycle in `eq:buslimhat`. -/
theorem dense_green_ratio_limit_unique_v2
    {z : GreensCDRP.NormalizedGreenFunction} {lam : ℝ} {b₁ b₂ : ContinuousCocycle}
    (h₁ : is_dense_green_ratio_limit_v2 z lam b₁)
    (h₂ : is_dense_green_ratio_limit_v2 z lam b₂) : b₁ = b₂ := by
  -- The two approximating sequences eventually give the same guarded Green ratio.
  have hrat (q : (ℚ × ℚ) × (ℚ × ℚ)) :
      b₁ (rationalCocycleEndpoint q) = b₂ (rationalCocycleEndpoint q) := by
    obtain ⟨v₁, hv₁, ht₁⟩ := h₁ q
    obtain ⟨v₂, hv₂, ht₂⟩ := h₂ q
    have heq : v₁ =ᶠ[atTop] v₂ := by
      filter_upwards [hv₁, hv₂] with n hn₁ hn₂
      obtain ⟨_, _, _, heq₁⟩ := hn₁
      obtain ⟨_, _, _, heq₂⟩ := hn₂
      exact heq₁.trans heq₂.symm
    -- Uniqueness of limits and injectivity of the exponential recover the cocycle.
    exact Real.exp_injective (tendsto_nhds_unique (ht₁.congr' heq) ht₂)
  -- Four rational casts have dense range; continuity extends the equality.
  have hdense : DenseRange rationalCocycleEndpoint :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have heq := hdense.equalizer b₁.continuous b₂.continuous (funext hrat)
  exact DFunLike.coe_injective heq

/-- Dense one-sided limits are unique, as used in `Busconthat`. -/
theorem dense_signed_limit_unique_v2
    {D : Set ℝ} (hD : Dense D)
    {c : DenseSlopeIndex D → ContinuousCocycle}
    {lam : ℝ} {sig : BusemannSign} {q : (ℝ × ℝ) × (ℝ × ℝ)} {v₁ v₂ : ℝ}
    (h₁ : dense_signed_limit D c lam sig q v₁)
    (h₂ : dense_signed_limit D c lam sig q v₂) : v₁ = v₂ := by
  -- Dense-set sequences approaching from each side make the comap filters nontrivial.
  cases sig with
  | minus =>
      obtain ⟨u, _, hu, ht⟩ := hD.exists_seq_strictMono_tendsto lam
      let uD : ℕ → DenseSlopeIndex D :=
        fun n => ⟨u n, (hu n).2⟩
      have htD : Tendsto uD atTop
          (comap (fun mu : DenseSlopeIndex D => (mu : ℝ))
            (𝓝[<] lam)) :=
        tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
          ⟨ht, Eventually.of_forall (fun n => (hu n).1)⟩)
      have : NeBot (comap
          (fun mu : DenseSlopeIndex D => (mu : ℝ))
          (𝓝[<] lam)) := htD.neBot
      exact tendsto_nhds_unique h₁ h₂
  | plus =>
      obtain ⟨u, _, hu, ht⟩ := hD.exists_seq_strictAnti_tendsto lam
      let uD : ℕ → DenseSlopeIndex D :=
        fun n => ⟨u n, (hu n).2⟩
      have htD : Tendsto uD atTop
          (comap (fun mu : DenseSlopeIndex D => (mu : ℝ))
            (𝓝[>] lam)) :=
        tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
          ⟨ht, Eventually.of_forall (fun n => (hu n).1)⟩)
      have : NeBot (comap
          (fun mu : DenseSlopeIndex D => (mu : ℝ))
          (𝓝[>] lam)) := htD.neBot
      exact tendsto_nhds_unique h₁ h₂

/-- Two CDRP original-noise Busemann reconstructions from the same supplied Green
field agree almost surely (manuscript `cor:what->w` and `Buscont`). -/
theorem original_noise_busemann_ae_unique_v2_provider (D : Set ℝ) (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B₁ B₂ : HermiteSobolev.HDual → SignedCocycle)
    (hB₁ : is_original_noise_busemann_v2 D P W Z B₁)
    (hB₂ : is_original_noise_busemann_v2 D P W Z B₂) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, B₁ ω = B₂ ω := by
  -- Work on the intersection of the two reconstruction events in the completed measure.
  obtain ⟨_, _, hD, _, _, _, hlim₁⟩ := hB₁
  obtain ⟨_, _, _, _, _, _, hlim₂⟩ := hB₂
  filter_upwards [hlim₁, hlim₂] with ω hω₁ hω₂
  have hrat (lam : D) : B₁ ω lam.1 .minus = B₂ ω lam.1 .minus :=
    dense_green_ratio_limit_unique_v2 (hω₁.1 lam) (hω₂.1 lam)
  -- Both signed extensions now use the same continuous cocycles at slopes in D.
  have heval : (fun mu : DenseSlopeIndex D => B₁ ω mu.1 .minus) =
      (fun mu : DenseSlopeIndex D => B₂ ω mu.1 .minus) := by
    funext mu
    exact hrat mu
  -- One-sided limit uniqueness identifies every slope, sign and endpoint.
  funext lam sig
  apply ContinuousMap.ext
  intro q
  have h₁ := hω₁.2 lam sig q
  have h₂ := hω₂.2 lam sig q
  rw [← heval] at h₂
  exact dense_signed_limit_unique_v2 hD h₁ h₂

end KPZErgodicity

end
