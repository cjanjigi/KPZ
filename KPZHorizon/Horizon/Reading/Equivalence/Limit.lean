module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Frozen.OCY.ScalingLimit.ExistsOcyScalingCoupling
public import KPZHorizon.Frozen.OCY.BoundaryLimit.ExistsOcyBoundaryCoupling
public import KPZHorizon.Frozen.OCY.GridIntegral.GridIntegralTendsto

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The reading formulas use the same domains, measures and witnesses.
Each application checks the complete statement against its corresponding export.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- Theorem 3.9 and its proof. Name the initial and terminal points of the frozen coupling. -/
theorem exists_ocy_scaling_coupling_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsSpaceTimeWhiteNoise P W)
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β)) :
    ∃ S : ℕ+ → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] PlaneL2,
      IsScaledStripIsometry S ∧
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      IsBrownianRowCoupling P W S B ∧
      (∀ (N : ℕ+) (r : ℤ) (a b : ℝ), a ≤ b →
        W (S N (sdRowInterval r a b)) =ᵐ[P] fun ω => B N r ω b - B N r ω a) ∧
    ∃ Z : NormalizedGreenField Ω,
      IsNormalizedGreenField P W Z ∧
      HasMeasurableKernels β βN B Z ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ hK : ∀ (k : ℕ) (N : ℕ+) (p : ↥strictTimeOrderedQuadruples),
        MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : ∀ (k : ℕ) (p : ↥strictTimeOrderedQuadruples),
        MemLp (chaosDensity k (initialTime p) (initialPosition p)
          (terminalTime p) (terminalPosition p)) 2 volume,
      (∀ (N : ℕ+) (s x t y : ℝ) (hst : s < t),
        scaledChaosTerm P 0 (I 0) N ⟨(s, x, t, y), hst⟩ (hK 0 N ⟨(s, x, t, y), hst⟩) =
          scaledPoisson N t y s x • Lp.const 2 P (1 : ℝ)) ∧
      (∀ (s x t y : ℝ) (hst : s < t),
        greenChaosTerm P 0 (I 0) ⟨(s, x, t, y), hst⟩ (hR 0 ⟨(s, x, t, y), hst⟩) =
          heat (t - s) (y - x) • Lp.const 2 P (1 : ℝ)) ∧
      ∀ p : ↥strictTimeOrderedQuadruples,
        (∀ N : ℕ+,
          ∃ hZN : MemLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) 2 P,
            HasSum (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
              scaledChaosTerm P k (I k) N p (hK k N p))
              (hZN.toLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p))) ∧
        (∃ hZ : MemLp (fun ω => sheGreen (Z ω) β p) 2 P,
          HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k p))
            (hZ.toLp (fun ω => sheGreen (Z ω) β p))) ∧
        (∀ k : ℕ,
          (∀ N : ℕ+, Integrable (fun ω =>
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun (N : ℕ+) ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) atTop
          (fun ω => sheGreen (Z ω) β p) (fun _ => P) P := by
  -- Group the row laws and evaluations at the chosen isometry, keeping the interval identity.
  obtain ⟨S, hS, B, hm, hb, hi, hw, hint, Z, hz, hmz, hmk, hchaos⟩ :=
    KPZHorizon.exists_ocy_scaling_coupling P W hW β hβ βN hβN
  -- Evaluate both constant terms from (s,x) to (t,y) in this same coupling.
  obtain ⟨I, hI, hK, hR, hPoisson, hheat, hlimit⟩ := hchaos
  exact ⟨S, hS, B, ⟨hm, hb, hi, hw⟩, hint, Z, hz, ⟨hmz, hmk⟩, I, hI, hK, hR,
    fun N s x t y hst => hPoisson N ⟨(s, x, t, y), hst⟩,
    fun s x t y hst => hheat ⟨(s, x, t, y), hst⟩, hlimit⟩

/-- Lemma 3.10. Transport the frozen result to the horizon notation. -/
theorem exists_ocy_boundary_coupling_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsSpaceTimeWhiteNoise P W)
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β)) :
    ∃ S : ℕ+ → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] PlaneL2,
      IsScaledStripIsometry S ∧
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      IsBrownianRowCoupling P W S B ∧
    ∃ Z : NormalizedGreenField Ω,
      IsNormalizedGreenField P W Z ∧
      HasMeasurableKernels β βN B Z ∧
      (∀ p : ↥strictTimeOrderedQuadruples,
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ f : Ω → ℝ → ℝ,
        Measurable (Function.uncurry f) → (∀ (ω : Ω) (x : ℝ), 0 < f ω x) →
        HasBoundaryMeanGrowth P f →
        IsIndependentOfEachKernel P β βN B Z f →
        ∀ (t y : ℝ) (ht : 0 < t),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → ℝ, ∃ V : Ω → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧ Integrable V P ∧
          (∀ᵐ ω ∂P, SheSolutionValue (Z ω) β 0 t y ht (f ω) (V ω)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N →
            IsScaledBoundaryValue (fun r => B N r ω) (βN N) N t y ht (f ω) (U N ω)) ∧
          (∀ N : ℕ+, N₀ ≤ N → Integrable (U N) P ∧
            Integrable (fun ω => |U N ω - V ω|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω, |U N ω - V ω| ∂P) atTop (𝓝 0)) ∧
      (∀ (k : ℕ) (f : Fin k → Ω → ℝ → ℝ),
        (∀ i : Fin k, Measurable (Function.uncurry (f i))) →
        (∀ (i : Fin k) (ω : Ω) (x : ℝ), 0 < f i ω x) →
        (∀ i : Fin k, HasBoundaryMeanGrowth P (f i)) →
        (∀ i : Fin k, IsIndependentOfEachKernel P β βN B Z (f i)) →
        ∀ (t : ℝ) (ht : 0 < t) (m : ℕ) (y : Fin m → ℝ),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → Fin k → Fin m → ℝ,
        ∃ V : Ω → Fin k → Fin m → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧
          (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => V ω i j) P) ∧
          (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin m),
            SheSolutionValue (Z ω) β 0 t (y j) ht (f i ω) (V ω i j)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N → ∀ (i : Fin k) (j : Fin m),
            IsScaledBoundaryValue (fun r => B N r ω) (βN N) N t (y j) ht
              (f i ω) (U N ω i j)) ∧
          (∀ N : ℕ+, N₀ ≤ N →
            (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => U N ω i j) P) ∧
            Integrable (fun ω => ∑ i : Fin k, ∑ j : Fin m,
              |U N ω i j - V ω i j|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ∑ i : Fin k, ∑ j : Fin m, |U N ω i j - V ω i j| ∂P) atTop (𝓝 0) ∧
          TendstoInDistribution U atTop V (fun _ => P) P) := by
  -- Retain one coupling for both boundary limits.
  obtain ⟨S, hS, B, hm, hb, hi, hw, Z, hz, hmz, hmk, hlim, hone, hmany⟩ :=
    KPZHorizon.exists_ocy_boundary_coupling P W hW β hβ βN hβN
  refine ⟨S, hS, B, ⟨hm, hb, hi, hw⟩, Z, hz, ⟨hmz, hmk⟩, hlim, ?_, ?_⟩
  · -- Split the two independence clauses for one profile.
    exact fun f hf hp hg hind => hone f hf hp hg hind.1 hind.2
  · -- Split each coordinate separately, with the same collection of profiles.
    exact fun k f hf hp hg hind =>
      hmany k f hf hp hg (fun i => (hind i).1) (fun i => (hind i).2)

/-- Lemma 3.11. Transport the frozen result to the horizon notation. -/
theorem grid_integral_tendsto_reading (k : ℕ) (hk : 0 < k) (s t : ℝ) (hst : s < t) :
    (∀ N : ℕ+, Integrable (gridDensity k N s t) volume) ∧
      Integrable (limitDensity k (t - s)) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, gridDensity k N s t v) atTop
        (nhds (∫ v, limitDensity k (t - s) v)) := KPZHorizon.grid_integral_tendsto k hk s t hst

end

end KPZHorizon.Horizon.Reading.Transfer
