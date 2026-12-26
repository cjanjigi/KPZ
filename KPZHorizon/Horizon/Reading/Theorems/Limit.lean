module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Horizon.Reading.Equivalence.Limit

/-! # The intermediate-disorder limit and its boundary values

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§3. The positive integer N indexes the scaling. ℕ contains zero.

| Source | Lean |
| --- | --- |
| Theorem 3.9 and its proof | exists_polymer_scaling_coupling |
| Lemma 3.10 | exists_polymer_boundary_coupling |
| Lemma 3.11 | grid_integral_tendsto |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Theorem 3.9 and its proof. When N^(1/4) β_N tends to β > 0, the rescaled partition functions
converge to the SHE kernel in L² and in law from (s,x) to (t,y) for each s < t and x,y.
The rescaled Poisson factor takes the terminal point (t,y) first, then the initial point (s,x).
The shear coupling for all endpoints and the L² estimate at each fixed chaos order come
from the proof of Theorem 3.9 (KH-E45 and KH-E46). -/
theorem exists_polymer_scaling_coupling {Ω : Type*} [MeasurableSpace Ω]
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
        (∃ hZ : MemLp (fun ω => Zₛ(Z ω, β) p) 2 P,
          HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k p))
            (hZ.toLp (fun ω => Zₛ(Z ω, β) p))) ∧
        (∀ k : ℕ,
          (∀ N : ℕ+, Integrable (fun ω =>
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            Zₛ(Z ω, β) p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            Zₛ(Z ω, β) p| ^ 2 ∂P) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun (N : ℕ+) ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) atTop
          (fun ω => Zₛ(Z ω, β) p) (fun _ => P) P :=
  Transfer.exists_ocy_scaling_coupling_reading P W hW β hβ βN hβN

/-- Lemma 3.10. Under the same temperature scaling, positive boundary functions with exponential
mean growth give L¹ convergence. The finite collection has joint convergence under the stated
independence of each profile from each kernel separately (KH-E51). -/
theorem exists_polymer_boundary_coupling {Ω : Type*} [MeasurableSpace Ω]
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
            Zₛ(Z ω, β) p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            Zₛ(Z ω, β) p| ^ 2 ∂P) atTop (𝓝 0)) ∧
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
          TendstoInDistribution U atTop V (fun _ => P) P) :=
  Transfer.exists_ocy_boundary_coupling_reading P W hW β hβ βN hβN

/-- Lemma 3.11. For positive chaos order and positive duration the floored simplex integrals
converge to the continuous simplex integral. -/
theorem grid_integral_tendsto (k : ℕ) (hk : 0 < k) (s t : ℝ) (hst : s < t) :
    (∀ N : ℕ+, Integrable (gridDensity k N s t) volume) ∧
      Integrable (limitDensity k (t - s)) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, gridDensity k N s t v) atTop
        (nhds (∫ v, limitDensity k (t - s) v)) :=
  Transfer.grid_integral_tendsto_reading k hk s t hst

end

end KPZHorizon.Horizon.Reading
