module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProductBound
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonGIntegral
public import KPZHorizon.Frozen.OCY.Chaos.ExistsSdChaosExpansion
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosTermVarianceBound
public import KPZHorizon.Frozen.OCY.StripCoupling.ExistsStripCoupling
public import KPZHorizon.Frozen.OCY.PoissonHeat.PNTendstoHeat
public import KPZHorizon.Frozen.OCY.PoissonHeat.IntegralExpAbsMulPNPowTendsto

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

/-- Lemma 3.4. Transport the frozen result to the horizon notation. -/
theorem poisson_sq_product_bound_reading :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ n m : ℤ, m ≤ n → ∀ y x : ℝ, x < y →
        ∀ nv : levelSimplex k m n, ∀ yv : timeSimplex k x y,
          poissonSqProduct k m n x y nv yv ≤ C ^ k * poissonG k m n x y nv yv :=
            KPZHorizon.poisson_sq_product_bound

/-- Lemma 3.4. Transport the frozen result to the horizon notation. -/
theorem poisson_g_integral_reading (k : ℕ) (hk : 0 < k) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂simplexMeasure k x y) =
        (2 : ℝ) ^ (2 * (n - m).toNat) * ((n - m).toNat.factorial : ℝ) ^ 2 *
            (y - x) ^ k * poissonMass (n - m) (y - x) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) :=
            KPZHorizon.poisson_g_integral k hk n m hmn y x hxy nv

/-- Lemma 3.6. Transport the frozen result to the horizon notation. -/
theorem exists_sd_chaos_expansion_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P) :
    ∃ W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ,
      IsWhiteNoise sdNoiseMeasure P W ∧
      IsAtomlessMeasure sdNoiseMeasure ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → SdMultipleIntegral P W k,
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      (∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P 0 (I 0) mn xy (hK 0 mn xy) =
          (poissonMass (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) •
            Lp.const 2 P (1 : ℝ)) ∧
      (∀ (mn : LevelInterval) (x : ℝ) (k : ℕ), 1 ≤ k →
        sdChaosTerm P k (I k) mn ⟨(x, x), le_rfl⟩ (hK k mn _) = 0) ∧
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2) P ∧
        Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) =
          ∫ z, sdChaosKernel k mn xy z ^ 2
            ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∀ (k : ℕ) (m : ℤ) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
            (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k (I k) ⟨(m, m), le_rfl⟩ xy
          (hK k ⟨(m, m), le_rfl⟩ xy) : Ω → ℝ) ω ^ 2 ∂P) =
          poissonMass 0 (xy.1.2 - xy.1.1) ^ 2 *
            (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ)) ∧
      (∀ (k j : ℕ), k ≠ j → ∀ (mn : LevelInterval) (xy : OrderedEndpoints),
        Integrable (fun ω =>
          (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
            (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω) P ∧
        (∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω *
          (sdChaosTerm P j (I j) mn xy (hK j mn xy) : Ω → ℝ) ω ∂P) = 0) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => normalizedKernel (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k • sdChaosTerm P k (I k) mn xy (hK k mn xy))
            (hY.toLp (fun ω => normalizedKernel (fun r => B r ω) γ mn xy)) ∧
          Integrable (fun ω => normalizedKernel (fun r => B r ω) γ mn xy ^ 2) P ∧
          Summable (fun k => γ.1 ^ (2 * k) *
            ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ((∫ ω, normalizedKernel (fun r => B r ω) γ mn xy ^ 2 ∂P) =
            ∑' k, γ.1 ^ (2 * k) *
              ∫ ω, (sdChaosTerm P k (I k) mn xy (hK k mn xy) : Ω → ℝ) ω ^ 2 ∂P) ∧
          ∃ M : ℝ, 0 ≤ M ∧
            (∀ (j : Set.Icc mn.1.1 mn.1.2) (u : ℝ≥0),
              (u : ℝ) ≤ xy.1.2 - xy.1.1 →
                Integrable (fun ω => forwardKernel B γ mn j xy.1.1 u ω ^ 2) P ∧
                (∫ ω, forwardKernel B γ mn j xy.1.1 u ω ^ 2 ∂P) ≤ M) ∧
            ∀ k : ℕ,
              Integrable (fun ω =>
                sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2) P ∧
              (∫ ω, sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2 ∂P) ≤
                M * (γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) *
                  (xy.1.2 - xy.1.1)) ^ k / (k.factorial : ℝ) :=
                    KPZHorizon.exists_sd_chaos_expansion P B hBmeas hB hindep

/-- Lemma 3.6. Transport the frozen result to the horizon notation. -/
theorem sdChaosTerm_variance_bound_reading :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ),
      ∀ (k : ℕ), 1 ≤ k →
      ∀ I : SdMultipleIntegral P W k,
      ∀ (mn : LevelInterval), mn.1.1 < mn.1.2 →
      ∀ (xy : OrderedEndpoints), xy.1.1 < xy.1.2 →
      ∃ hK : MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
        Integrable (fun ω => (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2 ∂P) ≤
          C ^ k * (xy.1.2 - xy.1.1) ^ k *
              poissonMass (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
            ((mn.1.2 - mn.1.1 : ℝ) ^ ((k : ℝ) / 2) *
              Real.Gamma (((k : ℝ) + 1) / 2)) := KPZHorizon.sdChaosTerm_variance_bound

/-- Lemma 3.7. Transport the frozen result to the horizon notation. -/
theorem exists_strip_coupling_reading {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsSpaceTimeWhiteNoise P W) :
    ∃ S : Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℝ 2 sdNoiseMeasure,
        (S f : ℝ × ℝ → ℝ) =ᵐ[volume] stripLift (f : ℤ × ℝ → ℝ)) ∧
      IsWhiteNoise sdNoiseMeasure P (fun f => W (S f)) ∧
    ∃ B : ℤ → Ω → C(ℝ, ℝ),
      (∀ r, Measurable (B r)) ∧
      (∀ r, IsTwoSidedBrownianReal (B r) P) ∧ iIndepFun B P ∧
      (∀ (r : ℤ) (u : ℝ),
        (fun ω => B r ω u) =ᵐ[P] W (S (signedSdRowInterval r u))) ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (S (sdRowInterval r a b)) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ J : (k : ℕ) → SdMultipleIntegral P (fun f => W (S f)) k,
    ∃ hKsd : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (stripChaosKernel k mn xy) 2 volume,
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P k (J k) mn xy (hKsd k mn xy) =
          I k ((hK k mn xy).toLp (stripChaosKernel k mn xy))) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => normalizedKernel (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k •
            I k ((hK k mn xy).toLp (stripChaosKernel k mn xy)))
            (hY.toLp (fun ω => normalizedKernel (fun r => B r ω) γ mn xy)) :=
              KPZHorizon.exists_strip_coupling P W hW

/-- Lemma 3.8(i). Transport the frozen result to the horizon notation. -/
theorem pN_tendsto_heat_reading (s x t y : ℝ) (hst : s < t) :
    Tendsto (fun N : ℕ+ => scaledPoisson N t y s x) atTop
      (𝓝 (heat (t - s) (y - x))) := KPZHorizon.pN_tendsto_heat s x t y hst

/-- Lemma 3.8(ii). Transport the frozen result to the horizon notation. -/
theorem integral_exp_abs_mul_pN_pow_tendsto_reading (t y α : ℝ) (ht : 0 < t)
    (hα : 0 < α) (M : ℕ) (hM : 1 ≤ M) :
    Integrable (fun x : ℝ => Real.exp (α * |x|) * heat t (y - x) ^ M) ∧
      (∀ᶠ N : ℕ+ in atTop,
        0 < (M : ℝ) - α / Real.sqrt (N : ℝ) ∧
          IntegrableOn (fun x : ℝ => Real.exp (α * |x|) * scaledPoisson N t y 0 x ^ M)
            (Set.Iic (t * Real.sqrt (N : ℝ) + y))) ∧
      Tendsto (fun N : ℕ+ =>
        ∫ x in Set.Iic (t * Real.sqrt (N : ℝ) + y),
          Real.exp (α * |x|) * scaledPoisson N t y 0 x ^ M) atTop
        (𝓝 (∫ x : ℝ, Real.exp (α * |x|) * heat t (y - x) ^ M)) :=
          KPZHorizon.integral_exp_abs_mul_pN_pow_tendsto t y α ht hα M hM

end

end KPZHorizon.Horizon.Reading.Transfer
