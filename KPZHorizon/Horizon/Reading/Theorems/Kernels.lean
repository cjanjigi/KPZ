module

public import KPZHorizon.Horizon.Reading.Definitions.Scaling
public import KPZHorizon.Horizon.Reading.Equivalence.Polymer
public import KPZHorizon.Horizon.Reading.Equivalence.Integral

/-! # Poisson estimates and polymer expansions

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§3.2. The normalization removes the exponential growth and the Brownian variance term.
Each Itô integral is identified by continuity from predictable step processes.

| Source | Lean |
| --- | --- |
| Lemma 3.4 | exists_poisson_product_bound |
| Lemma 3.4 | poisson_majorant_integral |
| Lemma 3.5 | exists_restarted_mild_solution |
| Lemma 3.6 and its proof, with KH-E39 and KH-E41 | exists_polymer_chaos_expansion |
| Lemma 3.6, positive order and gap (KH-E39) | exists_chaos_variance_bound |
| Lemma 3.7 and its proof (KH-E42) | exists_strip_coupling |
| Lemma 3.8(i) | scaledPoisson_tendsto_heat |
| Lemma 3.8(ii) | weighted_kernel_integral_tendsto |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Lemma 3.4. The product of squared Poisson transitions is bounded by Cᵏ times the simplex
majorant. One constant works for every positive order, including paths with repeated levels
(KH-E38). -/
theorem exists_poisson_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ n m : ℤ, m ≤ n → ∀ y x : ℝ, x < y →
        ∀ nv : levelSimplex k m n, ∀ yv : timeSimplex k x y,
          poissonSqProduct k m n x y nv yv ≤ C ^ k * poissonG k m n x y nv yv :=
  Transfer.poisson_sq_product_bound_reading

/-- Lemma 3.4. For each positive order and each ordered set of levels, the simplex majorant is
integrable and its integral is the displayed factorial expression. -/
theorem poisson_majorant_integral (k : ℕ) (hk : 0 < k) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂simplexMeasure k x y) =
        (2 : ℝ) ^ (2 * (n - m).toNat) * ((n - m).toNat.factorial : ℝ) ^ 2 *
            (y - x) ^ k * poissonMass (n - m) (y - x) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) :=
  Transfer.poisson_g_integral_reading k hk n m hmn y x hxy nv

/-- Lemma 3.5. From any starting location and restart time, the normalized kernel satisfies the
mild equation with a finite sum of Itô integrals against forward Brownian increments (KH-E37).
The integral operators are specified on predictable steps. -/
theorem exists_restarted_mild_solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) :
     IsBrownianVectorOn
        (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1))
        1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P ∧
    ∃ I : Set.Icc mn.1.1 mn.1.2 → Set.Iic T →
        elementaryIntegralDomain
          (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)) T P
          →L[ℝ] Lp ℝ 2 P,
      (∀ j t, IsItoIntegral
        (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)) T P
        (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) j t (I j t)) ∧
    ∀ ε : Set.Iic T,
    ∃ (F : Set.Iic T → Set.Icc mn.1.1 mn.1.2 →
        elementaryIntegralDomain
          (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)) T P)
      (J : Set.Icc mn.1.1 mn.1.2 → Set.Iic T → Ω → ℝ),
      (∀ t : Set.Iic T, ε ≤ t → ∀ j : Set.Icc mn.1.1 mn.1.2,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t j).1 z = deterministicKernelInput
            (sdPoissonKernel mn.1.2 j.1) (forwardKernel B γ mn j x) ε t z.1 z.2) ∧
        J j t =ᵐ[P] (I j t (F t j) : Ω → ℝ)) ∧
      ∀ᵐ ω ∂P,
        (∀ j : Set.Icc mn.1.1 mn.1.2,
          ContinuousOn (fun t => J j t ω) (Set.Icc ε ⟨T, le_rfl⟩)) ∧
        ∀ t : Set.Iic T, ε ≤ t →
          normalizedKernel (fun r => B r ω) γ mn
            ⟨(x, x + (t.1 : ℝ)), le_add_of_nonneg_right t.1.2⟩ =
          (∑ j : Set.Icc mn.1.1 mn.1.2,
            sdPoissonKernel mn.1.2 j.1 (t.1 : ℝ) (ε.1 : ℝ) *
              forwardKernel B γ mn j x ε.1 ω) +
          γ.1 * ∑ j : Set.Icc mn.1.1 mn.1.2, J j t ω :=
  Transfer.ySd_restarted_mild_reading P B hBmeas hB hindep γ mn x T

/-- Lemma 3.6 and its proof, with KH-E39 and KH-E41. The normalized partition function has an
L² chaos expansion and a second moment identity. KH-E39 gives the boundary cases. Orthogonality
comes from the proof of Lemma 3.6 and the factorial remainder bound from KH-E41. -/
theorem exists_polymer_chaos_expansion {Ω : Type*} [MeasurableSpace Ω]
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
  Transfer.exists_sd_chaos_expansion_reading P B hBmeas hB hindep

/-- Lemma 3.6. For positive order, positive level gap and positive duration, one constant bounds
the second moment of each chaos term (KH-E39). -/
theorem exists_chaos_variance_bound :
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
              Real.Gamma (((k : ℝ) + 1) / 2)) :=
  Transfer.sdChaosTerm_variance_bound_reading

/-- Lemma 3.7 and its proof. The lemma couples independent two-sided Brownian rows to W and
expands the normalized polymer in multiple Wiener integrals. The proof evaluates W on the
strip [r, r+1) with the signed interval from 0 to u to obtain Bᵣ(u). The strip isometry
makes this construction explicit on all of L²(ℤ × ℝ, counting × Lebesgue) by sending f to
(v,x) ↦ f(⌊v⌋,x) in L²(ℝ², Lebesgue) (KH-E42). -/
theorem exists_strip_coupling {Ω : Type*} [MeasurableSpace Ω]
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
  Transfer.exists_strip_coupling_reading P W hW

/-- Lemma 3.8(i). For strictly ordered endpoint times the rescaled Poisson transition density
converges pointwise to the heat kernel (KH-E43). -/
theorem scaledPoisson_tendsto_heat (s x t y : ℝ) (hst : s < t) :
    Tendsto (fun N : ℕ+ => scaledPoisson N t y s x) atTop
      (𝓝 (heat (t - s) (y - x))) :=
  Transfer.pN_tendsto_heat_reading s x t y hst

/-- Lemma 3.8(ii). For positive duration, the integrals of integer powers of the rescaled
Poisson kernel with exponential weight converge to the corresponding heat integrals. The
finite integrals are eventually well defined (KH-E44). -/
theorem weighted_kernel_integral_tendsto (t y α : ℝ) (ht : 0 < t)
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
  Transfer.integral_exp_abs_mul_pN_pow_tendsto_reading t y α ht hα M hM

end

end KPZHorizon.Horizon.Reading
