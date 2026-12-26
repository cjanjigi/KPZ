module

public import PathLaws.Whittaker.Measure
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section

open MeasureTheory Filter PathLaws.Polymer.OCY
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker

/-- Compact finiteness for the product measure follows from
`sklyanin_measure_properties` and compact finiteness of Lebesgue measure. -/
private theorem spectralProduct_finite_on_compacts (N : ℕ) :
    IsFiniteMeasureOnCompacts (spectralProduct N) := by
  let : IsFiniteMeasureOnCompacts (sklyaninMeasure N) :=
    ⟨(sklyanin_measure_properties N).2.1⟩
  unfold spectralProduct
  infer_instance

/-- The permutation invariance in `sklyanin_measure_properties` extends to the
product with Lebesgue measure. -/
private theorem spectralProduct_perm (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))) :
    MeasurePreserving (fun p : TodaState N × ℝ => ((fun i => p.1 (σ i)), p.2))
      (spectralProduct N) (spectralProduct N) := by
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  exact ((sklyanin_measure_properties N).2.2.2 σ).prod (MeasurePreserving.id volume)

private noncomputable def spectralPerm {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    TodaState N ≃L[ℝ] TodaState N :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) σ.symm

private theorem spectralPerm_apply {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) :
    spectralPerm σ a = fun i => a (σ i) := by
  ext i
  change Equiv.piCongrLeft (fun _ => ℝ) σ.symm a i = _
  simp [Equiv.piCongrLeft_apply_eq_cast]

/-- Finite permutation averaging supplies the smooth symmetric approximation invoked
after Kozlowski's `ecriture isometrie UN pour fcts nulle sur diag`. -/
private theorem exists_symmetric_smooth_approx
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype G] [Group G]
    (T : G → E ≃L[ℝ] E) (hT : ∀ σ τ x, T (τ * σ) x = T σ (T τ x))
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ σ, MeasurePreserving (T σ) μ μ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hsym : ∀ σ, f ∘ T σ =ᵐ[μ] f) :
    ∃ g : ℕ → E → ℂ,
      (∀ k, HasCompactSupport (g k) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k) ∧
        ∀ σ x, g k (T σ x) = g k x) ∧
      Tendsto (fun k => eLpNorm (g k - f) 2 μ) atTop (𝓝 0) := by
  -- Choose smooth compact approximants at errors tending to zero.
  let ε (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have happrox (k : ℕ) :=
    hf.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num) (hε k)
  choose u hu_compact hu_smooth hu_error using happrox
  -- Average the pullbacks by all permutations. Each pullback preserves compact support
  -- and smoothness, and multiplying the permutation index by τ reindexes the sum.
  let c : ℝ := (Fintype.card G : ℝ)⁻¹
  let g (k : ℕ) : E → ℂ := c • ∑ σ : G, u k ∘ T σ
  refine ⟨g, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · apply HasCompactSupport.smul_left
      exact HasCompactSupport.finset_sum fun σ _ =>
        (hu_compact k).comp_homeomorph (T σ).toHomeomorph
    · apply ContDiff.const_smul c
      simpa only [← Finset.sum_apply] using
        (ContDiff.sum (s := Finset.univ) fun σ _ => (hu_smooth k).comp (T σ).contDiff)
    · intro τ x
      simp only [g, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, ← hT]
      exact congrArg (c • ·) (Equiv.sum_comp (Equiv.mulLeft τ) fun σ => u k (T σ x))
  -- Under a measure-preserving pullback, the error has the original seminorm
  -- because the target is invariant almost everywhere.
  let d (k : ℕ) (σ : G) : E → ℂ := u k ∘ T σ - f
  have hd (k : ℕ) (σ : G) : eLpNorm (d k σ) 2 μ ≤ ENNReal.ofReal (ε k) := by
    have heq : d k σ =ᵐ[μ] (u k - f) ∘ T σ := by
      filter_upwards [hsym σ] with x hx
      change u k (T σ x) - f x = u k (T σ x) - f (T σ x)
      rw [show f (T σ x) = f x from hx]
    have hmeas : AEStronglyMeasurable (u k - f) μ :=
      (hu_smooth k).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [eLpNorm_congr_ae heq, eLpNorm_comp_measurePreserving hmeas (hμ σ), eLpNorm_sub_comm]
    exact hu_error k
  -- The mean of the constant family with value f is f.
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : c • (∑ _ : G, f) = f := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  -- Apply the finite-sum triangle inequality to the mean of the errors.
  have hbound (k : ℕ) :
      eLpNorm (g k - f) 2 μ ≤ ‖c‖ₑ * ∑ _ : G, ENNReal.ofReal (ε k) := by
    have hdiff : g k - f = c • ∑ σ, d k σ := by
      rw [← hmean, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, eLpNorm_const_smul]
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (Finset.sum_le_sum fun σ _ => hd k σ)
  -- The finite sum of error bounds and its fixed scalar multiple tend to zero.
  have hε_lim : Tendsto (fun k => ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero, ε]
      using ENNReal.tendsto_ofReal h
  have hsum : Tendsto (fun k => ∑ _ : G, ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (s := Finset.univ) fun (_ : G) _ => hε_lim)
  have hlim : Tendsto (fun k => ‖c‖ₑ * ∑ _ : G, ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr (enorm_ne_top (x := c)))
  exact tendsto_const_nhds.squeeze hlim (fun _ => zero_le) hbound

/-- Density of the smooth symmetric tests used in Kozlowski's `ecriture isometrie UN pour fcts nulle sur diag`
and the product tests used in `Prop charactere isometrique J`. -/
theorem symmetric_test_density (N : ℕ) :
    (∀ f : TodaState N → ℂ, MemLp f 2 (sklyaninMeasure N) →
      (∀ σ : Equiv.Perm (Fin (N + 1)),
        (fun a => f (fun i => a (σ i))) =ᵐ[sklyaninMeasure N] f) →
      ∃ g : ℕ → TodaState N → ℂ, (∀ k, spectralTest N (g k)) ∧
        Tendsto (fun k => eLpNorm (g k - f) 2 (sklyaninMeasure N)) atTop (𝓝 0)) ∧
    (∀ f : TodaState N × ℝ → ℂ, MemLp f 2 (spectralProduct N) →
      (∀ σ : Equiv.Perm (Fin (N + 1)),
        (fun p => f ((fun i => p.1 (σ i)), p.2)) =ᵐ[spectralProduct N] f) →
      ∃ g : ℕ → TodaState N × ℝ → ℂ, (∀ k, productTest N (g k)) ∧
        Tendsto (fun k => eLpNorm (g k - f) 2 (spectralProduct N)) atTop (𝓝 0)) := by
  have hT (σ τ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) :
      spectralPerm (τ * σ) a = spectralPerm σ (spectralPerm τ a) := by
    simp only [spectralPerm_apply, Equiv.Perm.mul_apply]
  constructor
  · -- The accepted measure theorem supplies both hypotheses on the spectral measure.
    intro f hf hsym
    have hμ := sklyanin_measure_properties N
    let : IsFiniteMeasureOnCompacts (sklyaninMeasure N) := ⟨hμ.2.1⟩
    obtain ⟨g, hg, hlim⟩ := exists_symmetric_smooth_approx spectralPerm hT
      (fun σ => by
        rw [show (⇑(spectralPerm σ) : TodaState N → TodaState N) = _ from
          funext (spectralPerm_apply σ)]
        exact hμ.2.2.2 σ) hf
      (fun σ => by simpa only [Function.comp_def, spectralPerm_apply] using hsym σ)
    refine ⟨g, fun k => ⟨(hg k).1, (hg k).2.1, ?_⟩, hlim⟩
    intro σ a
    simpa only [spectralPerm_apply] using (hg k).2.2 σ a
  · -- On the product, leave the real coordinate fixed.
    intro f hf hsym
    let T (σ : Equiv.Perm (Fin (N + 1))) :=
      (spectralPerm σ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    have hTa (σ : Equiv.Perm (Fin (N + 1))) (p : TodaState N × ℝ) :
        T σ p = ((fun i => p.1 (σ i)), p.2) := by
      change (spectralPerm σ p.1, p.2) = _
      rw [spectralPerm_apply]
    have hTT (σ τ : Equiv.Perm (Fin (N + 1))) (p : TodaState N × ℝ) :
        T (τ * σ) p = T σ (T τ p) := by
      simp only [hTa, Equiv.Perm.mul_apply]
    let : IsFiniteMeasureOnCompacts (spectralProduct N) := spectralProduct_finite_on_compacts N
    obtain ⟨g, hg, hlim⟩ := exists_symmetric_smooth_approx T hTT
      (fun σ => by
        rw [show (⇑(T σ) : TodaState N × ℝ → TodaState N × ℝ) = _ from funext (hTa σ)]
        exact spectralProduct_perm N σ) hf
      (fun σ => by simpa only [Function.comp_def, hTa] using hsym σ)
    refine ⟨g, fun k => ⟨(hg k).1, (hg k).2.1, ?_⟩, hlim⟩
    intro σ a t
    simpa only [hTa] using (hg k).2.2 σ (a, t)

end PathLaws.Whittaker
