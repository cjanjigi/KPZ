module

public import PathLaws.Whittaker.Defs
import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws.Whittaker

noncomputable section

-- Rescale the pairing to absorb the factor 2π in Mathlib's Fourier character.
private def boundaryPairing (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ •
    ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight (ContinuousLinearMap.proj j)

private theorem boundaryPairing_apply {n : ℕ} (d v : Fin n → ℝ) :
    boundaryPairing n d v = (2 * Real.pi)⁻¹ * ∑ j, v j * d j := by
  simp only [boundaryPairing, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm (d _) (v _)]

private theorem boundaryFourierIntegrand_eq {n : ℕ} (B : (Fin n → ℝ) → ℂ) (v d : Fin n → ℝ) :
    boundaryFourierIntegrand B v d = Real.fourierChar (-boundaryPairing n d v) • B d := by
  rw [boundaryFourierIntegrand, Circle.smul_def, Real.fourierChar_apply, mul_comm (B d)]
  refine congrArg (fun z : ℂ ↦ Complex.exp z * B d) ?_
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_neg, boundaryPairing_apply, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul, Complex.ofReal_neg]
  ring

private theorem boundaryFourier_eq {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (hB : ∀ v, Integrable (boundaryFourierIntegrand B v)) (v : Fin n → ℝ) :
    boundaryFourier B hB v =
      VectorFourier.fourierIntegral Real.fourierChar volume (boundaryPairing n).toLinearMap₁₂ B v :=
  integral_congr_ae <| Filter.Eventually.of_forall (boundaryFourierIntegrand_eq B v)

private theorem pow_mul_norm_boundaryFourier_le {n : ℕ} {B : (Fin n → ℝ) → ℂ}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (hD : ∀ k, Integrable (iteratedFDeriv ℝ k B))
    (hI : ∀ v, Integrable (boundaryFourierIntegrand B v)) (M : ℕ) (v : Fin n → ℝ) (j : Fin n) :
    ‖v j‖ ^ M * ‖boundaryFourier B hI v‖ ≤ ∫ d, ‖iteratedFDeriv ℝ M B d‖ := by
  let L := boundaryPairing n
  let e : Fin n → ℝ := Pi.single j 1
  let directions : Fin M → Fin n → ℝ := fun _ ↦ e
  -- Repeated integration by parts transfers the derivatives to the Fourier phase.
  have hIBP := VectorFourier.fourierIntegral_iteratedFDeriv L (μ := volume)
    (N := ⊤) hB (fun k _ ↦ hD k) (n := M) le_top
  -- Differentiating the phase in coordinate j contributes a factor of modulus ‖v j‖.
  have hfreq : 2 * Real.pi * L e v = v j := by
    change 2 * Real.pi * boundaryPairing n e v = v j
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    rw [boundaryPairing_apply, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk
      simp [e, Pi.single_eq_of_ne hk]
    · simp
  have hfactor : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ * ‖L e v‖ = ‖v j‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_real, ← norm_mul, hfreq]
  have hphase :
      ‖VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
          (iteratedFDeriv ℝ M B) v directions‖ =
        ‖v j‖ ^ M * ‖boundaryFourier B hI v‖ := by
    rw [hIBP, VectorFourier.fourierPowSMulRight_apply, boundaryFourier_eq]
    simp only [directions, neg_apply, ContinuousLinearMap.flip_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow, norm_neg,
      ← mul_assoc, ← mul_pow, hfactor, L]
  -- The coordinate vector has norm one, so this evaluation is bounded by the operator norm.
  calc
    _ = ‖VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
          (iteratedFDeriv ℝ M B) v directions‖ := hphase.symm
    _ ≤ ‖VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
          (iteratedFDeriv ℝ M B) v‖ := by
        simpa only [directions, e, Pi.norm_single, norm_one, Finset.prod_const, one_pow, mul_one]
          using ContinuousMultilinearMap.le_opNorm
            (VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
              (iteratedFDeriv ℝ M B) v) directions
    _ ≤ _ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Uniform integrable Fourier tails for smooth amplitude families with common compact support,
as used in Astra (17)–(18) and in the uniform phase limit after (25). -/
theorem boundary_fourier_uniform_tail {ι : Type*} (n : ℕ)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (B : ι → (Fin n → ℝ) → ℂ) (hB : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i))
    (hK' : ∀ i, tsupport (B i) ⊆ K)
    (hderiv : ∀ k : ℕ, ∃ C : ℝ, ∀ i d, ‖iteratedFDeriv ℝ k (B i) d‖ ≤ C) :
    ∃ hi : ∀ i v, Integrable (boundaryFourierIntegrand (B i) v),
      ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i v,
        ‖boundaryFourier (B i) (hi i) v‖ ≤ C * (1 + ‖v‖) ^ (-(M : ℤ)) := by
  classical
  -- All derivative integrals are supported on K and bounded by its volume times a seminorm.
  have hMass : ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ i,
      Integrable (iteratedFDeriv ℝ k (B i)) ∧ (∫ d, ‖iteratedFDeriv ℝ k (B i) d‖) ≤ D := by
    intro k
    obtain ⟨C, hC⟩ := hderiv k
    refine ⟨1 + max C 0 * volume.real K, by positivity, ?_⟩
    intro i
    have hsupp := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := B i) k).trans (hK' i)
    have hcomp := hK.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hint : Integrable (iteratedFDeriv ℝ k (B i)) :=
      ((hB i).continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport hcomp
    refine ⟨hint, ?_⟩
    have houtside (d : Fin n → ℝ) (hd : d ∉ K) : ‖iteratedFDeriv ℝ k (B i) d‖ = 0 :=
      norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (fun h ↦ hd (hsupp h)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
    calc
      _ ≤ ∫ _ in K, max C 0 :=
        setIntegral_mono_on hint.norm.integrableOn (integrableOn_const hK.measure_ne_top)
          hK.isClosed.measurableSet (fun d _ ↦ (hC i d).trans (le_max_left _ _))
      _ = max C 0 * volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  choose D hDpos hD using hMass
  have hBint (i : ι) : Integrable (B i) := by
    have hcomp := hK.of_isClosed_subset (isClosed_tsupport _) (hK' i)
    exact (hB i).continuous.integrable_of_hasCompactSupport hcomp
  -- The phase has unit modulus, so it preserves absolute integrability.
  have hi (i : ι) (v : Fin n → ℝ) : Integrable (boundaryFourierIntegrand (B i) v) := by
    rw [funext (boundaryFourierIntegrand_eq (B i) v)]
    exact (Real.fourierIntegral_convergent_iff' (boundaryPairing n) v).2 (hBint i)
  refine ⟨hi, ?_⟩
  intro M
  refine ⟨(2 : ℝ) ^ M * (D 0 + D M), mul_pos (by positivity) (add_pos (hDpos 0) (hDpos M)), ?_⟩
  intro i v
  have hweight : 0 < 1 + ‖v‖ := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hweight M)]
  by_cases hv : ‖v‖ ≤ 1
  · -- For bounded frequencies the integral of the original amplitude suffices.
    have hzero : ‖boundaryFourier (B i) (hi i) v‖ ≤ D 0 := by
      rw [boundaryFourier_eq]
      refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
      simpa only [norm_iteratedFDeriv_zero] using (hD 0 i).2
    calc
      _ ≤ D 0 * (2 : ℝ) ^ M :=
        mul_le_mul hzero (pow_le_pow_left₀ hweight.le (by linarith only [hv]) M)
          (by positivity) (hDpos 0).le
      _ ≤ _ := by
        rw [mul_comm (D 0)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hDpos M).le) (by positivity)
  · -- At high frequency choose a coordinate attaining the sup norm.
    have hvpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv)
    have : Nonempty (Fin n) := by
      by_contra h
      have hnorm := (pi_norm_le_iff_of_nonneg (x := v) (r := 0) le_rfl).2 fun j ↦
        (h ⟨j⟩).elim
      exact hvpos.not_ge hnorm
    obtain ⟨j, hmax⟩ := (IsGreatest.pi_norm v).1
    have hlarge : 1 + ‖v‖ ≤ 2 * ‖v j‖ := by linarith only [hmax, lt_of_not_ge hv]
    have hdecay : ‖v j‖ ^ M * ‖boundaryFourier (B i) (hi i) v‖ ≤ D M :=
      (pow_mul_norm_boundaryFourier_le (hB i) (fun k ↦ (hD k i).1) (hi i) M v j).trans
        (hD M i).2
    calc
      _ ≤ ‖boundaryFourier (B i) (hi i) v‖ * (2 * ‖v j‖) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hweight.le hlarge M) (norm_nonneg _)
      _ = (2 : ℝ) ^ M * (‖v j‖ ^ M * ‖boundaryFourier (B i) (hi i) v‖) := by
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdecay.trans (le_add_of_nonneg_left (hDpos 0).le))
        (by positivity)

end

end PathLaws.Whittaker
