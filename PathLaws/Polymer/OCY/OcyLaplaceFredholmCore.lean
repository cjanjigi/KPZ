module

public import PathLaws.Polymer.OCY.OcyLaplaceTransform
public import PathLaws.Polymer.OCY.OcyQFredholmConvergence

@[expose] public section

/-! The finite-rank O’Connell–Yor Laplace identity from the three external inputs. -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped ENNReal Topology

namespace KPZErgodicity.GridTail

section

/-- BCF `OConYorFluctThm`. Apply the finite transform with the three external inputs of `Neilpolyproof`. -/
theorem ocy_laplace_fredholm_of_deps
    (h_ocy_zero_drift_spectral_law : ∀ (N : ℕ) (τ : PositiveTime) (T : OCYTransform N),
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      let readout := fun B : InputPaths N =>
        fun j => T.1 (fun i => -B i) j τ
      let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
      Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ IsProbabilityMeasure μ ∧
      AEMeasurable readout P ∧ P.map readout = μ ∧
      (∀ᵐ B ∂P, ocyPartition N τ B = Real.exp (-readout B (Fin.last N))))
    (h_tendsto_q_whittaker_laplace : ∀ (N : ℕ) (τ u : PositiveTime),
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      let f := fun x : TodaState N => Real.exp (-u.1 * Real.exp (-x (Fin.last N)))
      let ζ := fun ε : PositiveTime =>
        (⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
          (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩ : Iio (0 : ℝ))
      (∀ ε, Integrable (qLaplaceTest N (qWhittakerQ ε) (ζ ε))
        (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
      Integrable f μ ∧
      Tendsto (fun ε : PositiveTime => ∫ lam, qLaplaceTest N (qWhittakerQ ε) (ζ ε) lam
        ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ)))
    (h_q_whittaker_laplace_fredholm : ∀ (N : ℕ) (q : QParameter)
    (γ : PositiveTime) (ζ : Iio (0 : ℝ)) (a : Ioo (0 : ℝ) 1),
    ∃ R δ : ℝ → ℝ, qLaplaceContourAdmissible q a.1 R δ ∧
      ∃ h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r'),
        ∃ hF : FredholmSeries volume (qFredholmKernel N q γ ζ a.1 R δ h),
          Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) ∧
          Complex.ofReal (∫ lam, qLaplaceTest N q ζ lam ∂(qWhittakerLaw N q γ)) =
            fredholmDet volume (qFredholmKernel N q γ ζ a.1 R δ h) hF)
    (N : ℕ) (τ u : PositiveTime) :
    let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
    let f := fun B => Real.exp (-u.1 * ocyPartition N τ B)
    ∃ (hK : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'))
      (hF : FredholmSeries volume (bcfOcyKernel N τ u hK)),
      Integrable f P ∧ Complex.ofReal (∫ B, f B ∂P) = fredholmDet volume (bcfOcyKernel N τ u hK) hF := by
  intro P f
  -- Step 1 and `remsym`: transfer the Whittaker limit to the Brownian law.
  obtain ⟨_, hBrownianIntegrable, hBrownianLimit⟩ :=
    tendsto_q_whittaker_laplace_ocy N τ u h_ocy_zero_drift_spectral_law
      h_tendsto_q_whittaker_laplace
  -- Step 2 with Astra §2E: use full-ray convergence and its contour identity.
  obtain ⟨ε₀, hε₀, hScaled, hClassical, hScaledSeries, hClassicalSeries,
      hContour, hDetLimit⟩ := bcf_q_scaled_fredholm_convergence N τ u
  let E := {ε : PositiveTime // ε.1 < ε₀}
  let e : E → ℝ := fun ε => ε.1.1
  let l := comap e (𝓝[>] (0 : ℝ))
  -- The real values of the restricted subtype still contain a right neighborhood of zero.
  have hRange : range e = Ioo 0 ε₀ := by
    ext x
    exact ⟨fun ⟨ε, hx⟩ => hx ▸ ⟨ε.1.2, ε.2⟩,
      fun hx => ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩⟩
  have : l.NeBot := by
    apply NeBot.comap_of_range_mem (f := 𝓝[>] (0 : ℝ)) inferInstance
    rw [hRange]
    exact Ioo_mem_nhdsGT hε₀
  -- Pull the probability-side limit back to the determinant's filter.
  have hRestrict : Tendsto (fun ε : E => ε.1) l
      (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    rw [tendsto_comap_iff]
    exact tendsto_comap
  have hRestrictedLimit := hBrownianLimit.comp hRestrict
  let qExpectation (ε : E) := Complex.ofReal
    (∫ lam, qLaplaceTest N (qWhittakerQ ε.1) (bcfQScaledZeta N τ ε.1 u) lam
      ∂(qWhittakerLaw N (qWhittakerQ ε.1) (qWhittakerGamma τ ε.1)))
  let scaledDet (ε : E) :=
    fredholmDet volume (bcfQScaledKernel N τ u ε.1 (hScaled ε)) (hScaledSeries ε)
  -- At vertex a = q, use the same admissible contour and guards in both identities.
  have hFiniteIdentity (ε : E) : qExpectation ε = scaledDet ε := by
    let q := qWhittakerQ ε.1
    obtain ⟨R, δ, hAdmissible, hEntry, hSeries, _, hQIdentity⟩ :=
      h_q_whittaker_laplace_fredholm N q (qWhittakerGamma τ ε.1)
        (bcfQScaledZeta N τ ε.1 u) q
    exact hQIdentity.trans (hContour ε R δ hAdmissible hEntry hSeries).symm
  -- The pointwise finite identity identifies the two complex limits.
  have hLimitIdentity := tendsto_nhds_unique_of_forall hRestrictedLimit hDetLimit hFiniteIdentity
  exact ⟨hClassical, hClassicalSeries, hBrownianIntegrable, hLimitIdentity⟩

end

end KPZErgodicity.GridTail
