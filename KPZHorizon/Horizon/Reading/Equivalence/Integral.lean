module

public import KPZHorizon.Horizon.Reading.Definitions.Polymer
public import KPZHorizon.Frozen.OCY.Mild.YSdRestartedMild

public import PathLaws.Frozen.BI.P12L2Integral.BrownianIntegralL2Elementary

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
Lemma 3.5. The unique continuous extension is displayed by its action on steps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- Lemma 3.5. Repack the same predictable steps, retaining their endpoint information. -/
private def pack {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P) : PathLaws.PredictableElementary ℱ T P :=
  ⟨H.count, H.left, H.right, H.left_le_right, H.coeff, H.measurable_coeff, H.memLp_coeff⟩

/-- Lemma 3.5. Equality of the elementary generators identifies their closed linear spans. -/
private theorem domain_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) :
    elementaryIntegralDomain ℱ T P = PathLaws.elementaryIntegralDomain ℱ T P := by
  unfold elementaryIntegralDomain PathLaws.elementaryIntegralDomain
  -- Repack all intervals and coefficients without changing the represented function.
  congr 2
  ext f
  constructor
  · rintro ⟨H, h⟩
    exact ⟨pack H, h⟩
  · rintro ⟨H, h⟩
    exact ⟨⟨H.count, H.left, H.right, H.left_le_right, H.coeff, H.measurable_coeff,
      H.memLp_coeff⟩, h⟩

/-- Lemma 3.5. The extension selected by the frozen mild equation agrees with every step sum. -/
private theorem integral_spec {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : PathLaws.IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (H : PredictableElementary ℱ T P)
    (f : PathLaws.elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.1 z = H.process z.1 z.2) :
    (PathLaws.brownianIntegralL2 hB i u f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u :=
  PathLaws.brownianIntegralL2_elementary hB i u (pack H) f hf

/-- Lemma 3.5. Restart the same equation with its Itô operators displayed. -/
theorem ySd_restarted_mild_reading {Ω : Type*} [MeasurableSpace Ω]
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
          γ.1 * ∑ j : Set.Icc mn.1.1 mn.1.2, J j t ω := by
  -- Keep the same Brownian vector and filtration at the restart.
  obtain ⟨h, hmild⟩ := KPZHorizon.ySd_restarted_mild P B hBmeas hB hindep γ mn x T
  refine ⟨⟨h.probability, h.posSemidef, h.zero, h.adapted, h.continuous,
    h.hasLaw_sub, h.indep_past⟩, ?_⟩
  -- Identify the closed domains once, before selecting the integrands.
  unfold IsItoIntegral
  rw [domain_eq]
  exact ⟨PathLaws.brownianIntegralL2 h, integral_spec h, hmild⟩

end

end KPZHorizon.Horizon.Reading.Transfer
