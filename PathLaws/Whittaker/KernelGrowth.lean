module

public import PathLaws.Whittaker.Kernel
public import PathLaws.Whittaker.RowGrowth
public import PathLaws.Whittaker.RankOneKernel

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

noncomputable section

namespace OpenMathHelpers

private lemma fin_snoc_zero (N : ℕ) :
    Fin.snoc (0 : TodaState N) (0 : ℝ) = (0 : TodaState (N + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private lemma rowSpan_nonneg {N : ℕ} (x : TodaState N) : 0 ≤ rowSpan x := by
  classical
  have hlo : Finset.univ.inf' Finset.univ_nonempty x ≤ x 0 := by
    apply Finset.inf'_le
    simp
  have hhi : x 0 ≤ Finset.univ.sup' Finset.univ_nonempty x := by
    apply Finset.le_sup'
    simp
  unfold rowSpan
  linarith

private lemma rowGaps_nonneg (N : ℕ) (x : TodaState (N + 1)) : 0 ≤ rowGaps N x := by
  unfold rowGaps
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private lemma triangular_step (N : ℕ) :
    (N + 2) * (N + 1) / 2 + (N + 1) + 1 =
      (N + 1 + 2) * (N + 1 + 1) / 2 := by
  have hprod :
      (N + 1 + 2) * (N + 1 + 1) =
        (N + 2) * (N + 1) + 2 * (N + 2) := by
    ring
  rw [hprod]
  generalize (N + 2) * (N + 1) = q
  omega

end OpenMathHelpers

/-- Zero-spectrum estimate in the approved correction of Kozlowski 975–983, Astra §2 (K). -/
theorem givental_polynomial_gap_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : TodaState (N + 1),
      (giventalIntegral (N + 1) x 0).re ≤
        C * (1 + rowSpan x)^((N + 2) * (N + 1) / 2) * Real.exp (-rowGaps N x) := by
  induction N with
  | zero =>
      -- Apply the row estimate to the constant rank-one kernel.
      obtain ⟨C, hC, hpoly⟩ := lambda_right_polynomial 0 0
      let A : ℝ := 1
      have hApos : 0 < A := by norm_num [A]
      refine ⟨A * C, mul_pos hApos hC, ?_⟩
      intro x
      have hconst : ∀ z : TodaState 0, giventalIntegral 0 z 0 = 1 := by
        intro z
        rw [givental_rank_one]
        simp
      have hmeas :
          AEStronglyMeasurable (fun z : TodaState 0 => giventalIntegral 0 z 0) volume := by
        have heq : (fun z : TodaState 0 => giventalIntegral 0 z 0) =
            (fun _ => (1 : ℂ)) := by
          funext z
          exact hconst z
        rw [heq]
        exact aestronglyMeasurable_const
      have hae : ∀ᵐ z ∂(volume : Measure (TodaState 0)),
          ‖giventalIntegral 0 z 0‖ ≤ A * (1 + rowSpan z)^0 := by
        filter_upwards with z
        rw [hconst z]
        simp [A]
      have hp := hpoly 0 x (fun z : TodaState 0 => giventalIntegral 0 z 0)
        A hApos.le hmeas hae
      have hrec := (givental_succ_lambda 0 x (0 : TodaState 0) 0).2
      rw [OpenMathHelpers.fin_snoc_zero] at hrec
      rw [hrec]
      calc
        (∫ z, lambdaKernel 0 0 x z * giventalIntegral 0 z 0).re ≤
            ‖∫ z, lambdaKernel 0 0 x z * giventalIntegral 0 z 0‖ :=
          Complex.re_le_norm _
        _ ≤ A * C * (1 + rowSpan x)^(0 + 0 + 1) * Real.exp (-rowGaps 0 x) :=
          hp.2
        _ = A * C * (1 + rowSpan x)^((0 + 2) * (0 + 1) / 2) *
            Real.exp (-rowGaps 0 x) := by
          norm_num
  | succ N ih =>
      -- Apply the row-action estimate to the preceding kernel.
      obtain ⟨C, hC, ih_bound⟩ := ih
      let d := (N + 2) * (N + 1) / 2
      obtain ⟨D, hD, hpoly⟩ := lambda_right_polynomial (N + 1) d
      refine ⟨C * D, mul_pos hC hD, ?_⟩
      intro x
      have hcont : Continuous (fun z : TodaState (N + 1) =>
          giventalIntegral (N + 1) z 0) :=
        (givental_kernel_domain (N + 1)).1.comp
          (continuous_id.prodMk continuous_const)
      have hmeas : AEStronglyMeasurable
          (fun z : TodaState (N + 1) => giventalIntegral (N + 1) z 0) volume :=
        hcont.aestronglyMeasurable
      -- The lower-row decay factor is at most one because its exponent is nonpositive.
      -- Drop this factor to obtain polynomial growth.
      have hae : ∀ᵐ z ∂(volume : Measure (TodaState (N + 1))),
          ‖giventalIntegral (N + 1) z 0‖ ≤ C * (1 + rowSpan z)^d := by
        filter_upwards with z
        have hspan : 0 ≤ 1 + rowSpan z := by
          have := OpenMathHelpers.rowSpan_nonneg z
          linarith
        have hfac : 0 ≤ C * (1 + rowSpan z)^d :=
          mul_nonneg hC.le (pow_nonneg hspan d)
        have hgap : 0 ≤ rowGaps N z :=
          OpenMathHelpers.rowGaps_nonneg N z
        have hexp : Real.exp (-rowGaps N z) ≤ 1 := by
          have ht := Real.exp_le_exp.mpr
            (show -rowGaps N z ≤ 0 by linarith)
          simpa using ht
        calc
          ‖giventalIntegral (N + 1) z 0‖ ≤
              (giventalIntegral (N + 1) z 0).re :=
            (givental_kernel_domain (N + 1)).2 z 0
          _ ≤ C * (1 + rowSpan z)^d * Real.exp (-rowGaps N z) :=
            ih_bound z
          _ ≤ C * (1 + rowSpan z)^d := by
            calc
              C * (1 + rowSpan z)^d * Real.exp (-rowGaps N z) ≤
                  C * (1 + rowSpan z)^d * 1 :=
                mul_le_mul_of_nonneg_left hexp hfac
              _ = C * (1 + rowSpan z)^d := mul_one _
      have hp := hpoly 0 x (fun z : TodaState (N + 1) => giventalIntegral (N + 1) z 0)
        C hC.le hmeas hae
      -- The Givental row recursion transfers the row-action bound to the next kernel.
      have hrec := (givental_succ_lambda (N + 1) x (0 : TodaState (N + 1)) 0).2
      rw [OpenMathHelpers.fin_snoc_zero] at hrec
      rw [hrec]
      calc
        (∫ z, lambdaKernel (N + 1) 0 x z * giventalIntegral (N + 1) z 0).re ≤
            ‖∫ z, lambdaKernel (N + 1) 0 x z * giventalIntegral (N + 1) z 0‖ :=
          Complex.re_le_norm _
        _ ≤ C * D * (1 + rowSpan x)^(d + (N + 1) + 1) *
            Real.exp (-rowGaps (N + 1) x) := hp.2
        _ = C * D * (1 + rowSpan x)^((N + 1 + 2) * (N + 1 + 1) / 2) *
            Real.exp (-rowGaps (N + 1) x) := by
          dsimp only [d]
          rw [OpenMathHelpers.triangular_step N]

end
end PathLaws.Whittaker
