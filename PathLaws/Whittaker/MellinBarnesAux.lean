module

public import PathLaws.Whittaker.BarnesSecond
public import PathLaws.Whittaker.BaxterEigen
public import PathLaws.Whittaker.MbFubini
public import PathLaws.Whittaker.Measure

@[expose] public section

open MeasureTheory Complex
open PathLaws.Polymer.OCY

namespace PathLaws.Whittaker

noncomputable section

-- At one coordinate the plane wave has unit modulus, leaving a separated majorant.
private theorem rank_one_baxter_fubini (x : TodaState 0) (t y α : ℝ)
    (a : TodaState 0) (hα : 0 < α) :
    Integrable (fun p : TodaState 0 × TodaState 0 =>
      baxterKernel 0 y x p.1 *
      cexp (↑(α * (trace p.1 - (0 + 1 : ℝ) * t)) +
        I * ↑(t * (trace a + y - trace p.2))) * gammaProduct α p.2 a *
      giventalIntegral 0 p.1 p.2) (volume.prod (sklyaninMeasure 0)) := by
  let : SigmaFinite (sklyaninMeasure 0) := (sklyanin_measure_properties 0).1
  let P := fun u : TodaState 0 => baxterKernel 0 y x u * cexp (↑(α * trace u))
  let Q := fun b : TodaState 0 => gammaProduct α b a
  -- The weighted Baxter domain (12) at zero spectral parameter gives the spatial bound.
  have hP : Integrable P := by
    simpa [P, givental_rank_one] using (baxter_eigen 0 x 0 y α hα).1
  -- The Gamma strip estimate in the Barnes guard includes the Sklyanin density.
  let A := fun j : Fin 1 => (α : ℂ) - I * a j
  have hA (j : Fin 1) : 0 < (A j).re := by simpa [A, mul_re] using hα
  have hQ : Integrable Q (sklyaninMeasure 0) := by
    simpa [Q, A, gustafsonNumerator, gammaProduct, ofReal_sub, mul_sub, ← add_sub_assoc, sub_add_eq_add_sub] using
      (barnes_second 0 A Fin.elim0 hA (fun j => j.elim0) 0).1
  let R := fun p : TodaState 0 × TodaState 0 =>
    cexp (↑(-α * t) + I * ↑(t * (trace a + y - trace p.2))) *
      giventalIntegral 0 p.1 p.2
  have hR : Continuous R := by
    dsimp [R, trace]
    simp only [givental_rank_one]
    fun_prop
  have hRnorm (p : TodaState 0 × TodaState 0) : ‖R p‖ ≤ Real.exp (-α * t) := by
    simp [R, givental_rank_one, norm_exp, mul_re]
  have h := (hP.mul_prod hQ).bdd_mul hR.aestronglyMeasurable (ae_of_all _ hRnorm)
  refine h.congr (ae_of_all _ fun p => ?_)
  dsimp [P, Q, R]
  simp only [zero_add, one_mul, ofReal_mul, ofReal_sub, ofReal_neg, ofReal_add]
  have hphase : cexp (↑α * (↑(trace p.1) - ↑t) + I * (↑t * (↑(trace a) + ↑y - ↑(trace p.2)))) =
      cexp (-(↑α * ↑t) + I * (↑t * (↑(trace a) + ↑y - ↑(trace p.2)))) *
        cexp ((α : ℂ) * ↑(trace p.1)) := by
    rw [← Complex.exp_add]
    exact congrArg cexp (by ring)
  rw [hphase]
  simp only [neg_mul]
  ring

private theorem trace_snoc {n : ℕ} (a : Fin n → ℝ) (y : ℝ) :
    trace (Fin.snoc a y) = trace a + y := by
  rw [trace, Fin.sum_univ_castSucc]
  simp [trace]

/-- The first exchange in Kozlowski's `Proposition relation de recurrence fcts vp`.
The positive-real-part Gamma factors in `baxter_eigen` cancel, and the spatial
and spectral integrals commute by `mellin_barnes_baxter_fubini` and its scalar case. -/
theorem mellinBarnes_baxter_exchange (N : ℕ) (x : TodaState N) (t y α : ℝ)
    (a : TodaState N) (hα : 0 < α) :
    let F := fun p : TodaState N × TodaState N =>
      baxterKernel N y x p.1 *
      cexp (↑(α * (trace p.1 - (N + 1 : ℝ) * t)) +
        I * ↑(t * (trace a + y - trace p.2))) * gammaProduct α p.2 a *
      giventalIntegral N p.1 p.2
    Integrable F (volume.prod (sklyaninMeasure N)) ∧
    Integrable (mellinBarnesIntegrand N x t (Fin.snoc a y) α) (sklyaninMeasure N) ∧
    (∫ b, mellinBarnesIntegrand N x t (Fin.snoc a y) α b ∂sklyaninMeasure N) =
      ∫ u, ∫ b, F (u, b) ∂sklyaninMeasure N := by
  intro F
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  have hF : Integrable F (volume.prod (sklyaninMeasure N)) := by
    cases N with
    | zero => simpa only [F, Nat.cast_zero] using rank_one_baxter_fubini x t y α a hα
    | succ N =>
      let β := α + α / (2 * (N + 1 : ℝ))
      have hstep : 0 < (N + 1 : ℝ) := by positivity
      have hβ : α < β := lt_add_of_pos_right _ (by positivity)
      have hβ' : β * (N + 1 : ℝ) < α * (N + 2 : ℝ) := by
        have he : β * (N + 1 : ℝ) = α * (N + 1 : ℝ) + α / 2 := by
          dsimp [β]
          field_simp
        linarith only [he, hα]
      have hf := (mellin_barnes_baxter_fubini N x t y α β a hα hβ hβ').1
      simpa only [F, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hf
  -- The Gamma product against the upper row splits off the Baxter eigenvalue.
  let G := fun b : TodaState N => ∏ i, Gamma ((α : ℂ) + I * ↑(b i - y))
  have hG (b : TodaState N) : G b ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Gamma_ne_zero_of_re_pos (by simpa [mul_re] using hα)
  have hsplit (b : TodaState N) :
      gammaProduct α b (Fin.snoc a y) = gammaProduct α b a * G b := by
    unfold gammaProduct G
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  -- Separate the factors independent of the spatial integration variable.
  let C := fun b : TodaState N =>
    cexp (↑(-α * ((N + 1 : ℝ) * t)) + I * ↑(t * (trace a + y - trace b))) *
      gammaProduct α b a
  have hphase (u b : TodaState N) :
      cexp (↑(α * (trace u - (N + 1 : ℝ) * t)) +
        I * ↑(t * (trace a + y - trace b))) =
      cexp (↑(-α * ((N + 1 : ℝ) * t)) + I * ↑(t * (trace a + y - trace b))) *
        cexp (↑(α * trace u)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint (b : TodaState N) :
      mellinBarnesIntegrand N x t (Fin.snoc a y) α b =
        ∫ u, F (u, b) := by
    have hfac (u : TodaState N) :
        F (u, b) = C b * (baxterKernel N y x u *
          (cexp (↑(α * trace u)) * giventalIntegral N u b)) := by
      dsimp [F, C]
      rw [hphase]
      ring
    have heigen : (∫ u, baxterKernel N y x u *
        (cexp (↑(α * trace u)) * giventalIntegral N u b)) =
        G b * (cexp (↑(α * trace x)) * giventalIntegral N x b) :=
      (baxter_eigen N x b y α hα).2
    -- The split Gamma factor is exactly the nonzero eigenvalue.
    have hcancel :
        (∫ u, baxterKernel N y x u *
          (cexp (↑(α * trace u)) * giventalIntegral N u b)) / G b =
          cexp (↑(α * trace x)) * giventalIntegral N x b := by
      rw [heigen, mul_comm (G b), mul_div_cancel_right₀ _ (hG b)]
    simp_rw [hfac, integral_const_mul]
    calc
      _ = C b * ((cexp (↑(α * trace x)) * giventalIntegral N x b) * G b) := by
        rw [mellinBarnesIntegrand, trace_snoc, hsplit, hphase]
        dsimp [C]
        ring
      _ = _ := by rw [← hcancel, div_mul_cancel₀ _ (hG b)]
  exact ⟨hF, hF.integral_prod_right.congr (ae_of_all _ fun b => (hpoint b).symm),
    by simp_rw [hpoint]; exact (integral_integral_swap hF).symm⟩

end

end PathLaws.Whittaker
