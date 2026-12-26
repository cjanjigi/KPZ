module

public import PathLaws.Whittaker.MellinBarnesAux
public import PathLaws.Whittaker.MbDecay

@[expose] public section

open MeasureTheory Complex
open PathLaws.Polymer.OCY

namespace PathLaws.Whittaker

noncomputable section

private theorem trace_init_last {n : ℕ} (u : Fin (n + 1) → ℝ) :
    trace u = trace (Fin.init u) + u (Fin.last n) :=
  Fin.sum_univ_castSucc u

-- Parametrize the two horizontal contours in Astra (B2), including the empty
-- bottom row when the middle row has length one.
private theorem middle_barnes (N : ℕ) (a : TodaState N) (c : Fin N → ℝ)
    (α δ s : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    let f := fun b : TodaState N => cexp (-I * ↑(s * trace b)) *
      gammaProduct α b a * gammaProduct δ c b
    Integrable f (sklyaninMeasure N) ∧
      (∫ b, f b ∂sklyaninMeasure N) =
        cexp ((s : ℂ) * (↑((N + 1 : ℝ) * α) - I * ↑(trace a)) - ↑(Real.exp s)) *
          gammaProduct (α + δ) c a := by
  intro f
  let A := fun j : Fin (N + 1) => (α : ℂ) - I * a j
  let B := fun k : Fin N => (δ : ℂ) + I * c k
  have hA (j : Fin (N + 1)) : 0 < (A j).re := by simpa [A, mul_re] using hα
  have hB (k : Fin N) : 0 < (B k).re := by simpa [B, mul_re] using hδ
  -- Transpose the lower rectangular product to group the Gamma factors by b.
  have hcross (b : TodaState N) :
      gustafsonNumerator A B b = gammaProduct α b a * gammaProduct δ c b := by
    unfold gustafsonNumerator gammaProduct
    rw [Finset.prod_comm (f := fun k j => Gamma ((δ : ℂ) + I * ↑(c k - b j)))]
    rw [Finset.prod_mul_distrib]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro k _
      apply congrArg Gamma
      dsimp [A]
      push_cast
      ring
    · apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro k _
      apply congrArg Gamma
      dsimp [B]
      push_cast
      ring
  have hsum : (∑ j, A j) = ↑((N + 1 : ℝ) * α) - I * ↑(trace a) := by
    simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ofReal_sum, trace,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hprod : (∏ j, ∏ k, Gamma (A j + B k)) = gammaProduct (α + δ) c a := by
    unfold gammaProduct
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro k _
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg Gamma
    dsimp [A, B]
    push_cast
    ring
  simpa only [f, hcross, hsum, hprod, ← mul_assoc] using barnes_second N A B hA hB s

-- Attach the last Givental edge to the truncated Baxter kernel.
private theorem lambda_snoc (N : ℕ) (x u : TodaState N) (t y : ℝ) :
    lambdaKernel N y (Fin.snoc x t) u =
      baxterKernel N y x u *
        cexp (I * ↑(y * t) - ↑(Real.exp (t - u (Fin.last N)))) := by
  have htrace : trace (Fin.snoc x t) = trace x + t := by
    rw [trace_init_last]
    simp
  have henergy :
      (∑ j : Fin (N + 1), Real.exp ((Fin.snoc (α := fun _ => ℝ) x t) j.succ - u j)) =
      (∑ j : Fin N, Real.exp (x j.succ - u j.castSucc)) + Real.exp (t - u (Fin.last N)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  unfold lambdaKernel baxterKernel
  rw [Finset.sum_add_distrib, htrace, henergy, ← Complex.exp_add]
  simp only [Fin.snoc_castSucc]
  apply congrArg cexp
  push_cast
  ring

private theorem rank_one_mb (x a : TodaState 0) (t y α : ℝ) (hα : 0 < α) :
    Integrable (mellinBarnesIntegrand 0 x t (Fin.snoc a y) α) (sklyaninMeasure 0) ∧
    giventalIntegral 1 (Fin.snoc x t) (Fin.snoc a y) =
      ∫ b, mellinBarnesIntegrand 0 x t (Fin.snoc a y) α b ∂sklyaninMeasure 0 := by
  obtain ⟨_, hi, hex⟩ := mellinBarnes_baxter_exchange 0 x t y α a hα
  refine ⟨hi, ?_⟩
  rw [hex,
    (givental_succ_lambda 0 (Fin.snoc x t) a y).2]
  -- Evaluate the spatial slice by (B2) with no lower spectral coordinates.
  apply integral_congr_ae
  filter_upwards with u
  let C := baxterKernel 0 y x u * cexp (↑(α * (trace u - t)) + I * ↑(t * (trace a + y)))
  have hpoint (b : TodaState 0) :
      baxterKernel 0 y x u *
        cexp (↑(α * (trace u - (0 + 1 : ℝ) * t)) + I * ↑(t * (trace a + y - trace b))) *
        gammaProduct α b a * giventalIntegral 0 u b =
      C * (cexp (-I * ↑((t - u 0) * trace b)) * gammaProduct α b a) := by
    rw [givental_rank_one]
    dsimp [C]
    simp only [trace, Fin.sum_univ_one, zero_add, one_mul]
    rw [show cexp (↑(α * (u 0 - t)) + I * ↑(t * (a 0 + y - b 0))) =
      cexp (↑(α * (u 0 - t)) + I * ↑(t * (a 0 + y))) * cexp (-I * ↑(t * b 0)) by
        rw [← Complex.exp_add]
        apply congrArg cexp
        push_cast
        ring]
    have he : cexp (-I * ↑(t * b 0)) * cexp (I * ↑(b 0 * u 0)) =
        cexp (-I * ↑((t - u 0) * b 0)) := by
      rw [← Complex.exp_add]
      apply congrArg cexp
      push_cast
      ring
    linear_combination (norm := ring) baxterKernel 0 y x u *
      cexp (↑(α * (u 0 - t)) + I * ↑(t * (a 0 + y))) * gammaProduct α b a * he
  have hBarnes :
      (∫ b : TodaState 0, cexp (-I * ↑((t - u 0) * trace b)) * gammaProduct α b a
        ∂sklyaninMeasure 0) =
      cexp (↑(t - u 0) * ((α : ℂ) - I * ↑(trace a)) - ↑(Real.exp (t - u 0))) := by
    simpa [gammaProduct] using (middle_barnes 0 a Fin.elim0 α 1 (t - u 0) hα one_pos).2
  simp only [Nat.cast_zero]
  simp_rw [hpoint, integral_const_mul]
  rw [hBarnes, lambda_snoc, givental_rank_one]
  dsimp [C]
  simp only [trace, Fin.sum_univ_one, mul_assoc, ← Complex.exp_add]
  apply congrArg (baxterKernel 0 y x u * ·)
  apply congrArg cexp
  push_cast
  ring

private theorem succ_mb (N : ℕ)
    (hlower : ∀ (x : TodaState N) (t : ℝ) (a : TodaState (N + 1)) (α : ℝ), 0 < α →
      Integrable (mellinBarnesIntegrand N x t a α) (sklyaninMeasure N) ∧
      giventalIntegral (N + 1) (Fin.snoc x t) a =
        ∫ b, mellinBarnesIntegrand N x t a α b ∂sklyaninMeasure N)
    (x a : TodaState (N + 1)) (t y α : ℝ) (hα : 0 < α) :
    Integrable (mellinBarnesIntegrand (N + 1) x t (Fin.snoc a y) α) (sklyaninMeasure (N + 1)) ∧
    giventalIntegral (N + 2) (Fin.snoc x t) (Fin.snoc a y) =
      ∫ b, mellinBarnesIntegrand (N + 1) x t (Fin.snoc a y) α b
        ∂sklyaninMeasure (N + 1) := by
  obtain ⟨_, hi, hex⟩ := mellinBarnes_baxter_exchange (N + 1) x t y α a hα
  refine ⟨hi, ?_⟩
  -- Choose the lower contour strictly inside Astra's interval (13).
  let β := α + α / (2 * (N + 1 : ℝ))
  have hn : 0 < (N + 1 : ℝ) := by positivity
  have hβ : α < β := lt_add_of_pos_right _ (by positivity)
  have hβ' : β * (N + 1 : ℝ) < α * (N + 2 : ℝ) := by
    have he : β * (N + 1 : ℝ) = α * (N + 1 : ℝ) + α / 2 := by
      dsimp [β]
      field_simp
    linarith only [he, hα]
  have hδ : 0 < β - α := sub_pos.mpr hβ
  let μ := sklyaninMeasure (N + 1)
  let ν := sklyaninMeasure N
  let : SigmaFinite μ := (sklyanin_measure_properties (N + 1)).1
  let : SigmaFinite ν := (sklyanin_measure_properties N).1
  let F := fun (u b : TodaState (N + 1)) => baxterKernel (N + 1) y x u *
    cexp (↑(α * (trace u - (N + 2 : ℝ) * t)) +
      I * ↑(t * (trace a + y - trace b))) * gammaProduct α b a
  let H := fun (u b : TodaState (N + 1)) (c : TodaState N) =>
    F u b * mellinBarnesIntegrand N (Fin.init u) (u (Fin.last (N + 1))) b (β - α) c
  -- Expand the middle kernel at relative shift β − α and apply absolute Fubini.
  have hH : Integrable (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
      H p.1.1 p.1.2 p.2) ((volume.prod μ).prod ν) :=
    (mellin_barnes_baxter_fubini N x t y α β a hα hβ hβ').2
  have hH' : Integrable (fun p : TodaState (N + 1) × (TodaState (N + 1) × TodaState N) =>
      H p.1 p.2.1 p.2.2) (volume.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc volume μ ν).symm MeasurableEquiv.prodAssoc
      |>.integrable_comp_of_integrable hH
  have hrow (u b : TodaState (N + 1)) :
      giventalIntegral (N + 1) u b =
        ∫ c, mellinBarnesIntegrand N (Fin.init u) (u (Fin.last (N + 1))) b (β - α) c ∂ν := by
    simpa only [Fin.snoc_init_self] using
      (hlower (Fin.init u) (u (Fin.last (N + 1))) b (β - α) hδ).2
  have hfirst :
      (∫ b, mellinBarnesIntegrand (N + 1) x t (Fin.snoc a y) α b ∂μ) =
        ∫ u, ∫ b, F u b * giventalIntegral (N + 1) u b ∂μ := by
    simpa only [F, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hex
  -- Isolate the middle integral and evaluate it at the positive Barnes parameters.
  have heval (u : TodaState (N + 1)) (c : TodaState N) :
      (∫ b, H u b c ∂μ) = lambdaKernel (N + 1) y (Fin.snoc x t) u *
        mellinBarnesIntegrand N (Fin.init u) (u (Fin.last (N + 1))) a β c := by
    let v := u (Fin.last (N + 1))
    let C := baxterKernel (N + 1) y x u * giventalIntegral N (Fin.init u) c *
      cexp (↑(α * (trace u - (N + 2 : ℝ) * t) +
        (β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * v)) +
        I * ↑(t * (trace a + y) - v * trace c))
    have hphase (b : TodaState (N + 1)) :
        H u b c = C * (cexp (-I * ↑((t - v) * trace b)) *
          gammaProduct α b a * gammaProduct (β - α) c b) := by
      dsimp only [H, F, C, mellinBarnesIntegrand]
      have he :
          cexp (↑(α * (trace u - (N + 2 : ℝ) * t)) + I * ↑(t * (trace a + y - trace b))) *
          cexp (↑((β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * v)) +
            I * ↑(v * (trace b - trace c))) =
          cexp (↑(α * (trace u - (N + 2 : ℝ) * t) +
            (β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * v)) +
            I * ↑(t * (trace a + y) - v * trace c)) *
          cexp (-I * ↑((t - v) * trace b)) := by
        simp only [← Complex.exp_add]
        apply congrArg cexp
        push_cast
        ring
      linear_combination (norm := ring) baxterKernel (N + 1) y x u *
        giventalIntegral N (Fin.init u) c * gammaProduct α b a * gammaProduct (β - α) c b * he
    simp_rw [hphase, integral_const_mul]
    rw [(middle_barnes (N + 1) a c α (β - α) (t - v) hα hδ).2,
      show α + (β - α) = β by ring, Nat.cast_succ, add_assoc, one_add_one_eq_two,
      lambda_snoc]
    dsimp only [C, mellinBarnesIntegrand]
    have hv : trace u = trace (Fin.init u) + v := trace_init_last u
    have he :
        cexp (↑(α * (trace u - (N + 2 : ℝ) * t) +
          (β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * v)) +
          I * ↑(t * (trace a + y) - v * trace c)) *
        cexp (↑(t - v) * (↑((N + 2 : ℝ) * α) - I * ↑(trace a)) - ↑(Real.exp (t - v))) =
        cexp (I * ↑(y * t) - ↑(Real.exp (t - v))) *
        cexp (↑(β * (trace (Fin.init u) - (N + 1 : ℝ) * v)) +
          I * ↑(v * (trace a - trace c))) := by
      simp only [← Complex.exp_add]
      apply congrArg cexp
      rw [hv]
      push_cast
      ring
    linear_combination (norm := ring) baxterKernel (N + 1) y x u *
      giventalIntegral N (Fin.init u) c * gammaProduct β c a * he
  symm
  calc
    _ = ∫ u, ∫ b, F u b * giventalIntegral (N + 1) u b ∂μ := hfirst
    _ = ∫ u, ∫ b, ∫ c, H u b c ∂ν ∂μ := by
      simp_rw [H, integral_const_mul, ← hrow]
    _ = ∫ u, ∫ c, ∫ b, H u b c ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hH'.prod_right_ae] with u hu
      exact integral_integral_swap hu
    _ = ∫ u, lambdaKernel (N + 1) y (Fin.snoc x t) u * giventalIntegral (N + 1) u a := by
      apply integral_congr_ae
      filter_upwards with u
      simp_rw [heval, integral_const_mul]
      rw [← (hlower (Fin.init u) (u (Fin.last (N + 1))) a β (hα.trans hβ)).2,
        Fin.snoc_init_self]
    _ = _ := (givental_succ_lambda (N + 1) (Fin.snoc x t) a y).2.symm

-- Prove local decay together with the recurrence. The decay step provides the
-- absolute guard for every height, and its bound transfers to the identified kernel.
private theorem mb_induction (N : ℕ) :
    (∀ K : Set (TodaState N), IsCompact K →
      ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ a : TodaState N,
        ‖giventalIntegral N x a‖ ≤ C * (1 + ‖a‖)^M *
          Real.exp (-Real.pi * spectralDistance a / 2)) ∧
    (∀ (x : TodaState N) (t : ℝ) (a : TodaState (N + 1)) (α : ℝ), 0 < α →
      Integrable (mellinBarnesIntegrand N x t a α) (sklyaninMeasure N) ∧
      giventalIntegral (N + 1) (Fin.snoc x t) a =
        ∫ b, mellinBarnesIntegrand N x t a α b ∂sklyaninMeasure N) := by
  have hbase : ∀ K : Set (TodaState 0), IsCompact K →
      ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ a : TodaState 0,
        ‖giventalIntegral 0 x a‖ ≤ C * (1 + ‖a‖)^M *
          Real.exp (-Real.pi * spectralDistance a / 2) := by
    intro K _
    refine ⟨1, 0, one_pos, fun x _ a => ?_⟩
    rw [givental_rank_one]
    simp [spectralDistance, Finset.sum_filter, norm_exp, mul_re]
  induction N with
  | zero =>
    refine ⟨hbase, fun x t a α hα => ⟨(mellin_barnes_decay_step 0 α hα hbase).1 x t a, ?_⟩⟩
    simpa only [Fin.snoc_init_self] using
      (rank_one_mb x (Fin.init a) t (a (Fin.last 1)) α hα).2
  | succ N ih =>
    have hdec : ∀ K : Set (TodaState (N + 1)), IsCompact K →
        ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ a : TodaState (N + 1),
          ‖giventalIntegral (N + 1) x a‖ ≤ C * (1 + ‖a‖)^M *
            Real.exp (-Real.pi * spectralDistance a / 2) := by
      intro K hK
      obtain ⟨C, M, hC, hbound⟩ := (mellin_barnes_decay_step N 1 one_pos ih.1).2 K hK
      refine ⟨C, M, hC, fun x hx a => ?_⟩
      rw [← Fin.snoc_init_self x, (ih.2 (Fin.init x) (x (Fin.last (N + 1))) a 1 one_pos).2]
      exact hbound x hx a
    refine ⟨hdec, fun x t a α hα => ⟨(mellin_barnes_decay_step (N + 1) α hα hdec).1 x t a, ?_⟩⟩
    simpa only [Fin.snoc_init_self] using
      (succ_mb N ih.2 x (Fin.init a) t (a (Fin.last (N + 2))) α hα).2

/-- The guarded Givental recurrence in Kozlowski's `definition fct Whittaker par Mellin-Barnes`,
identified by the repaired Baxter argument in Astra §6. -/
theorem giventalIntegral_succ_mellinBarnes (N : ℕ)
    (x : TodaState N) (t : ℝ) (a : TodaState (N + 1)) (α : ℝ) (hα : 0 < α) :
    Integrable (mellinBarnesIntegrand N x t a α) (sklyaninMeasure N) ∧
      giventalIntegral (N + 1) (Fin.snoc x t) a =
        ∫ b, mellinBarnesIntegrand N x t a α b ∂sklyaninMeasure N :=
  (mb_induction N).2 x t a α hα

/-- Local spectral decay (11) obtained in the same rank induction as the kernel identification. -/
theorem givental_spectral_decay (N : ℕ) (K : Set (TodaState N)) (hK : IsCompact K) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ x ∈ K, ∀ a : TodaState N,
      ‖giventalIntegral N x a‖ ≤ C * (1 + ‖a‖)^M *
        Real.exp (-Real.pi * spectralDistance a / 2) :=
  (mb_induction N).1 K hK

end

end PathLaws.Whittaker
