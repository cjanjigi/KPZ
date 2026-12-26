module

public import PathLaws.Whittaker.MbFubiniAux
public import PathLaws.Whittaker.SpectralDistance

@[expose] public section

open MeasureTheory Filter Complex
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped ENNReal

namespace PathLaws.Whittaker
noncomputable section
open MbFubiniAux

private abbrev mass {n : ℕ} (w : Fin n → ℝ) := ∑ i, |w i|
private abbrev cross {n m : ℕ} (w : Fin n → ℝ) (z : Fin m → ℝ) := ∑ i, ∑ j, |w i - z j|

private lemma mass_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ mass w := by
  unfold mass
  positivity

-- With a zero lower row, the cut defect bounds the upper pair sum by the cross sum.
private lemma distance_bound {N : ℕ} (w : TodaState N) :
    spectralDistance w ≤ N * mass w := by
  cases N with
  | zero =>
    simp [spectralDistance, Finset.sum_filter, Fin.sum_univ_one]
  | succ N =>
    have h := (spectral_distance_cut N (fun _ => 0) w).1
    have hz : spectralDistance (fun _ : Fin (N + 1) => (0 : ℝ)) = 0 := by
      simp [spectralDistance]
    have hc : (∑ _i : Fin (N + 1), ∑ j, |0 - w j|) = (N + 1 : ℝ) * mass w := by
      simp [mass, nsmul_eq_mul]
    change 0 ≤ (∑ _i : Fin (N + 1), ∑ j, |0 - w j|) -
      spectralDistance (fun _ : Fin (N + 1) => (0 : ℝ)) - spectralDistance w at h
    rw [hc, hz, sub_zero] at h
    simpa only [Nat.cast_succ] using (sub_nonneg.mp h)

private lemma cross_bound {n m : ℕ} (w : Fin n → ℝ) (z : Fin m → ℝ) :
    (m : ℝ) * mass w - n * mass z ≤ cross w z := by
  have h (i : Fin n) (j : Fin m) : |w i| - |z j| ≤ |w i - z j| :=
    (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simpa only [mass, cross, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using H

-- Use a small part of the defect to control the entire bottom spectral row.
private lemma defect_bound {N : ℕ} (b : TodaState (N + 1)) (c : TodaState N) :
    2 * mass c - 2 * (N + 1 : ℝ) * mass b ≤
      cross c b - spectralDistance c - spectralDistance b := by
  have h := cross_bound c b
  have hb := distance_bound b
  push_cast at h hb
  linarith only [h, hb, distance_bound c]

-- Choose the loss in all strip estimates together, before either integration.
private lemma rates (N : ℕ) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ < Real.pi / 2 ∧ θ = Real.pi / 2 - δ ∧
      (∀ (a b : TodaState (N + 1)),
        (Real.pi + δ) * spectralDistance b - θ * cross b a - θ * spectralDistance b ≤
          θ * (N + 2 : ℝ) * mass a - δ * mass b) ∧
      ∀ (a b : TodaState (N + 1)) (c : TodaState N),
        (Real.pi + δ) * spectralDistance b - θ * cross b a +
          (Real.pi + δ) * spectralDistance c - θ * cross c b - θ * spectralDistance c ≤
          θ * (N + 2 : ℝ) * mass a - δ * mass b - δ * mass c := by
  let k := 3 * (N + 1 : ℝ) + 1
  let m := 2 * (N + 1 : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have hm : 0 < m := by unfold m; positivity
  let δ := (Real.pi / 2) / (m * k + 1)
  let θ := Real.pi / 2 - δ
  have hd : 0 < δ := by unfold δ; positivity
  let r := k * δ
  have hr : 0 < r := by unfold r; positivity
  have he : θ = m * r := by
    have H : δ * (m * k + 1) = Real.pi / 2 := div_mul_cancel₀ _ (by positivity)
    unfold θ r
    linarith only [H]
  have hθ : 0 < θ := he.symm ▸ mul_pos hm hr
  have ht : θ < Real.pi / 2 := sub_lt_self _ hd
  have hπ : Real.pi = 2 * θ + 2 * δ := by unfold θ; ring
  have hrθ : r ≤ θ := by rw [he]; exact le_mul_of_one_le_left hr.le (by unfold m; simp; positivity)
  -- Leave enough decay in b to absorb the cost of bounding the bottom row.
  have htop (a b : TodaState (N + 1)) :
      (Real.pi + δ) * spectralDistance b - θ * cross b a - θ * spectralDistance b ≤
        θ * (N + 2 : ℝ) * mass a - δ * mass b - 2 * (N + 1 : ℝ) * r * mass b := by
    have h₁ := cross_bound b a
    have h₂ := distance_bound b
    push_cast at h₁ h₂
    rw [hπ]
    have h₃ : θ = 2 * (N + 1 : ℝ) * r + (3 * (N + 1 : ℝ) + 1) * δ := by rw [he]; unfold m r k; ring
    linarith only [mul_le_mul_of_nonneg_left h₁ hθ.le,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ θ + 3 * δ by positivity),
      congrArg (fun u => u * mass b) h₃]
  refine ⟨δ, θ, hd, hθ, ht, rfl, ?_, ?_⟩
  · intro a b
    exact (htop a b).trans (sub_le_self _ (mul_nonneg (by positivity) (mass_nonneg b)))
  intro a b c
  -- Astra (5) controls the remaining defect after reserving r times the defect.
  have hq : 0 ≤ cross c b - spectralDistance c - spectralDistance b :=
    (spectral_distance_cut N c b).1
  have hc : 3 * δ * spectralDistance c + δ * mass c ≤ 2 * r * mass c := by
    unfold r k
    linarith only [mul_le_mul_of_nonneg_left (distance_bound c) hd.le,
      mul_nonneg hd.le (mass_nonneg c),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (mul_nonneg hd.le (mass_nonneg c))]
  have h := htop a b
  rw [hπ] at h ⊢
  linarith only [h, hc, mul_le_mul_of_nonneg_left (defect_bound b c) hr.le,
    mul_le_mul_of_nonneg_right hrθ hq]

-- Absorb the polynomial from Astra (8) into the chosen small loss.
private lemma gamma_bound (n m : ℕ) {α δ θ : ℝ} (hα : 0 < α) (hd : 0 < δ)
    (ht : θ = Real.pi / 2 - δ) :
    ∃ C : ℝ, ∀ (w : Fin n → ℝ) (z : Fin m → ℝ),
      ‖gammaProduct α w z‖ ≤ Real.exp (C - θ * cross w z) := by
  obtain ⟨A, M, hA, h⟩ := gamma_strip α α hα 0
  let K := A * ((M.factorial : ℝ) / δ^M * Real.exp δ)
  have hK : 0 < K := by unfold K; positivity
  have hp (t : ℝ) : (1 + |t|)^M ≤ ((M.factorial : ℝ) / δ^M * Real.exp δ) *
      Real.exp (δ * |t|) := by
    have H := Real.pow_div_factorial_le_exp (x := δ * (1 + |t|)) (by positivity) M
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at H
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((1 + |t|)^M)]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H
  have hg (t : ℝ) : ‖Gamma ((α : ℂ) + I * ↑t)‖ ≤ Real.exp (Real.log K - θ * |t|) := by
    have H := h ((α : ℂ) + I * ↑t) (by simp) (by simp)
    simp only [iteratedDeriv_zero, add_im, ofReal_im, I_mul_im, ofReal_re, zero_add] at H
    refine H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hp t) hA.le) (Real.exp_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, mul_assoc, ← Real.exp_add, sub_eq_add_neg, Real.exp_add (Real.log K),
      Real.exp_log hK, ht]
    congr 2
    ring
  refine ⟨n * (m * Real.log K), fun w z => ?_⟩
  simp only [gammaProduct, norm_prod]
  calc
    _ ≤ ∏ i, ∏ j, Real.exp (Real.log K - θ * |w i - z j|) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hg _
    _ = _ := by simp only [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, cross]

private def weight (N : ℕ) (w : TodaState N) : ℝ :=
  (ENNReal.ofReal (sklyaninDensity N w).re).toReal

private lemma weight_bound (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, ∀ w : TodaState N, weight N w ≤ Real.exp (B + (Real.pi + δ) * spectralDistance w) := by
  obtain ⟨C, hC, hpair⟩ := GustafsonShiftAux.pair_bounds hd
  let Z := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  have hZ : 0 < Z := by unfold Z; positivity
  let L := ∑ i : Fin (N + 1), ∑ _j ∈ Finset.univ.filter (i < ·), Real.log C
  refine ⟨L - Real.log Z, fun w => ?_⟩
  -- As in GustafsonPeriodicAux, evaluate the pair factor on the imaginary axis.
  have hp (i j : Fin (N + 1)) :
      ‖(w j - w i) * Real.sinh (Real.pi * (w j - w i)) / Real.pi‖ ≤
        Real.exp (Real.log C + (Real.pi + δ) * |w i - w j|) := by
    let t := w j - w i
    have he : GustafsonShiftAux.pairFactor ((t : ℂ) * I) =
        ((t * Real.sinh (Real.pi * t) / Real.pi : ℝ) : ℂ) := by
      unfold GustafsonShiftAux.pairFactor GustafsonShiftAux.sineFactor
      push_cast
      rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      calc
        _ = -((t : ℂ) * (Real.sinh (Real.pi * t) : ℂ)) * (I * I) / (Real.pi : ℂ) := by ring
        _ = _ := by rw [I_mul_I]; ring
    rw [← norm_real, ← he, Real.exp_add, Real.exp_log hC, abs_sub_comm]
    simpa [t, mul_im] using (hpair ((t : ℂ) * I) (by simp [mul_re])).1
  have hρ : ‖rho w‖ ≤ Real.exp (L + (Real.pi + δ) * spectralDistance w) := by
    simp only [rho, norm_prod]
    calc
      _ ≤ ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
          Real.exp (Real.log C + (Real.pi + δ) * |w i - w j|) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hp i j
      _ = _ := by simp only [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          spectralDistance, L]
  simp only [weight, sklyanin_density_pair, ofReal_re, ENNReal.toReal_ofReal']
  refine max_le ?_ (Real.exp_nonneg _)
  rw [sub_add_eq_add_sub, Real.exp_sub, Real.exp_log hZ]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hρ) hZ.le

private lemma density_meas (N : ℕ) :
    Measurable (fun b : TodaState N => ENNReal.ofReal (sklyaninDensity N b).re) := by
  simp only [sklyanin_density_pair, ofReal_re, rho]
  fun_prop

private lemma gamma_cont {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {X : Type} [TopologicalSpace X] {f : X → Fin n → ℝ} {g : X → Fin m → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => gammaProduct α (f x) (g x)) := by
  unfold gammaProduct
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  rw [continuous_iff_continuousAt]
  intro p
  have hz : Continuous (fun q : X => (α : ℂ) + I * ↑(f q i - g q j)) := by fun_prop
  refine (continuousAt_Gamma _ (fun k hk => ?_)).comp hz.continuousAt
  have h := congrArg Complex.re hk
  simp only [add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero, neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) k]

-- Pull each Sklyanin density into the norm majorant before integrating on product volume.
private lemma first_transfer (N : ℕ) (F : TodaState N × TodaState N → ℂ) (hF : Continuous F)
    (r δ A : ℝ) (hr : 0 < r) (hd : 0 < δ)
    (h : ∀ u b, weight N b * ‖F (u, b)‖ ≤ Real.exp (A - r * mass u - δ * mass b)) :
    Integrable F ((volume : Measure (TodaState N)).prod (sklyaninMeasure N)) := by
  have hm : Measurable (fun p : TodaState N × TodaState N => ENNReal.ofReal (sklyaninDensity N p.2).re) :=
    (density_meas N).comp measurable_snd
  rw [sklyaninMeasure, prod_withDensity_right (density_meas N),
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hu := GustafsonShiftAux.integrable_exp_sum (n := N + 1) (Real.exp A) hr
  have hb := GustafsonShiftAux.integrable_exp_sum (n := N + 1) 1 hd
  refine (hu.mul_prod hb).mono' (hm.ennreal_toReal
    |>.aestronglyMeasurable.smul hF.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  apply (h p.1 p.2).trans_eq
  simp only [mass, one_mul, ← Real.exp_add]
  congr 1
  ring

-- Remove the bottom density first, then the middle density. The resulting three
-- volume factors each carry an integrable product of scalar exponentials.
private lemma second_transfer (N : ℕ)
    (F : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N → ℂ) (hF : Continuous F)
    (r δ A : ℝ) (hr : 0 < r) (hd : 0 < δ)
    (h : ∀ u b c, weight (N + 1) b * (weight N c * ‖F ((u, b), c)‖) ≤
      Real.exp (A - r * mass u - δ * mass b - δ * mass c)) :
    Integrable F (((volume : Measure (TodaState (N + 1))).prod
      (sklyaninMeasure (N + 1))).prod (sklyaninMeasure N)) := by
  have hm : Measurable (fun p : TodaState (N + 1) × TodaState (N + 1) =>
      ENNReal.ofReal (sklyaninDensity (N + 1) p.2).re) := (density_meas (N + 1)).comp measurable_snd
  have hml : Measurable (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
      ENNReal.ofReal (sklyaninDensity (N + 1) p.1.2).re) := hm.comp measurable_fst
  have hmr : Measurable (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
      ENNReal.ofReal (sklyaninDensity N p.2).re) := (density_meas N).comp measurable_snd
  rw [sklyaninMeasure, sklyaninMeasure, prod_withDensity_right (density_meas (N + 1)),
    prod_withDensity_right (density_meas N),
    integrable_withDensity_iff_integrable_smul' hmr
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), prod_withDensity_left hm,
    integrable_withDensity_iff_integrable_smul' hml
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hu := GustafsonShiftAux.integrable_exp_sum (n := N + 2) (Real.exp A) hr
  have hb := GustafsonShiftAux.integrable_exp_sum (n := N + 2) 1 hd
  have hc := GustafsonShiftAux.integrable_exp_sum (n := N + 1) 1 hd
  refine ((hu.mul_prod hb).mul_prod hc).mono'
    (hml.ennreal_toReal.aestronglyMeasurable.smul
      (hmr.ennreal_toReal.aestronglyMeasurable.smul
        hF.aestronglyMeasurable)) (ae_of_all _ fun p => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  apply (h p.1.1 p.1.2 p.2).trans_eq
  simp only [mass, one_mul, ← Real.exp_add]
  congr 1
  ring

private lemma phase_norm (u v : ℝ) :
    ‖cexp (↑u + I * ↑v)‖ = Real.exp u := by simp [norm_exp]

private lemma first_exchange (N : ℕ) (x : TodaState (N + 1)) (t y α : ℝ)
    (a : TodaState (N + 1)) (hα : 0 < α) :
    Integrable (fun p : TodaState (N + 1) × TodaState (N + 1) =>
      baxterKernel (N + 1) y x p.1 * cexp (↑(α * (trace p.1 - (N + 2 : ℝ) * t)) +
        I * ↑(t * (trace a + y - trace p.2))) * gammaProduct α p.2 a *
      giventalIntegral (N + 1) p.1 p.2)
      ((volume : Measure (TodaState (N + 1))).prod (sklyaninMeasure (N + 1))) := by
  obtain ⟨δ, θ, hd, hθ, ht, he, hs, _⟩ := rates N
  obtain ⟨r, hr, C, hx⟩ := baxter_spatial_bound N x t y α α hα (by linarith)
  obtain ⟨L, hL⟩ := givental_mixed_bound (N + 1) hθ ht hr
  obtain ⟨G, hG⟩ := gamma_bound (N + 2) (N + 2) hα hd he
  obtain ⟨D, hD⟩ := weight_bound (N + 1) hd
  -- The first contour has the same tilt in all spatial coordinates.
  refine first_transfer (N + 1) _ ?_ r δ (C + D + G + L + θ * (N + 2 : ℝ) * mass a) hr hd ?_
  · apply Continuous.mul _ (givental_kernel_domain (N + 1)).1
    apply Continuous.mul
    · unfold baxterKernel trace
      fun_prop
    · exact gamma_cont hα continuous_snd continuous_const
  intro u b
  have hu := hx u
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at hu
  -- The time phase has unit modulus and contributes no spectral growth.
  let P := ‖baxterKernel (N + 1) y x u‖ * Real.exp (α * (trace u - (N + 2 : ℝ) * t))
  have hp : 0 ≤ P := by unfold P; positivity
  dsimp only
  simp only [norm_mul, phase_norm]
  calc
    _ ≤ Real.exp (D + (Real.pi + δ) * spectralDistance b) *
        (P * Real.exp (G - θ * cross b a) *
          Real.exp (L + r * mass u - θ * spectralDistance b)) := by
      exact mul_le_mul (hD b) (mul_le_mul (mul_le_mul_of_nonneg_left (hG b a) hp)
        (hL u b) (norm_nonneg _) (mul_nonneg hp (Real.exp_nonneg _))) (by positivity)
          (Real.exp_nonneg _)
    _ = (P * Real.exp (r * mass u)) * Real.exp (D + G + L+
        ((Real.pi + δ) * spectralDistance b - θ * cross b a - θ * spectralDistance b)) := by
      simp only [Real.exp_add, Real.exp_sub]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      have hs' := hs a b
      unfold mass at *
      linarith only [hs']

private lemma init_mass {N : ℕ} (u : TodaState (N + 1)) : mass (Fin.init u) ≤ mass u := by
  unfold mass
  rw [Fin.sum_univ_castSucc (fun i => |u i|)]
  exact le_add_of_nonneg_right (abs_nonneg _)

private lemma mb_cont (N : ℕ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
      mellinBarnesIntegrand N (Fin.init p.1.1) (p.1.1 (Fin.last (N + 1))) p.1.2 d p.2) := by
  have hi : Continuous (Fin.init : TodaState (N + 1) → TodaState N) :=
    continuous_pi fun i => continuous_apply i.castSucc
  unfold mellinBarnesIntegrand
  apply Continuous.mul
  · apply Continuous.mul
    · unfold trace
      fun_prop
    · have h := (givental_kernel_domain N).1.comp
        (show Continuous (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
          (Fin.init p.1.1, p.2)) by fun_prop)
      exact h
  · exact gamma_cont hd continuous_snd (continuous_snd.comp continuous_fst)

/-- Absolute integrability for the two exchanges leading to Kozlowski's
`ecriture formule intermerdiare pour preuve GG 2 MB`, with the omitted majorant
supplied by the direct Givental mixed bound. The lower contour has height β and
 relative shift β − α as in Astra (13). -/
theorem mellin_barnes_baxter_fubini (N : ℕ) (x : TodaState (N + 1)) (t y α β : ℝ)
    (a : TodaState (N + 1)) (hα : 0 < α) (hβ : α < β)
    (hβ' : β * (N + 1 : ℝ) < α * (N + 2 : ℝ)) :
    let μ := (volume : Measure (TodaState (N + 1))).prod (sklyaninMeasure (N + 1))
    let f := fun p : TodaState (N + 1) × TodaState (N + 1) =>
      baxterKernel (N + 1) y x p.1 *
      Complex.exp (↑(α * (trace p.1 - (N + 2 : ℝ) * t)) +
        Complex.I * ↑(t * (trace a + y - trace p.2))) * gammaProduct α p.2 a
    Integrable (fun p => f p * giventalIntegral (N + 1) p.1 p.2) μ ∧
    Integrable (fun p : (TodaState (N + 1) × TodaState (N + 1)) × TodaState N =>
      f p.1 * mellinBarnesIntegrand N (Fin.init p.1.1) (p.1.1 (Fin.last (N + 1)))
        p.1.2 (β - α) p.2) (μ.prod (sklyaninMeasure N)) := by
  intro μ f
  refine ⟨first_exchange N x t y α a hα, ?_⟩
  -- The lower contour has height β, with relative shift β − α.
  obtain ⟨δ, θ, hd, hθ, ht, he, _, hs⟩ := rates N
  obtain ⟨r, hr, C, hx⟩ := baxter_spatial_bound N x t y α β (hα.trans hβ) hβ'
  obtain ⟨L, hL⟩ := givental_mixed_bound N hθ ht hr
  obtain ⟨G, hG⟩ := gamma_bound (N + 2) (N + 2) hα hd he
  obtain ⟨H, hH⟩ := gamma_bound (N + 1) (N + 2) (sub_pos.mpr hβ) hd he
  obtain ⟨D, hD⟩ := weight_bound (N + 1) hd
  obtain ⟨E, hE⟩ := weight_bound N hd
  refine second_transfer N _ ?_ r δ (C + D + E + G + H + L + θ * (N + 2 : ℝ) * mass a) hr hd ?_
  · have hf : Continuous f := by
      unfold f
      apply Continuous.mul
      · unfold baxterKernel trace
        fun_prop
      · exact gamma_cont hα continuous_snd continuous_const
    exact (hf.comp continuous_fst).mul (mb_cont N (sub_pos.mpr hβ))
  intro u b c
  let P := ‖baxterKernel (N + 1) y x u‖ * Real.exp (α * (trace u - (N + 2 : ℝ) * t))
  let Q := Real.exp ((β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * u (Fin.last (N + 1))))
  have hl : ‖giventalIntegral N (Fin.init u) c‖ ≤
      Real.exp (L + r * mass u - θ * spectralDistance c) := by
    apply (hL (Fin.init u) c).trans
    have h := init_mass u
    unfold mass at h ⊢
    gcongr
  -- Separate the spatial and spectral factors after including both densities.
  dsimp only [f, mellinBarnesIntegrand]
  simp only [norm_mul, phase_norm]
  calc
    _ ≤ Real.exp (D + (Real.pi + δ) * spectralDistance b) *
        (Real.exp (E + (Real.pi + δ) * spectralDistance c) *
        (P * Real.exp (G - θ * cross b a) *
          (Q * Real.exp (L + r * mass u - θ * spectralDistance c) *
            Real.exp (H - θ * cross c b)))) := by
      have hb := hD b
      have hc := hE c
      have hw : 0 ≤ weight N c := ENNReal.toReal_nonneg
      have hba := hG b a
      have hcb := hH c b
      dsimp [P, Q]
      gcongr
    _ = (P * Q * Real.exp (r * mass u)) * Real.exp (D + E + G + H + L+
        ((Real.pi + δ) * spectralDistance b - θ * cross b a +
          (Real.pi + δ) * spectralDistance c - θ * cross c b - θ * spectralDistance c)) := by
      simp only [Real.exp_add, Real.exp_sub]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (hx u) (Real.exp_nonneg _)).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := hs a b c
      unfold mass at h ⊢
      linarith only [h]

end
end PathLaws.Whittaker
