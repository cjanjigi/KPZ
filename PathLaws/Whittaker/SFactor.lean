module

public import PathLaws.Whittaker.MellinBarnes
public import PathLaws.Whittaker.SMixedAux
public import PathLaws.Analysis.ExpIntegrability

@[expose] public section

open MeasureTheory Complex
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped ENNReal

namespace PathLaws.Whittaker

noncomputable section

private abbrev density (N : ℕ) (w : TodaState N) : ℝ :=
  (sklyaninDensity N w).re

private abbrev mass {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i, |w i|

private abbrev crossDistance {n m : ℕ} (w : Fin n → ℝ) (a : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, |w i - a j|

private lemma density_pair (N : ℕ) (w : TodaState N) :
    density N w = rho w / ((N + 1).factorial * (2 * Real.pi)^(N + 1)) := by
  change (sklyaninDensity N w).re = _
  rw [sklyanin_density_pair, ofReal_re]

private lemma density_nonneg (N : ℕ) (w : TodaState N) : 0 ≤ density N w := by
  rw [density_pair]
  exact div_nonneg (rho_nonneg_slice w) (by positivity)

private lemma continuous_density (N : ℕ) : Continuous (density N) := by
  rw [show density N = _ from funext (density_pair N)]
  unfold rho
  fun_prop

-- The paired reflection formula gives one polynomial and one exponential per gap.
private lemma density_bound (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ m : ℕ, ∀ w : TodaState N,
      density N w ≤ C * (1 + ‖w‖)^m * Real.exp (Real.pi * spectralDistance w) := by
  let s (i : Fin (N + 1)) := Finset.univ.filter (i < ·)
  let m := ∑ i, (s i).card
  let Z : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨(2 / Real.pi)^m / Z, by positivity, m, fun w => ?_⟩
  have hfactor (i j : Fin (N + 1)) :
      GustafsonAux.gap (w j - w i) ≤
        (2 / Real.pi * (1 + ‖w‖)) * Real.exp (Real.pi * |w i - w j|) := by
    let u := w j - w i
    have hu : |u| ≤ 2 * (1 + ‖w‖) := by
      have h := (abs_sub (w j) (w i)).trans
        (add_le_add (norm_le_pi_norm w j) (norm_le_pi_norm w i))
      dsimp [u]
      linarith only [h]
    have hs : |Real.sinh (Real.pi * u)| ≤ Real.exp (Real.pi * |u|) := by
      let v := Real.pi * u
      have hp := Real.exp_le_exp.mpr (le_abs_self v)
      have hn := Real.exp_le_exp.mpr (neg_le_abs v)
      have ht := abs_sub (Real.exp v) (Real.exp (-v))
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at ht
      change |Real.sinh v| ≤ _
      rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hv : |v| = Real.pi * |u| := by dsimp [v]; rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [← hv]
      linarith only [hp, hn, ht]
    rw [abs_sub_comm (w i) (w j)]
    change u * Real.sinh (Real.pi * u) / Real.pi ≤ _
    calc
      _ ≤ (|u| * |Real.sinh (Real.pi * u)|) / Real.pi := by
        rw [← abs_mul]
        exact div_le_div_of_nonneg_right (le_abs_self _) Real.pi_pos.le
      _ ≤ _ := by
        have hb := div_le_div_of_nonneg_right
          (mul_le_mul hu hs (abs_nonneg _) (by positivity)) Real.pi_pos.le
        convert hb using 1
        ring
  have hprod : rho w ≤
      ∏ i, ∏ j ∈ s i, (2 / Real.pi * (1 + ‖w‖)) * Real.exp (Real.pi * |w i - w j|) := by
    unfold rho
    apply Finset.prod_le_prod₀
    · exact fun i _ => Finset.prod_nonneg fun j _ => GustafsonAux.gap_nonneg (w j - w i)
    · exact fun i _ => Finset.prod_le_prod₀
        (fun j _ => GustafsonAux.gap_nonneg (w j - w i)) (fun j _ => hfactor i j)
  rw [density_pair]
  apply (div_le_div_of_nonneg_right hprod hZ.le).trans
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    ← Real.exp_sum, ← Finset.mul_sum, spectralDistance, m, s, Z]
  exact le_of_eq (by ring)

-- The Gamma strip bound keeps the full cross distance on the compact input row.
private lemma gamma_product_bound (N : ℕ) (α R : ℝ) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∃ m : ℕ, ∀ w : TodaState N, ∀ a : TodaState (N + 1), ‖a‖ ≤ R →
      ‖gammaProduct α w a‖ ≤ C * (1 + ‖w‖)^m *
        Real.exp (-Real.pi / 2 * crossDistance w a) := by
  obtain ⟨A, M, hA, hΓ⟩ := gamma_strip α α hα 0
  let B := A * (1 + R)^M
  let k := (N + 1) * (N + 2)
  refine ⟨B^k, by dsimp [B]; positivity, k * M, fun w a ha => ?_⟩
  have hfactor (i : Fin (N + 1)) (j : Fin (N + 2)) :
      ‖Complex.Gamma ((α : ℂ) + Complex.I * ↑(w i - a j))‖ ≤
        (B * (1 + ‖w‖)^M) * Real.exp (-Real.pi / 2 * |w i - a j|) := by
    have hd : |w i - a j| ≤ ‖w‖ + R :=
      (abs_sub _ _).trans (add_le_add (norm_le_pi_norm w i) ((norm_le_pi_norm a j).trans ha))
    have hp : 1 + |w i - a j| ≤ (1 + R) * (1 + ‖w‖) := by
      nlinarith only [hd, mul_nonneg hR (norm_nonneg w)]
    have h := hΓ ((α : ℂ) + Complex.I * ↑(w i - a j)) (by simp) (by simp)
    simp only [iteratedDeriv_zero, add_im, ofReal_im, I_mul_im, ofReal_re, zero_add] at h
    refine h.trans ?_
    dsimp [B]
    rw [show -Real.pi * |w i - a j| / 2 = -Real.pi / 2 * |w i - a j| by ring,
      mul_assoc A ((1 + R)^M), ← mul_pow]
    gcongr
  simp only [gammaProduct, norm_prod]
  calc
    _ ≤ ∏ i : Fin (N + 1), ∏ j : Fin (N + 2),
      (B * (1 + ‖w‖)^M) * Real.exp (-Real.pi / 2 * |w i - a j|) := by
        gcongr with i _ j _
        exact hfactor i j
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum, crossDistance, k, ← pow_mul]
      rw [Nat.mul_comm (N + 2) (N + 1), Nat.mul_comm ((N + 1) * (N + 2)) M,
        Nat.mul_assoc, Nat.mul_comm (N + 2) (N + 1)]

-- Astra (5) with a zero lower row gives the within-row bound by (rank - 1) times the mass.
private lemma spectralDistance_le_mass (N : ℕ) (w : TodaState N) :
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

private lemma cross_defect_bound (N : ℕ) (w : TodaState N) (a : TodaState (N + 1))
    {R : ℝ} (ha : ‖a‖ ≤ R) :
    2 * mass w - (N + 1 : ℝ) * (N + 2 : ℝ) * R ≤
      crossDistance w a - spectralDistance w := by
  have h (i : Fin (N + 1)) (j : Fin (N + 2)) : |w i| - R ≤ |w i - a j| := by
    have hj : |a j| ≤ R := (norm_le_pi_norm a j).trans ha
    exact (sub_le_sub_left hj _).trans
      ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one] at hs
  change (N + 2 : ℝ) * mass w - (N + 1 : ℝ) * ((N + 2 : ℝ) * R) ≤ crossDistance w a at hs
  linarith only [hs, spectralDistance_le_mass N w]

private lemma continuous_mellinBarnes_product (N : ℕ) (x : TodaState N) (t α : ℝ)
    (hα : 0 < α) :
    Continuous (fun p : TodaState N × TodaState (N + 1) =>
      mellinBarnesIntegrand N x t p.2 α p.1) := by
  have hg : Continuous (fun p : TodaState N × TodaState (N + 1) =>
      giventalIntegral N x p.1) :=
    (givental_kernel_domain N).1.comp (continuous_const.prodMk continuous_fst)
  have hp : Continuous (fun p : TodaState N × TodaState (N + 1) =>
      Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)) +
        Complex.I * ↑(t * (trace p.2 - trace p.1)))) := by
    unfold trace
    fun_prop
  exact (hp.mul hg).mul (continuous_gammaProduct hα)

-- K:2896–2914. Bound the kernel times both densities before applying Fubini.
private lemma mellinBarnes_test_majorant (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (x : TodaState N) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ,
      let P := Real.exp (α * (trace x - (N + 1 : ℝ) * t))
      let v := fun w : TodaState N => (P * C) * ((1 + ‖w‖)^m * Real.exp (-Real.pi * mass w))
      Integrable v ∧ ∀ (w : TodaState N) (a : TodaState (N + 1)),
        density N w * density (N + 1) a * ‖mellinBarnesIntegrand N x t a α w * F a‖ ≤
          v w * (tsupport F).indicator (fun _ => (1 : ℝ)) a := by
  let K := tsupport F
  have hK : IsCompact K := hF.1
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn id K)
  let R := max 0 R₀
  have hR : ∀ a ∈ K, ‖a‖ ≤ R := fun a ha => (hR₀ a ha).trans (le_max_right _ _)
  let U (a : TodaState (N + 1)) := density (N + 1) a * ‖F a‖
  have hUc : Continuous U := (continuous_density _).mul hF.2.1.continuous.norm
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hUc.continuousOn
  let A := max 1 A₀
  have hA : ∀ a ∈ K, U a ≤ A := fun a ha =>
    (le_abs_self _).trans ((hA₀ a ha).trans (le_max_right _ _))
  obtain ⟨D, hD, d, hd⟩ := density_bound N
  obtain ⟨G, hG, g, hg⟩ := gamma_product_bound N α R hα (le_max_left _ _)
  obtain ⟨L, l, hL, hl⟩ := givental_spectral_decay N {x} isCompact_singleton
  let m := d + l + g
  let B := (N + 1 : ℝ) * (N + 2 : ℝ) * R
  let C := D * L * G * A
  let C' := C * Real.exp (Real.pi / 2 * B)
  have hC : 0 ≤ C := by dsimp [C, A]; positivity
  -- The explicit real regulator carries all the dependence on t.
  refine ⟨C', m, fun t => ?_⟩
  let P := Real.exp (α * (trace x - (N + 1 : ℝ) * t))
  have hP : 0 ≤ P := Real.exp_nonneg _
  refine ⟨(PathLaws.Analysis.integrable_pow_mul_exp_sum m Real.pi_pos).const_mul (P * C'), ?_⟩
  have hphase (w : TodaState N) (a : TodaState (N + 1)) :
      ‖Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)) +
        Complex.I * ↑(t * (trace a - trace w)))‖ = P := by
    simp [P, Complex.norm_exp]
  -- The Gamma strip, spectral decay, and lower density leave precisely the cross defect.
  have hcombined (w : TodaState N) (a : TodaState (N + 1)) (ha : a ∈ K) :
      (density N w * (P * ‖giventalIntegral N x w‖ * ‖gammaProduct α w a‖)) * U a ≤
        (P * C) * (1 + ‖w‖)^m *
          Real.exp (-Real.pi / 2 * (crossDistance w a - spectralDistance w)) := by
    have hlw := hl x (Set.mem_singleton x) w
    have hgw := hg w a (hR a ha)
    have hdw := hd w
    have hd₀ := density_nonneg N w
    have hU₀ : 0 ≤ U a := mul_nonneg (density_nonneg _ _) (norm_nonneg _)
    have hA₀' := hA a ha
    calc
      _ ≤ (D * (1 + ‖w‖)^d * Real.exp (Real.pi * spectralDistance w) *
            (P * (L * (1 + ‖w‖)^l * Real.exp (-Real.pi * spectralDistance w / 2)) *
              (G * (1 + ‖w‖)^g * Real.exp (-Real.pi / 2 * crossDistance w a)))) * A := by
        gcongr
      _ = _ := by
        dsimp [C, m]
        rw [pow_add, pow_add]
        calc
          _ = P * (D * L * G * A) * ((1 + ‖w‖)^d * (1 + ‖w‖)^l * (1 + ‖w‖)^g) *
              (Real.exp (Real.pi * spectralDistance w) *
                Real.exp (-Real.pi * spectralDistance w / 2) *
                Real.exp (-Real.pi / 2 * crossDistance w a)) := by ring
          _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            ring
  -- The cross defect is at least twice the lower mass minus the compact-row cost.
  intro w a
  change _ ≤ (P * C') * ((1 + ‖w‖)^m * Real.exp (-Real.pi * mass w)) *
    K.indicator (fun _ => (1 : ℝ)) a
  by_cases ha : a ∈ K
  · have hdec : Real.exp (-Real.pi / 2 * (crossDistance w a - spectralDistance w)) ≤
        Real.exp (Real.pi / 2 * B) * Real.exp (-Real.pi * mass w) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (cross_defect_bound N w a (hR a ha))
        (show 0 ≤ Real.pi / 2 by positivity)
      linarith only [h]
    simp only [mellinBarnesIntegrand, norm_mul, hphase, Set.indicator_of_mem ha, mul_one]
    calc
      _ = (density N w * (P * ‖giventalIntegral N x w‖ * ‖gammaProduct α w a‖)) * U a := by
        dsimp [U]
        ring
      _ ≤ _ := (hcombined w a ha).trans <| by
        dsimp [C']
        calc
          _ ≤ (P * C * (1 + ‖w‖)^m) *
              (Real.exp (Real.pi / 2 * B) * Real.exp (-Real.pi * mass w)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = _ := by ring
  · have hz : F a = 0 := image_eq_zero_of_notMem_tsupport ha
    simp [hz, ha]

private lemma integrable_mellinBarnes_test_product (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (x : TodaState N) (t α : ℝ) (hα : 0 < α) :
    Integrable (fun p : TodaState N × TodaState (N + 1) =>
      mellinBarnesIntegrand N x t p.2 α p.1 * F p.2)
        ((sklyaninMeasure N).prod (sklyaninMeasure (N + 1))) := by
  let H (p : TodaState N × TodaState (N + 1)) :=
    mellinBarnesIntegrand N x t p.2 α p.1 * F p.2
  obtain ⟨_, _, hmajorant⟩ := mellinBarnes_test_majorant N F hF x α hα
  obtain ⟨hv, hpoint⟩ := hmajorant t
  have hj : Integrable ((tsupport F).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hF.1.measurableSet).2 (integrableOn_const hF.1.measure_lt_top.ne)
  have hdc (k : ℕ) : Measurable (fun w => ENNReal.ofReal (density k w)) :=
    (continuous_density k).measurable.ennreal_ofReal
  -- Realize the Sklyanin product as a single density over product Lebesgue measure.
  change Integrable H
    ((volume.withDensity fun w => ENNReal.ofReal (density N w)).prod
      (volume.withDensity fun a => ENNReal.ofReal (density (N + 1) a)))
  have hm : Measurable (fun p : TodaState N × TodaState (N + 1) =>
      ENNReal.ofReal (density N p.1) * ENNReal.ofReal (density (N + 1) p.2)) :=
    ((hdc N).comp measurable_fst).mul ((hdc (N + 1)).comp measurable_snd)
  rw [prod_withDensity (hdc N) (hdc (N + 1)),
    integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_nonneg _ _)]
  have hH : Continuous H :=
    (continuous_mellinBarnes_product N x t α hα).mul (hF.2.1.continuous.comp continuous_snd)
  refine (hv.mul_prod hj).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (((continuous_density N).comp continuous_fst).mul
      ((continuous_density (N + 1)).comp continuous_snd)).smul hH |>.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nonneg _ _) (density_nonneg _ _))]
    exact hpoint p.1 p.2

/-- Insert the guarded Mellin–Barnes recurrence and use absolute Fubini with the
Givental kernel included, as in Kozlowski's `equation reecrtiure action UN+1 par action UN`
and its positive-regulator form in Astra (20). -/
theorem synthesis_regulated_factor (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (x : TodaState N) (t α : ℝ) (hα : 0 < α) :
    ∃ hi : ∀ w u, Integrable (sliceIntegrand N F α w u) (sklyaninMeasure (N + 1)),
    let Q := fun w => giventalIntegral N x w * Complex.exp (-Complex.I * ↑(t * trace w)) *
      sliceTransform N F α hi (w, t)
    Integrable (fun a => giventalIntegral (N + 1) (Fin.snoc x t) a * F a)
      (sklyaninMeasure (N + 1)) ∧
    Integrable (fun p : TodaState N × TodaState (N + 1) =>
      mellinBarnesIntegrand N x t p.2 α p.1 * F p.2)
        ((sklyaninMeasure N).prod (sklyaninMeasure (N + 1))) ∧
    Integrable Q (sklyaninMeasure N) ∧
    (∫ a, giventalIntegral (N + 1) (Fin.snoc x t) a * F a ∂sklyaninMeasure (N + 1)) =
      Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t))) * ∫ w, Q w ∂sklyaninMeasure N := by
  -- Positive real parts and compact support give absolute convergence of every slice.
  let hi := integrable_sliceIntegrand N F hF α hα
  refine ⟨hi, ?_⟩
  intro Q
  let E := Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)))
  let H (p : TodaState N × TodaState (N + 1)) :=
    mellinBarnesIntegrand N x t p.2 α p.1 * F p.2
  let _ : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  let _ : SigmaFinite (sklyaninMeasure (N + 1)) := (sklyanin_measure_properties (N + 1)).1
  -- Insert the guarded recurrence in the synthesis integral and retain its absolute Fubini bound.
  have hrec (a : TodaState (N + 1)) :
      giventalIntegral (N + 1) (Fin.snoc x t) a * F a =
        ∫ w, H (w, a) ∂sklyaninMeasure N := by
    rw [(giventalIntegral_succ_mellinBarnes N x t a α hα).2, ← integral_mul_const]
  have hH : Integrable H ((sklyaninMeasure N).prod (sklyaninMeasure (N + 1))) :=
    integrable_mellinBarnes_test_product N F hF x t α hα
  have hleft : Integrable (fun a => giventalIntegral (N + 1) (Fin.snoc x t) a * F a)
      (sklyaninMeasure (N + 1)) :=
    hH.integral_prod_right.congr (ae_of_all _ fun a => (hrec a).symm)
  -- Separate the constant regulator and the lower-row phase from the slice integral.
  have hsplit (w : TodaState N) (a : TodaState (N + 1)) :
      H (w, a) = (E * (giventalIntegral N x w * Complex.exp (-Complex.I * ↑(t * trace w)))) *
        sliceIntegrand N F α w t a := by
    have harg : Complex.I * ↑(t * (trace a - trace w)) =
        -Complex.I * ↑(t * trace w) + Complex.I * ↑(t * trace a) := by
      push_cast
      ring
    simp only [H, E, mellinBarnesIntegrand, sliceIntegrand, harg, Complex.exp_add]
    ring
  have hright (w : TodaState N) :
      (∫ a, H (w, a) ∂sklyaninMeasure (N + 1)) = E * Q w := by
    simp_rw [hsplit w]
    rw [integral_const_mul]
    dsimp [Q, sliceTransform]
    ring
  have hQ : Integrable Q (sklyaninMeasure N) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) Q).mp
      (hH.integral_prod_left.congr (ae_of_all _ hright))
  refine ⟨hleft, hH, hQ, ?_⟩
  -- Both orders of integration agree with the absolute product integral.
  calc
    _ = ∫ a, ∫ w, H (w, a) ∂sklyaninMeasure N ∂sklyaninMeasure (N + 1) :=
      integral_congr_ae (ae_of_all _ hrec)
    _ = ∫ p, H p ∂((sklyaninMeasure N).prod (sklyaninMeasure (N + 1))) :=
      (integral_prod_symm H hH).symm
    _ = ∫ w, ∫ a, H (w, a) ∂sklyaninMeasure (N + 1) ∂sklyaninMeasure N :=
      integral_prod H hH
    _ = E * ∫ w, Q w ∂sklyaninMeasure N := by
      simp_rw [hright, integral_const_mul]

end

end PathLaws.Whittaker
