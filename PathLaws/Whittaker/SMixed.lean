module

public import PathLaws.Whittaker.SMixedAux
public import PathLaws.Whittaker.Gustafson

@[expose] public section

open MeasureTheory Set PathLaws.Polymer.OCY
open scoped BigOperators ComplexInnerProductSpace ContDiff ENNReal FourierTransform Topology

namespace PathLaws.Whittaker

noncomputable section

private abbrev normalization (N : ℕ) : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)

private theorem normalization_pos (N : ℕ) : 0 < normalization N := by
  unfold normalization
  positivity

private theorem continuous_rho {n : ℕ} : Continuous (fun a : Fin n → ℝ => rho a) := by
  unfold rho
  fun_prop

private theorem sklyaninMeasure_rho (N : ℕ) :
    sklyaninMeasure N = volume.withDensity (fun a => ENNReal.ofReal (rho a / normalization N)) := by
  unfold sklyaninMeasure
  simp only [sklyanin_density_pair, Complex.ofReal_re, normalization]

private theorem integrable_sklyanin_iff {N : ℕ} {f : TodaState N → ℂ} :
    Integrable f (sklyaninMeasure N) ↔ Integrable (fun a => (rho a : ℂ) * f a) := by
  let d (a : TodaState N) := rho a / normalization N
  have hd : Measurable (fun a => ENNReal.ofReal (d a)) :=
    continuous_rho.div_const (normalization N) |>.measurable.ennreal_ofReal
  have hpos (a : TodaState N) : 0 ≤ d a := div_nonneg (rho_nonneg_slice _) (normalization_pos N).le
  rw [sklyaninMeasure_rho, integrable_withDensity_iff_integrable_smul' hd
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _), Complex.real_smul]
  change Integrable (fun a => (d a : ℂ) * f a) ↔ _
  have hd' (a : TodaState N) :
      (d a : ℂ) * f a = (normalization N : ℂ)⁻¹ * ((rho a : ℂ) * f a) := by
    dsimp only [d]
    rw [Complex.ofReal_div]
    ring
  simp_rw [hd']
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (normalization_pos N).ne'))) _

private theorem integral_sklyanin_rho {N : ℕ} (f : TodaState N → ℂ)
    (hf : Integrable f (sklyaninMeasure N)) :
    Integrable (fun a => (rho a : ℂ) * f a) ∧
      (∫ a, f a ∂sklyaninMeasure N) =
        (normalization N : ℂ)⁻¹ * ∫ a, (rho a : ℂ) * f a := by
  refine ⟨integrable_sklyanin_iff.mp hf, ?_⟩
  have hd : Measurable (fun a : TodaState N => ENNReal.ofReal (rho a / normalization N)) :=
    continuous_rho.div_const (normalization N) |>.measurable.ennreal_ofReal
  rw [sklyaninMeasure_rho, integral_withDensity_eq_integral_toReal_smul hd
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [ENNReal.toReal_ofReal (div_nonneg (rho_nonneg_slice _) (normalization_pos N).le),
    Complex.real_smul, Complex.ofReal_div]
  ring

private theorem continuous_equalTraceRow (N : ℕ) :
    Continuous (fun p : TodaState (N + 1) × TodaState N => equalTraceRow N p.1 p.2) := by
  have he (p : TodaState (N + 1) × TodaState N) :
      equalTraceRow N p.1 p.2 = sliceTraceChart N (trace p.1, p.2) :=
    (sliceTraceChart_apply N _ _).symm
  simp_rw [he]
  exact (continuous_sliceTraceChart N).comp (by unfold trace; fun_prop)

private theorem hasCompactSupport_equalTrace_pair {N : ℕ} {A B : TodaState (N + 1) → ℂ}
    (hA : HasCompactSupport A) (hB : HasCompactSupport B) :
    HasCompactSupport (fun p : TodaState (N + 1) × TodaState N =>
      A p.1 * star (B (equalTraceRow N p.1 p.2))) := by
  let init (b : TodaState (N + 1)) : TodaState N := fun i => b i.castSucc
  have hc : Continuous init := by unfold init; fun_prop
  have hK := hA.prod (hB.image hc)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  have hne : A p.1 * star (B (equalTraceRow N p.1 p.2)) ≠ 0 := hp
  refine ⟨subset_tsupport A (fun h => hne (by simp [h])),
    ⟨equalTraceRow N p.1 p.2, subset_tsupport B (fun h => hne (by simp [h])), ?_⟩⟩
  funext i
  exact Fin.snoc_castSucc _ _ i

private def sliceAmplitude (N : ℕ) (F : TodaState (N + 1) → ℂ) (α : ℝ) (w : TodaState N)
    (a : TodaState (N + 1)) : ℂ :=
  F a * (rho a : ℂ) * gammaProduct α w a

private theorem continuous_sliceAmplitude {N : ℕ} {F : TodaState (N + 1) → ℂ} {α : ℝ}
    (hF : Continuous F) (hα : 0 < α) :
    Continuous (fun p : TodaState N × TodaState (N + 1) => sliceAmplitude N F α p.1 p.2) :=
  ((hF.comp continuous_snd).mul (Complex.continuous_ofReal.comp
    (continuous_rho.comp continuous_snd))).mul (continuous_gammaProduct hα)

private theorem hasCompactSupport_sliceAmplitude {N : ℕ} {F : TodaState (N + 1) → ℂ}
    (hF : HasCompactSupport F) (α : ℝ) (w : TodaState N) :
    HasCompactSupport (sliceAmplitude N F α w) :=
  (hF.mul_right).mul_right

private theorem sliceTransform_fourier {N : ℕ} {F : TodaState (N + 1) → ℂ} {α : ℝ}
    (hF : spectralTest (N + 1) F) (hα : 0 < α) (w : TodaState N) :
    let A := sliceAmplitude N F α w
    let f := fun s : ℝ => ∫ b, A (sliceTraceChart N (s, b))
    (∀ s, Integrable (fun b => A (sliceTraceChart N (s, b)))) ∧ Integrable f ∧ MemLp f 2 ∧
      ∀ t, sliceTransform N F α (integrable_sliceIntegrand N F hF α hα) (w, t) =
        (normalization (N + 1) : ℂ)⁻¹ * (𝓕 f) (-(2 * Real.pi)⁻¹ * t) := by
  dsimp only
  let A := sliceAmplitude N F α w
  have hA : Continuous A := (continuous_sliceAmplitude hF.2.1.continuous hα).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨hI, hfc, hfk⟩ := slice_trace_marginal (hA.comp (continuous_sliceTraceChart N))
    (hasCompactSupport_comp_sliceTraceChart (hasCompactSupport_sliceAmplitude hF.1 α w))
  refine ⟨hI, hfc.integrable_of_hasCompactSupport hfk, hfc.memLp_of_hasCompactSupport hfk, ?_⟩
  intro t
  let phase (s : ℝ) := Complex.exp (Complex.I * ↑(t * s))
  -- Remove the density normalization before using the trace chart.
  obtain ⟨hWeighted, he⟩ := integral_sklyanin_rho (sliceIntegrand N F α w t)
    (integrable_sliceIntegrand N F hF α hα w t)
  let H (a : TodaState (N + 1)) := phase (trace a) * A a
  have hH (a : TodaState (N + 1)) : (rho a : ℂ) * sliceIntegrand N F α w t a = H a := by
    unfold H phase A sliceIntegrand sliceAmplitude
    ring
  simp_rw [hH] at hWeighted he
  unfold sliceTransform
  rw [he]
  congr 1
  have hp := measurePreserving_sliceTraceChart N
  have hi := hp.integrable_comp_of_integrable hWeighted
  rw [Measure.volume_eq_prod] at hi
  rw [← hp.integral_comp' H, Measure.volume_eq_prod,
    integral_prod (fun p => H (sliceTraceChart N p)) hi]
  simp only [H, trace_sliceTraceChart, integral_const_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_eq_mul]
  congr 1
  unfold phase
  congr 1
  push_cast
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hp
  field_simp

private theorem trace_marginal_pair {N : ℕ} {A B : TodaState (N + 1) → ℂ}
    (hA : Continuous A) (hB : Continuous B) (hAc : HasCompactSupport A) (hBc : HasCompactSupport B) :
    let M := fun p : TodaState (N + 1) × TodaState N =>
      A p.1 * star (B (equalTraceRow N p.1 p.2))
    let P := fun s : ℝ => (∫ a, A (sliceTraceChart N (s, a))) *
      star (∫ b, B (sliceTraceChart N (s, b)))
    (∀ s, Integrable (fun a => A (sliceTraceChart N (s, a)))) ∧
      (∀ s, Integrable (fun b => B (sliceTraceChart N (s, b)))) ∧ Integrable M ∧ Integrable P ∧
      (∫ s, P s) = ∫ p, M p := by
  dsimp only
  let M (p : TodaState (N + 1) × TodaState N) :=
    A p.1 * star (B (equalTraceRow N p.1 p.2))
  have hMc : Continuous M :=
    (hA.comp continuous_fst).mul (hB.comp (continuous_equalTraceRow N)).star
  have hM : Integrable M :=
    hMc.integrable_of_hasCompactSupport (hasCompactSupport_equalTrace_pair hAc hBc)
  have hAi := (slice_trace_marginal (hA.comp (continuous_sliceTraceChart N))
    (hasCompactSupport_comp_sliceTraceChart hAc)).1
  have hBi := (slice_trace_marginal (hB.comp (continuous_sliceTraceChart N))
    (hasCompactSupport_comp_sliceTraceChart hBc)).1
  refine ⟨hAi, hBi, hM, ?_⟩
  -- Pull back the first row, keeping the free coordinates of the second row.
  let e := (sliceTraceChart N).prodCongr (MeasurableEquiv.refl (TodaState N))
  have hp : MeasurePreserving e :=
    (measurePreserving_sliceTraceChart N).prod (MeasurePreserving.id volume)
  have hi := hp.integrable_comp_of_integrable hM
  rw [Measure.volume_eq_prod] at hi
  rw [← hp.integral_comp' M, Measure.volume_eq_prod, integral_prod (fun p => M (e p)) hi]
  have hpair (s : ℝ) (a b : TodaState N) :
      M (e ((s, a), b)) =
        A (sliceTraceChart N (s, a)) * star (B (sliceTraceChart N (s, b))) := by
    change A (sliceTraceChart N (s, a)) *
      star (B (equalTraceRow N (sliceTraceChart N (s, a)) b)) = _
    rw [equalTraceRow, trace_sliceTraceChart, sliceTraceChart_apply N s b]
  have hinner (p : ℝ × TodaState N) : (∫ b, M (e (p, b))) =
      A (sliceTraceChart N p) * star (∫ b, B (sliceTraceChart N (p.1, b))) := by
    rcases p with ⟨s, a⟩
    simp_rw [hpair, integral_const_mul]
    exact congrArg (_ * ·) integral_conj
  have hi' : Integrable (fun p : ℝ × TodaState N =>
      A (sliceTraceChart N p) * star (∫ b, B (sliceTraceChart N (p.1, b)))) :=
    hi.integral_prod_left.congr (ae_of_all _ hinner)
  have hProd := hi'.integral_prod_left
  simp only [integral_mul_const] at hProd
  refine ⟨hProd, ?_⟩
  simp_rw [hinner]
  rw [Measure.volume_eq_prod] at hi'
  -- Integrate first in the free coordinates, then in the common trace.
  rw [Measure.volume_eq_prod, integral_prod _ hi']
  simp only [integral_mul_const]


private def mixedSliceKernel (N : ℕ) (F G : TodaState (N + 1) → ℂ) (α β : ℝ)
    (p : TodaState N × (TodaState (N + 1) × TodaState N)) : ℂ :=
  let a := p.2.1
  let b := equalTraceRow N a p.2.2
  (F a * star (G b) * ↑(rho a * rho b)) *
    (gammaProduct α p.1 a * star (gammaProduct β p.1 b))

private theorem mixedSliceKernel_eq (N : ℕ) (F G : TodaState (N + 1) → ℂ) (α β : ℝ)
    (w : TodaState N) (p : TodaState (N + 1) × TodaState N) :
    mixedSliceKernel N F G α β (w, p) =
      sliceAmplitude N F α w p.1 *
        star (sliceAmplitude N G β w (equalTraceRow N p.1 p.2)) := by
  simp only [mixedSliceKernel, sliceAmplitude, Complex.ofReal_mul, star_mul]
  simp only [show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) from Complex.conj_ofReal]
  ring

private theorem slice_pair_at_row {N : ℕ} {F G : TodaState (N + 1) → ℂ}
    (hF : spectralTest (N + 1) F) (hG : spectralTest (N + 1) G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : TodaState N) :
    let U := sliceTransform N F α (integrable_sliceIntegrand N F hF α hα)
    let V := sliceTransform N G β (integrable_sliceIntegrand N G hG β hβ)
    let c : ℝ := (2 * Real.pi) / (normalization (N + 1))^2
    MemLp (fun t => U (w, t)) 2 ∧ MemLp (fun t => V (w, t)) 2 ∧
      Integrable (fun t => U (w, t) * star (V (w, t))) ∧
      Integrable (fun p => mixedSliceKernel N F G α β (w, p)) ∧
      (∫ t, U (w, t) * star (V (w, t))) =
        (c : ℂ) * ∫ p, mixedSliceKernel N F G α β (w, p) := by
  dsimp only
  let A := sliceAmplitude N F α w
  let B := sliceAmplitude N G β w
  let f := fun s : ℝ => ∫ b, A (sliceTraceChart N (s, b))
  let g := fun s : ℝ => ∫ b, B (sliceTraceChart N (s, b))
  have hA : Continuous A := (continuous_sliceAmplitude hF.2.1.continuous hα).comp
    (continuous_const.prodMk continuous_id)
  have hB : Continuous B := (continuous_sliceAmplitude hG.2.1.continuous hβ).comp
    (continuous_const.prodMk continuous_id)
  have hAc := hasCompactSupport_sliceAmplitude hF.1 α w
  have hBc := hasCompactSupport_sliceAmplitude hG.1 β w
  obtain ⟨_, hf, hf₂, hU⟩ := sliceTransform_fourier hF hα w
  obtain ⟨_, hg, hg₂, hV⟩ := sliceTransform_fourier hG hβ w
  -- Apply scalar Plancherel on the trace coordinate.
  obtain ⟨hu, hv, huv, _, he⟩ := slice_fourier_pair (f := f) (g := g) hf hg hf₂ hg₂
  obtain ⟨_, _, hM, _, hm⟩ := trace_marginal_pair hA hB hAc hBc
  simp_rw [hU, hV]
  let d := (normalization (N + 1) : ℂ)⁻¹
  change MemLp (fun t => d * (𝓕 f) (-(2 * Real.pi)⁻¹ * t)) 2 ∧
    MemLp (fun t => d * (𝓕 g) (-(2 * Real.pi)⁻¹ * t)) 2 ∧ _
  have hd : star d = d := by
    simp only [d, star_inv₀]
    rw [show star (normalization (N + 1) : ℂ) = _ from Complex.conj_ofReal _]
  have hprod (x y : ℂ) : (d * x) * star (d * y) = d^2 * (x * star y) := by
    rw [star_mul, hd]
    ring
  let u (t : ℝ) := (𝓕 f) (-(2 * Real.pi)⁻¹ * t)
  let v (t : ℝ) := (𝓕 g) (-(2 * Real.pi)⁻¹ * t)
  change MemLp (fun t => d * u t) 2 ∧ MemLp (fun t => d * v t) 2 ∧
    Integrable (fun t => (d * u t) * star (d * v t)) ∧
    Integrable (fun p => mixedSliceKernel N F G α β (w, p)) ∧
    (∫ t, (d * u t) * star (d * v t)) =
      (↑((2 * Real.pi / normalization (N + 1)^2) : ℝ) : ℂ) *
        ∫ p, mixedSliceKernel N F G α β (w, p)
  simp only [hprod]
  refine ⟨hu.const_mul d, hv.const_mul d, huv.const_mul (d^2), ?_, ?_⟩
  · simpa only [mixedSliceKernel_eq] using hM
  · rw [integral_const_mul, he]
    rw [show (∫ s, f s * star (g s)) =
        ∫ p : TodaState (N + 1) × TodaState N,
          A p.1 * star (B (equalTraceRow N p.1 p.2)) from hm]
    have hc (z : ℝ) : ((z : ℂ)⁻¹)^2 * (↑(2 * Real.pi : ℝ) : ℂ) =
        ↑(((2 * Real.pi) / z^2) : ℝ) := by
      rw [Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, inv_pow, mul_comm]
    dsimp only [d]
    rw [← mul_assoc, hc]
    simp only [mixedSliceKernel_eq, A, B]

private theorem integrable_mixedSliceKernel {N : ℕ} {F G : TodaState (N + 1) → ℂ}
    (hF : spectralTest (N + 1) F) (hG : spectralTest (N + 1) G) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    Integrable (mixedSliceKernel N F G α β) ((sklyaninMeasure N).prod volume) := by
  let W (p : TodaState (N + 1) × TodaState N) :=
    F p.1 * star (G (equalTraceRow N p.1 p.2)) * ↑(rho p.1 * rho (equalTraceRow N p.1 p.2))
  have hW : Continuous W :=
    ((hF.2.1.continuous.comp continuous_fst).mul
      (hG.2.1.continuous.comp (continuous_equalTraceRow N)).star).mul
      (Complex.continuous_ofReal.comp ((continuous_rho.comp continuous_fst).mul
        (continuous_rho.comp (continuous_equalTraceRow N))))
  have hWc : HasCompactSupport W := (hasCompactSupport_equalTrace_pair hF.1 hG.1).mul_right
  obtain ⟨Rf, hRf⟩ := hF.1.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn id (tsupport F))
  obtain ⟨Rg, hRg⟩ := hG.1.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn id (tsupport G))
  obtain ⟨C, _, hC, hdecay⟩ := slice_gamma_pair_decay N α β (max Rf Rg) hα hβ
  let d (w : TodaState N) := rho w / normalization N
  have hd : Measurable (fun w => ENNReal.ofReal (d w)) :=
    (continuous_rho.div_const (normalization N)).measurable.ennreal_ofReal
  have hdp : Measurable (fun p : TodaState N × (TodaState (N + 1) × TodaState N) =>
      ENNReal.ofReal (d p.1)) := hd.comp measurable_fst
  rw [sklyaninMeasure_rho, prod_withDensity_left hd,
    integrable_withDensity_iff_integrable_smul' hdp
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hd₀ (w : TodaState N) : 0 ≤ d w := div_nonneg (rho_nonneg_slice _) (normalization_pos N).le
  simp only [ENNReal.toReal_ofReal (hd₀ _), Complex.real_smul]
  -- Compact support in the tested rows leaves an integrable exponential in the integrated row.
  apply ((hC.div_const (normalization N)).mul_prod
    (hW.integrable_of_hasCompactSupport hWc).norm).mono'
  · apply Continuous.aestronglyMeasurable
    refine (Complex.continuous_ofReal.comp ((continuous_rho.div_const _).comp continuous_fst)).mul ?_
    have hga : Continuous (fun p : TodaState N × (TodaState (N + 1) × TodaState N) =>
        gammaProduct α p.1 p.2.1) := by
      let e (p : TodaState N × (TodaState (N + 1) × TodaState N)) := (p.1, p.2.1)
      have he : Continuous e := by unfold e; fun_prop
      change Continuous ((fun q : TodaState N × TodaState (N + 1) => gammaProduct α q.1 q.2) ∘ e)
      exact (continuous_gammaProduct hα).comp he
    have hgb : Continuous (fun p : TodaState N × (TodaState (N + 1) × TodaState N) =>
        gammaProduct β p.1 (equalTraceRow N p.2.1 p.2.2)) := by
      let e (p : TodaState N × (TodaState (N + 1) × TodaState N)) :=
        (p.1, equalTraceRow N p.2.1 p.2.2)
      have he : Continuous e := continuous_fst.prodMk ((continuous_equalTraceRow N).comp continuous_snd)
      change Continuous ((fun q : TodaState N × TodaState (N + 1) => gammaProduct β q.1 q.2) ∘ e)
      exact (continuous_gammaProduct hβ).comp he
    exact (hW.comp continuous_snd).mul (hga.mul hgb.star)
  · filter_upwards with p
    let a := p.2.1
    let b := equalTraceRow N a p.2.2
    change ‖(d p.1 : ℂ) * (W p.2 * (gammaProduct α p.1 a * star (gammaProduct β p.1 b)))‖ ≤
      _ / normalization N * ‖W p.2‖
    by_cases hzero : W p.2 = 0
    · simp only [hzero, zero_mul, mul_zero, norm_zero, le_refl]
    have hfa : F a ≠ 0 := fun h => hzero (by simp [W, a, h])
    have hgb : G b ≠ 0 := fun h => hzero (by simp [W, b, a, h])
    have ha : ‖a‖ ≤ max Rf Rg := (hRf a (subset_tsupport _ hfa)).trans (le_max_left _ _)
    have hb : ‖b‖ ≤ max Rf Rg := (hRg b (subset_tsupport _ hgb)).trans (le_max_right _ _)
    have hbound := div_le_div_of_nonneg_right (hdecay p.1 a b ha hb) (normalization_pos N).le
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd₀ _), norm_star]
    dsimp only [d]
    calc
      _ = ((rho p.1 * (‖gammaProduct α p.1 a‖ * ‖gammaProduct β p.1 b‖)) /
          normalization N) * ‖W p.2‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

private theorem stronglyMeasurable_sliceTransform {N : ℕ} {F : TodaState (N + 1) → ℂ} {α : ℝ}
    (hF : spectralTest (N + 1) F) (hα : 0 < α) :
    StronglyMeasurable (sliceTransform N F α (integrable_sliceIntegrand N F hF α hα)) := by
  have := (sklyanin_measure_properties (N + 1)).1
  let H (p : (TodaState N × ℝ) × TodaState (N + 1)) := sliceIntegrand N F α p.1.1 p.1.2 p.2
  change StronglyMeasurable (fun p => ∫ a, H (p, a) ∂sklyaninMeasure (N + 1))
  apply StronglyMeasurable.integral_prod_right'
  apply Continuous.stronglyMeasurable
  unfold H sliceIntegrand
  have h : Continuous (fun p : (TodaState N × ℝ) × TodaState (N + 1) =>
      Complex.exp (Complex.I * ↑(p.1.2 * trace p.2))) := by unfold trace; fun_prop
  have hg : Continuous (fun p : (TodaState N × ℝ) × TodaState (N + 1) =>
      gammaProduct α p.1.1 p.2) := by
    let e (p : (TodaState N × ℝ) × TodaState (N + 1)) := (p.1.1, p.2)
    have he : Continuous e := by unfold e; fun_prop
    change Continuous ((fun q : TodaState N × TodaState (N + 1) => gammaProduct α q.1 q.2) ∘ e)
    exact (continuous_gammaProduct hα).comp he
  exact (h.mul (hF.2.1.continuous.comp continuous_snd)).mul hg

private theorem memLp_sliceTransform {N : ℕ} {F : TodaState (N + 1) → ℂ} {α : ℝ}
    (hF : spectralTest (N + 1) F) (hα : 0 < α) :
    MemLp (sliceTransform N F α (integrable_sliceIntegrand N F hF α hα)) 2 (spectralProduct N) := by
  have := (sklyanin_measure_properties N).1
  let U := sliceTransform N F α (integrable_sliceIntegrand N F hF α hα)
  let c : ℝ := (2 * Real.pi) / (normalization (N + 1))^2
  have hU : StronglyMeasurable U := stronglyMeasurable_sliceTransform hF hα
  have hM := integrable_mixedSliceKernel hF hF hα hα
  have hI := (hM.integral_prod_left.const_mul (c : ℂ)).re
  have hpoint (w : TodaState N) : Integrable (fun t => ‖U (w, t)‖ ^ 2) ∧
      (∫ t, ‖U (w, t)‖ ^ 2) =
        ((c : ℂ) * ∫ p, mixedSliceKernel N F F α α (w, p)).re := by
    obtain ⟨hw, _, hpair, _, he⟩ := slice_pair_at_row hF hF hα hα w
    refine ⟨(memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw, ?_⟩
    have hr := congrArg Complex.re he
    have hsq (t : ℝ) : (U (w, t) * star (U (w, t))).re = ‖U (w, t)‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hpair' : Integrable (fun t => U (w, t) * star (U (w, t))) := hpair
    change Complex.reCLM (∫ t, U (w, t) * star (U (w, t))) = _ at hr
    rw [← Complex.reCLM.integral_comp_comm hpair'] at hr
    simpa only [Complex.reCLM_apply, hsq] using hr
  -- The diagonal trace pairing makes the integrals of the squared norms integrable in w.
  apply (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2
  change Integrable (fun p => ‖U p‖ ^ 2) ((sklyaninMeasure N).prod volume)
  refine (integrable_prod_iff (hU.measurable.norm.pow_const 2).aestronglyMeasurable).2
    ⟨ae_of_all _ fun w => (hpoint w).1, ?_⟩
  refine hI.congr (ae_of_all _ fun w => ?_)
  have habs (t : ℝ) : ‖‖U (w, t)‖ ^ 2‖ = ‖U (w, t)‖ ^ 2 :=
    Real.norm_of_nonneg (sq_nonneg _)
  change ((c : ℂ) * ∫ p, mixedSliceKernel N F F α α (w, p)).re = ∫ t, ‖‖U (w, t)‖ ^ 2‖
  simp only [habs]
  exact (hpoint w).2.symm

private theorem gustafson_gamma_pair {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (a b : TodaState (N + 1)) (htrace : trace b = trace a) :
    Integrable (fun w => gammaProduct α w a * star (gammaProduct β w b)) (sklyaninMeasure N) ∧
      (∫ w, gammaProduct α w a * star (gammaProduct β w b) ∂sklyaninMeasure N) =
        gammaProduct (α + β) b a / Complex.Gamma (((N + 2 : ℝ) * (α + β)) : ℝ) := by
  let A (j : Fin (N + 2)) : ℂ := (α : ℂ) - Complex.I * ↑(a j)
  let B (j : Fin (N + 2)) : ℂ := (β : ℂ) + Complex.I * ↑(b j)
  have hA (j : Fin (N + 2)) : 0 < (A j).re := by simpa [A] using hα
  have hB (j : Fin (N + 2)) : 0 < (B j).re := by simpa [B] using hβ
  have hΓ (w : TodaState N) :
      gammaProduct α w a * star (gammaProduct β w b) = gustafsonNumerator A B w := by
    have h₁ (i : Fin (N + 1)) (j : Fin (N + 2)) :
        (α : ℂ) + Complex.I * ↑(w i - a j) = A j + Complex.I * ↑(w i) := by
      dsimp [A]
      push_cast
      ring
    have h₂ (i : Fin (N + 1)) (j : Fin (N + 2)) :
        (starRingEnd ℂ) ((β : ℂ) + Complex.I * ↑(w i - b j)) = B j - Complex.I * ↑(w i) := by
      simp only [map_add, map_mul, B, Complex.ofReal_sub, map_sub, Complex.conj_ofReal, Complex.conj_I]
      ring
    simp only [gammaProduct, Complex.star_def, map_prod, ← Complex.Gamma_conj, h₁, h₂,
      ← Finset.prod_mul_distrib, gustafsonNumerator]
  have hsum : (∑ j, (A j + B j)) = (((N + 2 : ℝ) * (α + β)) : ℝ) := by
    have h := congrArg Complex.ofReal htrace
    simp only [trace, Complex.ofReal_sum] at h
    simp only [A, B, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [h]
    ring
  have hvalue : gustafsonValue A B =
      gammaProduct (α + β) b a / Complex.Gamma (((N + 2 : ℝ) * (α + β)) : ℝ) := by
    rw [gustafsonValue, hsum, gammaProduct, Finset.prod_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    dsimp [A, B]
    push_cast
    ring
  simpa only [hΓ, hvalue] using gustafson_identity N A B hA hB

/-- The mixed norm on equal-trace slices, formula (19) of Astra §7. -/
theorem slice_mixed_norm (N : ℕ) (F G : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (hG : spectralTest (N + 1) G)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (hiF : ∀ w t, Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
      (hiG : ∀ w t, Integrable (sliceIntegrand N G β w t) (sklyaninMeasure (N + 1))),
    let U := sliceTransform N F α hiF
    let V := sliceTransform N G β hiG
    let Q := fun p : TodaState (N + 1) × TodaState N =>
      let b := equalTraceRow N p.1 p.2
      F p.1 * star (G b) * ↑(rho p.1 * rho b) *
        gammaProduct (α + β) b p.1 / Complex.Gamma (((N + 2 : ℝ) * (α + β)) : ℝ)
    MemLp U 2 (spectralProduct N) ∧ MemLp V 2 (spectralProduct N) ∧
      Integrable (fun p => U p * star (V p)) (spectralProduct N) ∧ Integrable Q ∧
      (∫ p, U p * star (V p) ∂spectralProduct N) =
        ↑(((2 * Real.pi) / ((N + 2).factorial * (2 * Real.pi)^(N + 2))^2) : ℝ) *
          ∫ p, Q p := by
  have := (sklyanin_measure_properties N).1
  refine ⟨integrable_sliceIntegrand N F hF α hα, integrable_sliceIntegrand N G hG β hβ, ?_⟩
  let U := sliceTransform N F α (integrable_sliceIntegrand N F hF α hα)
  let V := sliceTransform N G β (integrable_sliceIntegrand N G hG β hβ)
  let Q (p : TodaState (N + 1) × TodaState N) :=
    let b := equalTraceRow N p.1 p.2
    F p.1 * star (G b) * ↑(rho p.1 * rho b) *
      gammaProduct (α + β) b p.1 / Complex.Gamma (((N + 2 : ℝ) * (α + β)) : ℝ)
  let c : ℝ := (2 * Real.pi) / (normalization (N + 1))^2
  change MemLp U 2 _ ∧ MemLp V 2 _ ∧ Integrable (fun p => U p * star (V p)) _ ∧
    Integrable Q ∧ (∫ p, U p * star (V p) ∂spectralProduct N) = (c : ℂ) * ∫ p, Q p
  have hu : MemLp U 2 (spectralProduct N) := memLp_sliceTransform hF hα
  have hv : MemLp V 2 (spectralProduct N) := memLp_sliceTransform hG hβ
  have huv : Integrable (fun p => U p * star (V p)) (spectralProduct N) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hv.toLp V) (hu.toLp U)).congr
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hp h'p
    rw [RCLike.inner_apply, hp, h'p]
    rfl
  -- The equal-trace condition removes the imaginary part of the Gustafson denominator.
  let K := mixedSliceKernel N F G α β
  have hK : Integrable K ((sklyaninMeasure N).prod volume) := integrable_mixedSliceKernel hF hG hα hβ
  have hgust (p : TodaState (N + 1) × TodaState N) :
      (∫ w, K (w, p) ∂sklyaninMeasure N) = Q p := by
    have ht : trace (equalTraceRow N p.1 p.2) = trace p.1 := by
      rw [show equalTraceRow N p.1 p.2 = sliceTraceChart N (trace p.1, p.2) from
        (sliceTraceChart_apply N _ _).symm, trace_sliceTraceChart]
    simp only [K, mixedSliceKernel, integral_const_mul,
      (gustafson_gamma_pair hα hβ _ _ ht).2, Q]
    ring
  refine ⟨hu, hv, huv, hK.integral_prod_right.congr (ae_of_all _ hgust), ?_⟩
  -- Exchange the absolutely integrable spectral rows and use the Gustafson value.
  calc
    _ = ∫ w, (∫ t, U (w, t) * star (V (w, t))) ∂sklyaninMeasure N :=
      integral_prod _ huv
    _ = ∫ w, (c : ℂ) * (∫ p, K (w, p)) ∂sklyaninMeasure N :=
      integral_congr_ae (ae_of_all _ fun w => (slice_pair_at_row hF hG hα hβ w).2.2.2.2)
    _ = (c : ℂ) * ∫ p, ∫ w, K (w, p) ∂sklyaninMeasure N := by
      rw [integral_const_mul, ← integral_prod _ hK, integral_prod_symm _ hK]
    _ = _ := by simp_rw [hgust]

end
end PathLaws.Whittaker
