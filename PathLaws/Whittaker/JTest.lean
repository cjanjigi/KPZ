module

public import PathLaws.Whittaker.Measure
public import PathLaws.Whittaker.JTestAux
public import PathLaws.Polymer.OCY.TodaMarkovAux
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Filter MeasureTheory Set
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped ContDiff Topology

namespace PathLaws.Whittaker

noncomputable section

private abbrev LaplaceRow (N : ℕ) := Fin (N + 2) × Fin (N + 1) → ℝ

local notation:max "Input " N:arg => TodaState N × ℝ
local notation:max "Output " N:arg => TodaState (N + 1)
local notation:max "Parameter " N:arg => ℝ × Output N
local notation:max "Integration " N:arg => Input N × LaplaceRow N
private theorem spectralProduct_locallyFinite (N : ℕ) :
    IsLocallyFiniteMeasure (spectralProduct N) := by
  have : IsLocallyFiniteMeasure (sklyaninMeasure N) :=
    ⟨fun a => ⟨Metric.closedBall a 1, Metric.closedBall_mem_nhds a zero_lt_one,
      (sklyanin_measure_properties N).2.1 _ (isCompact_closedBall a 1)⟩⟩
  unfold spectralProduct
  infer_instance

/-- For the positive regulator in Kozlowski's `Prop charactere isometrique J`,
the compact product test has an absolute integral against the spectral product measure. -/
theorem integrable_jIntegrand (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (α : ℝ) (hα : 0 < α) (w : Output N) :
    Integrable (jIntegrand N R α w) (spectralProduct N) := by
  -- The paired Sklyanin measure is finite on compacts, hence locally finite.
  have := spectralProduct_locallyFinite N
  -- The real part of each Gamma argument is the positive regulator.
  have hΓ : Continuous (fun p : Input N => gammaProduct α w p.1) := by
    unfold gammaProduct
    apply continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    apply continuousOn_univ.mp
    let z (p : Input N) : ℂ := (α : ℂ) + Complex.I * ↑(w i - p.1 j)
    have hz : Continuous z := by unfold z; fun_prop
    refine contDiffOn_gamma_positive.continuousOn.comp hz.continuousOn fun p _ => ?_
    simpa [z, Complex.mul_re] using hα
  -- The phase and Gamma factors leave the support inside that of the test.
  have hphase : Continuous (fun p : Input N =>
      Complex.exp (Complex.I * ↑(p.2 * trace w))) := by
    unfold trace
    fun_prop
  have hsupport : HasCompactSupport (jIntegrand N R α w) := by
    unfold jIntegrand
    exact (hR.1.mul_right).mul_right
  exact ((hR.2.1.continuous.mul hphase).mul hΓ).integrable_of_hasCompactSupport hsupport

/-- Permuting the output row preserves the phase and the rectangular Gamma kernel
in Kozlowski's `Prop charactere isometrique J`. -/
theorem jTransform_perm (N : ℕ) (R : Input N → ℂ) (α : ℝ)
    (hi : ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N))
    (σ : Equiv.Perm (Fin (N + 2))) (w : Output N) :
    jTransform N R α hi (fun i => w (σ i)) = jTransform N R α hi w := by
  have htrace : trace (fun i => w (σ i)) = trace w := Equiv.sum_comp σ w
  have hΓ (b : TodaState N) : gammaProduct α (fun i => w (σ i)) b = gammaProduct α w b := by
    unfold gammaProduct
    exact Equiv.prod_comp σ (fun (i : Fin (N + 2)) => ∏ j : Fin (N + 1), Complex.Gamma ((α : ℂ) + Complex.I * ↑(w i - b j)))
  simp only [jTransform, jIntegrand, htrace, hΓ]
private def jTestDensity (N : ℕ) (p : Input N) : ℝ :=
  rho p.1 / ((N + 1).factorial * (2 * Real.pi) ^ (N + 1))
private theorem jTestDensity_nonneg (N : ℕ) (p : Input N) : 0 ≤ jTestDensity N p := by
  unfold jTestDensity rho
  refine div_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_) (by positivity)
  refine div_nonneg ?_ Real.pi_pos.le
  rcases le_total 0 (p.1 j - p.1 i) with h | h
  · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le h))
  · exact mul_nonneg_of_nonpos_of_nonpos h
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))
private theorem jTestDensity_smooth (N : ℕ) : ContDiff ℝ ∞ (jTestDensity N) := by
  unfold jTestDensity rho
  fun_prop

private theorem spectralProduct_eq_withDensity (N : ℕ) :
    spectralProduct N = volume.withDensity (ENNReal.ofReal ∘ jTestDensity N) := by
  have h (a : TodaState N) : (sklyaninDensity N a).re = jTestDensity N (a, 0) := by
    rw [sklyanin_density_pair, Complex.ofReal_re]
    rfl
  have hm : Measurable (fun a : TodaState N => ENNReal.ofReal (sklyaninDensity N a).re) := by
    simp_rw [h]
    exact ENNReal.measurable_ofReal.comp ((jTestDensity_smooth N).continuous.measurable.comp
      (measurable_id.prodMk measurable_const))
  unfold spectralProduct sklyaninMeasure
  rw [prod_withDensity_left hm, ← Measure.volume_eq_prod]
  congr 1
  funext p
  exact congrArg ENNReal.ofReal (h p.1)

private theorem jTest_integral_density (N : ℕ) (f : Input N → ℂ)
    (hf : Integrable f (spectralProduct N)) :
    Integrable (fun p => (jTestDensity N p : ℂ) * f p) ∧
      (∫ p, f p ∂spectralProduct N) = ∫ p, (jTestDensity N p : ℂ) * f p := by
  have hm := ENNReal.measurable_ofReal.comp (jTestDensity_smooth N).continuous.measurable
  rw [spectralProduct_eq_withDensity, integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  rw [spectralProduct_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨by simpa only [Function.comp_apply, ENNReal.toReal_ofReal (jTestDensity_nonneg _ _),
    Complex.real_smul] using hf, by simp only [Function.comp_apply,
      ENNReal.toReal_ofReal (jTestDensity_nonneg _ _), Complex.real_smul]⟩
private def jTestFrequency (N : ℕ) (u : LaplaceRow N) : Input N →L[ℝ] ℝ :=
  ∑ i : Fin (N + 2) × Fin (N + 1), u i •
    ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.fst ℝ (TodaState N) ℝ))
private theorem jTestFrequency_apply (N : ℕ) (u : LaplaceRow N) (p : Input N) :
    jTestFrequency N u p = ∑ i, u i * p.1 i.2 := by
  simp [jTestFrequency]
private def jTestOuterPhase (N : ℕ) (α : ℝ) (w : Output N) (u : LaplaceRow N) : ℂ :=
  Complex.exp (-(α : ℂ) * ↑(∑ i, u i) - Complex.I * ↑(∑ i, w i.1 * u i))

private theorem jTest_laplace_split (N : ℕ) (α : ℝ) (w : Output N)
    (p : Input N) (u : LaplaceRow N) :
    (∏ i, Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1 - p.1 i.2)) * u i)) =
      jTestOuterPhase N α w u * Complex.exp (Complex.I * jTestFrequency N u p) := by
  rw [← Complex.exp_sum, jTestOuterPhase, ← Complex.exp_add, jTestFrequency_apply]
  congr 1
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
private theorem contDiffAt_gamma_positive {z : ℂ} (hz : 0 < z.re) :
    ContDiffAt ℝ ∞ Complex.Gamma z :=
  ((contDiffOn_gamma_positive z hz).contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).restrict_scalars ℝ
private def jTestAmplitude (N : ℕ) (R : Input N → ℂ)
    (α : ℝ) (w : Output N) (p : Input N) : ℂ :=
  (jTestDensity N p : ℂ) * jIntegrand N R (α + 1) w p
private theorem jTestAmplitude_support (N : ℕ) (R : Input N → ℂ) (α : ℝ) (w : Output N) :
    tsupport (jTestAmplitude N R α w) ⊆ tsupport R :=
  tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
private def jTestDiagonal (N : ℕ) : Input N := (fun _ => 1, 0)
private def jTestOrthantMeasure (N : ℕ) : Measure (LaplaceRow N) :=
  Measure.pi (fun _ => volume.restrict (Ioi 0))
private instance (N : ℕ) : SigmaFinite (jTestOrthantMeasure N) := by
  unfold jTestOrthantMeasure
  infer_instance
private def jTestMeasure (N : ℕ) : Measure (Integration N) := volume.prod (jTestOrthantMeasure N)
private def fourierFactor (N : ℕ) (u : LaplaceRow N) : ℂ := 1 + Complex.I * ↑(∑ i, u i)
private theorem jTest_orthant_ae (N : ℕ) :
    ∀ᵐ r ∂jTestMeasure N, ∀ i, 0 ≤ r.2 i := by
  have h : ∀ᵐ u ∂jTestOrthantMeasure N, ∀ i, 0 ≤ u i := by
    rw [jTestOrthantMeasure, ← Measure.restrict_pi_pi (μ := fun _ => volume)]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with u hu
    exact fun i => (hu i (mem_univ i)).le
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Input N)))).tendsto_ae.eventually h
private def jTestMajorant (N : ℕ) (R : Input N → ℂ) (k : ℕ) (C : ℝ) (r : Integration N) :=
  (tsupport R).indicator (fun _ => C) r.1 * ‖fourierFactor N r.2‖⁻¹ ^ k

-- On the positive orthant the common frequency bounds both one and the coordinate sum.
private theorem orthant_fourier_bound {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    max 1 (∑ i, u i) ≤ ‖1 + Complex.I * (↑(∑ i, u i) : ℂ)‖ := by
  apply max_le
  · simpa [Complex.mul_re] using Complex.abs_re_le_norm (1 + Complex.I * (↑(∑ i, u i) : ℂ))
  · simpa [Complex.mul_im, abs_of_nonneg (Finset.sum_nonneg fun i _ => hu i)] using
      Complex.abs_im_le_norm (1 + Complex.I * (↑(∑ i, u i) : ℂ))
-- Astra (24): the orthant tail is integrable after sufficiently many integrations by parts.
private theorem integrable_orthant_fourier_factor {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : (volume : Measure (ι → ℝ)).integrablePower ≤ k) :
    Integrable (fun u : ι → ℝ => ‖1 + Complex.I * (↑(∑ i, u i) : ℂ)‖⁻¹ ^ k)
      (Measure.pi (fun _ => volume.restrict (Ioi 0))) := by
  let d := (volume : Measure (ι → ℝ)).integrablePower
  rw [← Measure.restrict_pi_pi (μ := fun _ => volume)]
  refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul (2 ^ k)).restrict.mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with u hu
  have hpos i : 0 ≤ u i := (hu i (mem_univ i)).le
  let c : ℝ := ‖1 + Complex.I * (↑(∑ i, u i) : ℂ)‖
  have hc₁ := (le_max_left 1 (∑ i, u i)).trans (orthant_fourier_bound hpos)
  have hc₂ := (le_max_right 1 (∑ i, u i)).trans (orthant_fourier_bound hpos)
  have hs : ‖u‖ ≤ ∑ i, u i :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hpos i)).mpr fun i => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hpos i)] using
        Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  have h : c⁻¹ ≤ 2 * (1 + ‖u‖)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (zero_lt_one.trans_le hc₁) (by positivity)]
    linarith only [hc₁, hc₂, hs]
  change ‖c⁻¹ ^ k‖ ≤ 2 ^ k * (1 + ‖u‖) ^ (-(d : ℝ))
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  refine (pow_le_pow_left₀ (by positivity) h k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by simp)) hk) (by positivity)
private theorem jTestMajorant_integrable (N : ℕ) {R : Input N → ℂ} (hR : HasCompactSupport R)
    {k : ℕ} (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k) (C : ℝ) :
    Integrable (jTestMajorant N R k C) (jTestMeasure N) :=
  ((integrable_indicator_iff (isClosed_tsupport R).measurableSet).mpr
    (integrableOn_const (hs := hR.measure_lt_top.ne))).mul_prod (integrable_orthant_fourier_factor hk)
private def jTestBoundaryIntegrand (N : ℕ) (R : Input N → ℂ) (k : ℕ)
    (a : Parameter N) (r : Integration N) : ℂ :=
  jTestOuterPhase N a.1 a.2 r.2 *
    (jTestDifferentiatedAmplitude (jTestDiagonal N) k (jTestAmplitude N R a.1 a.2) r.1 *
      Complex.exp (Complex.I * jTestFrequency N r.2 r.1)) /
      fourierFactor N r.2 ^ k

private theorem jTestAmplitude_joint (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) :
    ContDiffOn ℝ ∞
      (fun q : (Parameter N) × (Input N) =>
        jTestAmplitude N R q.1.1 q.1.2 q.2)
      ({a : Parameter N | -1 < a.1} ×ˢ univ) := by
  unfold jTestAmplitude jIntegrand gammaProduct trace
  refine ((Complex.ofRealCLM.contDiff.comp
    ((jTestDensity_smooth N).comp contDiff_snd)).contDiffOn).mul
    ((hR.2.1.comp contDiff_snd).contDiffOn.mul ?_ |>.mul ?_)
  · apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun q : (Parameter N) × (Input N) =>
      Complex.exp (Complex.I * Complex.ofRealCLM (q.2.2 * ∑ i, q.1.2 i)))
    fun_prop
  · apply contDiffOn_prod fun i _ => contDiffOn_prod fun j _ => ?_
    intro q hq
    let z (q : (Parameter N) × (Input N)) : ℂ :=
      Complex.ofRealCLM (q.1.1 + 1) + Complex.I * Complex.ofRealCLM (q.1.2 i - q.2.1 j)
    have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
    have hq' : -1 < q.1.1 := hq.1
    have hzre : 0 < (z q).re := by
      simpa [z, Complex.mul_re] using (show 0 < q.1.1 + 1 by linarith only [hq'])
    exact ((contDiffAt_gamma_positive hzre).comp q hz.contDiffAt).contDiffWithinAt
private theorem jTestAmplitude_smooth (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (α : ℝ) (hα : -1 < α) (w : Output N) :
    ContDiff ℝ ∞ (jTestAmplitude N R α w) := by
  apply contDiffOn_univ.mp
  let e (p : Input N) := ((α, w), p)
  have he : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  exact (jTestAmplitude_joint N R hR).comp (f := e)
    he.contDiffOn (fun _ _ => ⟨hα, mem_univ _⟩)

private theorem jTestBoundaryIntegrand_ae_bound (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) {a : Parameter N} (ha : 0 ≤ a.1)
    {C : ℝ} (hC : ∀ p ∈ tsupport R,
      ‖jTestDifferentiatedAmplitude (jTestDiagonal N) k
        (jTestAmplitude N R a.1 a.2) p‖ ≤ C) :
    ∀ᵐ r ∂jTestMeasure N, ‖jTestBoundaryIntegrand N R k a r‖ ≤
      jTestMajorant N R k C r := by
  have hS := (jTestDifferentiatedAmplitude_smooth_support (jTestDiagonal N) k
    (jTestAmplitude_smooth N R hR a.1 (by linarith only [ha]) a.2)).2.trans
      (jTestAmplitude_support N R a.1 a.2)
  filter_upwards [jTest_orthant_ae N] with r hu
  have ho : ‖jTestOuterPhase N a.1 a.2 r.2‖ ≤ 1 := by
    rw [jTestOuterPhase, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
    simp [Complex.mul_re, mul_nonneg ha (Finset.sum_nonneg fun i _ => hu i)]
  have hp : ‖Complex.exp (Complex.I * jTestFrequency N r.2 r.1)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  simp only [jTestMajorant, jTestBoundaryIntegrand, norm_mul, hp, mul_one, norm_inv, norm_pow, div_eq_mul_inv,
    ← inv_pow]
  by_cases hr : r.1 ∈ tsupport R
  · rw [indicator_of_mem hr]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) ho).trans (hC _ hr)) (by positivity)
  · rw [indicator_of_notMem hr, image_eq_zero_of_notMem_tsupport (fun h => hr (hS h))]
    simp

private theorem jTestBoundaryIntegrand_smoothOn (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (jTestBoundaryIntegrand N R k))
      ({a : Parameter N | -1 < a.1} ×ˢ univ) := by
  let s := {a : Parameter N | -1 < a.1}
  let X := (Parameter N) × (Integration N)
  have hs : IsOpen s := isOpen_lt continuous_const continuous_fst
  have hA := jTestDifferentiatedAmplitude_contDiffOn
    (A := fun a => jTestAmplitude N R a.1 a.2) hs (jTestAmplitude_joint N R hR) (jTestDiagonal N) k
  have hc : ContDiff ℝ ∞ (fun q : X => Complex.exp (Complex.I * jTestFrequency N q.2.2 q.2.1)) := by
    simp only [jTestFrequency_apply]
    change ContDiff ℝ ∞ (fun q : X =>
      Complex.exp (Complex.I * Complex.ofRealCLM (∑ i, q.2.2 i * q.2.1.1 i.2)))
    fun_prop
  have ho : ContDiff ℝ ∞ (fun q : X => jTestOuterPhase N q.1.1 q.1.2 q.2.2) := by
    change ContDiff ℝ ∞ (fun q : X =>
      Complex.exp (-(Complex.ofRealCLM q.1.1) * Complex.ofRealCLM (∑ i, q.2.2 i) -
        Complex.I * Complex.ofRealCLM (∑ i, q.1.2 i.1 * q.2.2 i)))
    fun_prop
  let e (q : X) := (q.1, q.2.1)
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hA' := hA.comp (f := e) (s := s ×ˢ univ) he.contDiffOn (fun _ ha => ⟨ha.1, mem_univ _⟩)
  let D (q : X) := (1 + Complex.I * Complex.ofRealCLM (∑ i, q.2.2 i)) ^ k
  have hD : ContDiff ℝ ∞ D := by unfold D; fun_prop
  have hne (q : X) : D q ≠ 0 := by
    apply pow_ne_zero
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.mul_re] at hr
  change ContDiffOn ℝ ∞ (fun q : X =>
    jTestOuterPhase N q.1.1 q.1.2 q.2.2 *
      (jTestDifferentiatedAmplitude (jTestDiagonal N) k (jTestAmplitude N R q.1.1 q.1.2) q.2.1 *
        Complex.exp (Complex.I * jTestFrequency N q.2.2 q.2.1)) / D q) (s ×ˢ univ)
  simp only [div_eq_mul_inv]
  exact (ho.contDiffOn.mul (hA'.mul hc.contDiffOn)).mul (hD.contDiffOn.inv fun q _ => hne q)

private theorem jTestBoundaryIntegrand_compact_majorant (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k)
    {K : Set (Parameter N)} (hK : IsCompact K) (hKpos : ∀ a ∈ K, 0 ≤ a.1) :
    ∃ g : Integration N → ℝ,
      Integrable g (jTestMeasure N) ∧
      ∀ a ∈ K, ∀ᵐ r ∂jTestMeasure N,
        ‖jTestBoundaryIntegrand N R k a r‖ ≤ g r := by
  -- Smoothness of the shifted amplitude gives a uniform compact-parameter bound.
  have hA := (jTestDifferentiatedAmplitude_contDiffOn (A := fun a => jTestAmplitude N R a.1 a.2)
    (isOpen_lt (f := fun _ : Parameter N => (-1 : ℝ)) continuous_const continuous_fst)
    (jTestAmplitude_joint N R hR) (jTestDiagonal N) k).continuousOn
  obtain ⟨C, hC⟩ := (hK.prod hR.1).exists_bound_of_continuousOn
    (hA.mono (fun q hq => ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hKpos q.1 hq.1), mem_univ _⟩))
  exact ⟨jTestMajorant N R k C, jTestMajorant_integrable N hR.1 hk C,
    fun a ha => jTestBoundaryIntegrand_ae_bound N R hR k (hKpos a ha)
      (fun p hp => hC (a, p) ⟨ha, hp⟩)⟩
private theorem jTestBoundaryIntegrand_continuous_slice (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) {a : Parameter N} (ha : -1 < a.1) :
    Continuous (jTestBoundaryIntegrand N R k a) := by
  apply continuousOn_univ.mp
  let e (r : Integration N) := (a, r)
  have he : Continuous e := continuous_const.prodMk continuous_id
  exact (jTestBoundaryIntegrand_smoothOn N R hR k).continuousOn.comp (f := e)
    he.continuousOn (fun _ _ => ⟨ha, mem_univ _⟩)
private theorem jTestBoundaryIntegrand_integrable (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k)
    {a : Parameter N} (ha : 0 ≤ a.1) :
    Integrable (jTestBoundaryIntegrand N R k a) (jTestMeasure N) := by
  obtain ⟨g, hg, hb⟩ := jTestBoundaryIntegrand_compact_majorant N R hR k hk
    isCompact_singleton (K := {a}) (fun b hb => (mem_singleton_iff.mp hb).symm ▸ ha)
  exact hg.mono' (jTestBoundaryIntegrand_continuous_slice N R hR k
    (by linarith only [ha])).aestronglyMeasurable (hb a (mem_singleton _))

private theorem jTransform_eq_boundary_integral (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k)
    (α : ℝ) (hα : 0 < α) (w : Output N) :
    Integrable (jTestBoundaryIntegrand N R k (α, w)) (jTestMeasure N) ∧
      jTransform N R α (integrable_jIntegrand N R hR α hα) w =
        ∫ r, jTestBoundaryIntegrand N R k (α, w) r ∂jTestMeasure N := by
  have hB := jTestBoundaryIntegrand_integrable N R hR k hk (a := (α, w)) hα.le
  refine ⟨hB, ?_⟩
  let F (p : Input N) (u : LaplaceRow N) :=
    jTestAmplitude N R α w p *
      ∏ i, Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1 - p.1 i.2)) * u i)
  have hα' : -1 < α := by linarith only [hα]
  have hA := jTestAmplitude_smooth N R hR α hα' w
  have hcomp := hR.1.of_isClosed_subset (isClosed_tsupport _) (jTestAmplitude_support N R α w)
  have hiA := hA.continuous.integrable_of_hasCompactSupport (μ := volume) hcomp
  -- The absolute value of the Laplace product is independent of the input row.
  have hiB : Integrable (fun u : LaplaceRow N => ∏ i, Real.exp (-α * u i))
      (jTestOrthantMeasure N) :=
    Integrable.fintype_prod fun _ => integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  have hFc : Continuous (Function.uncurry F) := by
    apply hA.continuous.comp continuous_fst |>.mul
    apply continuous_finsetProd _ fun i _ => ?_
    fun_prop
  have hiF : Integrable (Function.uncurry F) (jTestMeasure N) := by
    apply (hiA.norm.mul_prod hiB).mono' hFc.aestronglyMeasurable
    refine .of_forall fun r => ?_
    dsimp only [Function.uncurry, F]
    simp [norm_prod, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im]
  -- Apply Gamma recurrence before exchanging the two absolute integrals.
  have hrec (p : Input N) :
      (jTestDensity N p : ℂ) * jIntegrand N R α w p =
        ∫ u, F p u ∂jTestOrthantMeasure N := by
    have h := (gammaProduct_eq_shift_mul_laplace hα w p.1).2
    simp only [F, integral_const_mul, jTestAmplitude, jIntegrand]
    rw [h]
    unfold jTestOrthantMeasure
    ring
  rw [jTransform, (jTest_integral_density N _ (integrable_jIntegrand N R hR α hα w)).2]
  simp_rw [hrec]
  unfold jTestMeasure
  rw [integral_integral_swap hiF,
    integral_prod_symm _ hB]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [F, jTest_laplace_split, mul_left_comm (jTestAmplitude N R α w _), integral_const_mul]
  -- The common spectral shift has frequency equal to the sum of every Laplace coordinate.
  have : Measure.IsAddHaarMeasure (volume : Measure (TodaState N)) :=
    isAddHaarMeasure_volume_pi _
  have : Measure.IsAddHaarMeasure (volume : Measure (Input N)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hparts := (integral_fourierPhase_eq_div (jTestAmplitude N R α w)
    (jTestAmplitude_smooth N R hR α hα' w)
    hcomp volume (jTestFrequency N u) (jTestDiagonal N) k).2.2
  have hfreq : jTestFrequency N u (jTestDiagonal N) = ∑ i, u i := by
    simp [jTestFrequency_apply, jTestDiagonal]
  rw [hparts, hfreq, ← mul_div_assoc, ← integral_const_mul, ← integral_div]
  rfl

private theorem jTestBoundary_compact_continuous (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k)
    {K : Set (Parameter N)} (hK : IsCompact K) (hKpos : ∀ a ∈ K, 0 ≤ a.1) :
    (∀ a ∈ K, Integrable (jTestBoundaryIntegrand N R k a) (jTestMeasure N)) ∧
      ContinuousOn (fun a => ∫ r, jTestBoundaryIntegrand N R k a r ∂jTestMeasure N) K := by
  refine ⟨fun a ha => jTestBoundaryIntegrand_integrable N R hR k hk (hKpos a ha), ?_⟩
  obtain ⟨g, hg, hb⟩ := jTestBoundaryIntegrand_compact_majorant N R hR k hk hK hKpos
  have hα (a : Parameter N) (ha : a ∈ K) : -1 < a.1 :=
    lt_of_lt_of_le (by norm_num) (hKpos a ha)
  refine continuousOn_of_dominated
    (fun a ha => (jTestBoundaryIntegrand_continuous_slice N R hR k (hα a ha)).aestronglyMeasurable)
    hb hg (.of_forall fun r => ?_)
  let e (a : Parameter N) := (a, r)
  have he : Continuous e := continuous_id.prodMk continuous_const
  exact (jTestBoundaryIntegrand_smoothOn N R hR k).continuousOn.comp (f := e) he.continuousOn
    (fun a ha => ⟨hα a ha, mem_univ _⟩)

private theorem jTest_locally_uniform_boundary (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (k : ℕ) (hk : (volume : Measure (LaplaceRow N)).integrablePower ≤ k) :
    (∀ w, Integrable (jTestBoundaryIntegrand N R k (0, w)) (jTestMeasure N)) ∧
    TendstoLocallyUniformly
      (fun α : {r : ℝ // 0 < r} => jTransform N R α (integrable_jIntegrand N R hR α α.property))
      (fun w => ∫ r, jTestBoundaryIntegrand N R k (0, w) r ∂jTestMeasure N)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  refine ⟨fun _ => jTestBoundaryIntegrand_integrable N R hR k hk le_rfl, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  let S := Icc (0 : ℝ) 1 ×ˢ K
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hC := (jTestBoundary_compact_continuous N R hR k hk hS
    (fun a ha => (mem_Icc.mp ha.1).1)).2
  have hU := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hC)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := hU ε hε
  have hmem : ∀ᶠ α : ℝ in 𝓝[>] 0, α < min δ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ zero_lt_one))
  filter_upwards [hmem.comap (f := (Subtype.val : {r : ℝ // 0 < r} → ℝ))] with α hα w hw
  rw [(jTransform_eq_boundary_integral N R hR k hk α α.property w).2]
  refine hdist (0, w) ⟨⟨le_rfl, zero_le_one⟩, hw⟩
    (α, w) ⟨⟨α.property.le, (lt_min_iff.mp hα).2.le⟩, hw⟩ ?_
  simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg α.property.le, hδ] using (lt_min_iff.mp hα).1
private def jTestOutputFrequency (N : ℕ) (u : LaplaceRow N) : TodaState (N + 1) →L[ℝ] ℝ :=
  ∑ i : Fin (N + 2) × Fin (N + 1), (-u i) • ContinuousLinearMap.proj i.1
private theorem jTestOutputFrequency_bound (N : ℕ) (u : LaplaceRow N) (hu : ∀ i, 0 ≤ u i) :
    ‖jTestOutputFrequency N u‖ ≤ ∑ i, u i := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hu i)
  intro w
  have he : jTestOutputFrequency N u w = ∑ i, -u i * w i.1 := by
    simp [jTestOutputFrequency]
  rw [he, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => by
    rw [norm_mul, Real.norm_eq_abs (-u i), abs_neg, abs_of_nonneg (hu i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i.1) (hu i)


private theorem jTestBoundary_one_order (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) (n : ℕ) :
    (∀ w, Integrable (jTestBoundaryIntegrand N R
      (n + (volume : Measure (LaplaceRow N)).integrablePower) (0, w)) (jTestMeasure N)) ∧
    ContDiff ℝ n (fun w => ∫ r,
      jTestBoundaryIntegrand N R (n + (volume : Measure (LaplaceRow N)).integrablePower) (0, w) r
        ∂jTestMeasure N) := by
  let d := (volume : Measure (LaplaceRow N)).integrablePower
  let A (w : Output N) (p : Input N) :=
    jTestDifferentiatedAmplitude (jTestDiagonal N) (n + d) (jTestAmplitude N R 0 w) p
  have hA : ContDiff ℝ ∞ (Function.uncurry A) := by
    let s := {a : Parameter N | -1 < a.1}
    have hs : IsOpen s := isOpen_lt continuous_const continuous_fst
    let e (q : Output N × (Input N)) := (((0 : ℝ), q.1), q.2)
    have he : ContDiff ℝ ∞ e := by unfold e; fun_prop
    apply contDiffOn_univ.mp
    exact (jTestDifferentiatedAmplitude_contDiffOn (A := fun a => jTestAmplitude N R a.1 a.2)
      hs (jTestAmplitude_joint N R hR) (jTestDiagonal N) (n + d)).comp (f := e) he.contDiffOn
        (fun _ _ => ⟨by norm_num [e, s], mem_univ _⟩)
  let F (w : Output N) (r : Integration N) :=
    jTestBoundaryIntegrand N R (n + d) (0, w) r
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    let e (q : Output N × (Integration N)) :=
      (((0 : ℝ), q.1), q.2)
    have he : ContDiff ℝ ∞ e := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact contDiffOn_univ.mp ((jTestBoundaryIntegrand_smoothOn N R hR (n + d)).comp
      (f := e) he.contDiffOn (fun _ _ => ⟨by norm_num [e], mem_univ _⟩))
  -- Further integrations by parts absorb the powers introduced by output derivatives.
  refine jTest_contDiff_nat_integral_of_dominated n _ F hF ?_
  intro m hm w
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, ∀ j,
      ∀ q ∈ Metric.closedBall w 1 ×ˢ tsupport R,
        ‖iteratedFDeriv ℝ j (fun y => A y q.2) q.1‖ ≤ C j := by
    exact Classical.skolem.mp fun j =>
      ((isCompact_closedBall w 1).prod hR.1).exists_bound_of_continuousOn
        (contDiff_iteratedFDeriv_uncurry A hA j).continuous.continuousOn
  let B := ∑ j ∈ Finset.range (n + 1), max 0 (C j)
  refine ⟨jTestMajorant N R d (4 ^ n * B), jTestMajorant_integrable N hR.1 le_rfl _, ?_⟩
  filter_upwards [jTest_orthant_ae N] with r hu y hy
  unfold jTestMajorant
  by_cases hp : r.1 ∈ tsupport R
  · rw [indicator_of_mem hp]
    let c : ℂ := 1 + Complex.I * (↑(∑ i, r.2 i) : ℂ)
    let b := Complex.exp (Complex.I * jTestFrequency N r.2 r.1)
    have hc : 1 ≤ ‖c‖ := (le_max_left _ _).trans (orthant_fourier_bound hu)
    have hsum : ∑ i, r.2 i ≤ ‖c‖ := (le_max_right _ _).trans (orthant_fourier_bound hu)
    have hb : ‖b‖ ≤ 1 := by simp [b, Complex.norm_exp, Complex.mul_re]
    have hℓ : 1 + ‖jTestOutputFrequency N r.2‖ ≤ 2 * ‖c‖ := by
      linarith only [hc, (jTestOutputFrequency_bound N r.2 hu).trans hsum]
    have hB j (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (fun z => A z r.1) y‖ ≤ B :=
      (hC j (y, r.1) ⟨Metric.ball_subset_closedBall hy, hp⟩).trans
        ((le_max_right _ _).trans (Finset.single_le_sum (fun l _ => le_max_left 0 (C l))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    have heq : (fun z => F z r) =
        fun z => b / c ^ (n + d) * (A z r.1 * Complex.exp (Complex.I * jTestOutputFrequency N r.2 z)) := by
      funext z
      have hph : jTestOuterPhase N 0 z r.2 =
          Complex.exp (Complex.I * jTestOutputFrequency N r.2 z) := by
        unfold jTestOuterPhase jTestOutputFrequency
        congr 1
        push_cast
        simp [mul_comm]
      simp only [F, jTestBoundaryIntegrand, hph, b, c, A, fourierFactor]
      ring
    rw [heq]
    exact jTest_norm_iteratedFDeriv_phase_div
      (hA.comp (contDiff_id.prodMk contDiff_const)) _ y hm d c b hc hb hℓ hB
  · rw [indicator_of_notMem hp, zero_mul]
    have hz : (fun z => F z r) = fun _ => 0 := by
      funext z
      have hs := (jTestDifferentiatedAmplitude_smooth_support (jTestDiagonal N) (n + d)
        (jTestAmplitude_smooth N R hR 0 (by norm_num) z)).2
      have hzA : A z r.1 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp (jTestAmplitude_support N R 0 z (hs h))
      change jTestOuterPhase N 0 z r.2 *
        (A z r.1 * Complex.exp (Complex.I * jTestFrequency N r.2 r.1)) / _ = 0
      rw [hzA, zero_mul, mul_zero, zero_div]
    simp [hz]

/-- The smooth compact-uniform and permutation parts of the test boundary in Astra (24).
The boundary arises from absolutely integrable fixed-orthant representatives. -/
theorem j_test_boundary_locally_uniform (N : ℕ) (R : Input N → ℂ)
    (hR : productTest N R) :
    ∃ J : Output N → ℂ,
      ContDiff ℝ ∞ J ∧ TendstoLocallyUniformly
        (fun α : {r : ℝ // 0 < r} => jTransform N R α (integrable_jIntegrand N R hR α α.property))
        J (comap Subtype.val (𝓝[>] (0 : ℝ))) ∧
      ∀ (σ : Equiv.Perm (Fin (N + 2))) w, J (fun i => w (σ i)) = J w := by
  let k := (volume : Measure (LaplaceRow N)).integrablePower
  have h := (jTest_locally_uniform_boundary N R hR k le_rfl).2
  have hbot : NeBot (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] 0)) :=
    (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem (by
      exact mem_of_superset self_mem_nhdsWithin (fun x hx => ⟨⟨x, hx⟩, rfl⟩))
  have ht := h.tendstoLocallyUniformlyOn (s := univ)
  refine ⟨_, contDiff_infty.mpr (fun n => ?_), h, ?_⟩
  · have hn := jTest_locally_uniform_boundary N R hR (n + k) (Nat.le_add_left k n)
    have he := (hn.2.tendstoLocallyUniformlyOn (s := univ)).unique ht
    apply contDiffOn_univ.mp
    exact (jTestBoundary_one_order N R hR n).2.contDiffOn.congr (fun w hw => (he hw).symm)
  intro σ w
  refine tendsto_nhds_unique (ht.tendsto_at (mem_univ (fun i => w (σ i)))) ?_
  apply (ht.tendsto_at (mem_univ w)).congr'
  exact .of_forall fun α => (jTransform_perm N R α _ σ w).symm

/-- The locally uniform test boundary and polynomial-loss exponential decay in Astra (24). -/
theorem j_test_boundary (N : ℕ) (R : TodaState N × ℝ → ℂ) (hR : productTest N R) :
    ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N))
      (J : TodaState (N + 1) → ℂ) (C : ℝ) (M : ℕ),
      0 < C ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J ∧
      TendstoLocallyUniformly (fun α : {r : ℝ // 0 < r} => jTransform N R α (hi α α.property))
        J (comap Subtype.val (𝓝[>] (0 : ℝ))) ∧
      (∀ (σ : Equiv.Perm (Fin (N + 2))) w, J (fun i => w (σ i)) = J w) ∧
      ∀ (α : ℝ) (hα : 0 < α), α ≤ 1 → ∀ w,
        ‖jTransform N R α (hi α hα) w‖ ≤ C * (1 + ‖w‖)^M *
          Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ j, |w j|) / 2) := by
  obtain ⟨J, hJ, hlim, hsymm⟩ := j_test_boundary_locally_uniform N R hR
  let H (p : TodaState N × ℝ) := (jTestDensity N p : ℂ) * R p
  have hH : ContDiff ℝ ∞ H :=
    (Complex.ofRealCLM.contDiff.comp (jTestDensity_smooth N)).mul hR.2.1
  let k := (volume : Measure (LaplaceRow N)).integrablePower
  -- Apply the uniform Gamma-product estimate to the test with the Sklyanin density absorbed.
  obtain ⟨C, M, hC, h⟩ := differentiated_jTest_amplitude_decay N k H hH hR.1
  let μ := jTestMeasure N
  let G := jTestMajorant N R k 1
  have hG := jTestMajorant_integrable N hR.1 (k := k) le_rfl 1
  have hG₀ : 0 ≤ ∫ r, G r ∂μ :=
    integral_nonneg (fun _ => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity))
  refine ⟨integrable_jIntegrand N R hR, J, C * (1 + ∫ r, G r ∂μ), M,
    mul_pos hC (by positivity), hJ, hlim, hsymm, ?_⟩
  intro α hα hα' w
  let D := C * (1 + ‖w‖)^M * Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ i, |w i|) / 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : ∀ p ∈ tsupport R,
      ‖jTestDifferentiatedAmplitude (jTestDiagonal N) k (jTestAmplitude N R α w) p‖ ≤ D := by
    have heq : jTestAmplitude N R α w =
        (fun q => H q * gammaProduct (α + 1) w q.1 * Complex.exp (Complex.I * ↑(q.2 * trace w))) := by
      funext q
      unfold jTestAmplitude H jIntegrand
      ring
    rw [heq]
    exact h α hα.le hα' w
  rw [(jTransform_eq_boundary_integral N R hR k le_rfl α hα w).2]
  -- Integrate the fixed orthant majorant, which is independent of the regulator and output.
  have hbound := jTestBoundaryIntegrand_ae_bound N R hR k (a := (α, w)) hα.le hA
  refine (norm_integral_le_of_norm_le (hG.const_mul D) (hbound.mono fun r hr => ?_)).trans ?_
  · exact hr.trans_eq (by by_cases hp : r.1 ∈ tsupport R <;> simp [jTestMajorant, hp])
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD).trans_eq (by unfold D; ring_nf; rfl)

end

end PathLaws.Whittaker
