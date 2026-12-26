module

public import PathLaws.Polymer.OCY.TodaSpectralEntrance
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import PathLaws.Whittaker.Ocy
public import PathLaws.Whittaker.SMixedAux

@[expose] public section

open MeasureTheory Filter Set KPZErgodicity.GridTail PathLaws.Polymer.OCY
open scoped BigOperators NNReal Topology

noncomputable section

/-- The Givental integral in O'Connell `if` is continuous in the top row
at each imaginary spectral parameter. -/
theorem continuous_givental_integral (N : ℕ) (a : TodaState N) :
    Continuous (fun x =>
      have _h := integrable_whittaker_fourier N x a
      ∫ z, whittakerFourierIntegrand N x a z) := by
  exact (PathLaws.Whittaker.givental_kernel_domain N).1.comp
    (continuous_id.prodMk continuous_const)

/-- The guarded density of O'Connell `theta` and BCF `WMdef` is continuous.
The outer integral uses `integrable_whittaker_spectral_weight` and the
zero-drift Whittaker value bounds the inner Fourier integral. -/
theorem continuous_whittakerEntranceDensity (N : ℕ) (τ : PositiveTime)
    (h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x)) :
    Continuous (whittakerEntranceDensity N τ h) := by
  obtain ⟨ψ, hψ, hψc⟩ := exists_continuous_whittaker_values N
  have hchoice (x : TodaState N) : Classical.choose (existsUnique_whittaker_value N x).exists = ψ x :=
    (existsUnique_whittaker_value N x).unique
      (Classical.choose_spec (existsUnique_whittaker_value N x).exists) (hψ x)
  change Continuous (fun x => Classical.choose (existsUnique_whittaker_value N x).exists *
    (∫ a, whittakerEntranceIntegrand N τ x a).re)
  simp only [hchoice]
  apply hψc.mul (Complex.continuous_re.comp ?_)
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let B := fun a => (ψ x₀ + 1) *
    (Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) * ‖sklyaninDensity N a‖)
  apply continuousAt_of_dominated (bound := B)
  · exact Eventually.of_forall fun x => (h x).aestronglyMeasurable
  · have hnear : ∀ᶠ x : TodaState N in 𝓝 x₀, ψ x < ψ x₀ + 1 :=
      hψc.continuousAt.eventually (gt_mem_nhds (lt_add_one (ψ x₀)))
    filter_upwards [hnear] with x hx
    apply ae_of_all
    intro a
    -- The Givental integral is bounded by the Whittaker value on this same fiber.
    have hbound : ‖∫ z, whittakerFourierIntegrand N x a z‖ ≤ ψ x := by
      rw [(hψ x).2.2]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ (norm_whittakerFourierIntegrand N x a)))
    simp only [whittakerEntranceIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, mul_assoc, B]
    exact mul_le_mul_of_nonneg_right (hbound.trans hx.le) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  · exact (integrable_whittaker_spectral_weight N τ).const_mul _
  · exact ae_of_all _ fun a =>
      (((continuous_givental_integral N a).mul continuous_const).mul continuous_const).continuousAt

/-- O'Connell's `theta` uses the opposite sign in the Givental parameter
from BCF `WMdef`. Reflection of real spectral coordinates gives the same
absolutely integrable entrance integral. This standalone comparison records
the source conventions for the real-part density formula. -/
theorem whittakerEntranceIntegral_neg_parameter (N : ℕ) (τ : PositiveTime) (x : TodaState N) :
    let f := fun a =>
      have _h := integrable_whittaker_fourier N x (-a)
      (∫ z, whittakerFourierIntegrand N x (-a) z) *
        (Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) : ℂ) * sklyaninDensity N a
    Integrable f ∧ Integrable (whittakerEntranceIntegrand N τ x) ∧
      (∫ a, f a) = ∫ a, whittakerEntranceIntegrand N τ x a := by
  intro f
  have heq : f = whittakerEntranceIntegrand N τ x ∘ Neg.neg := by
    funext a
    simp only [f, Function.comp_apply, whittakerEntranceIntegrand, Pi.neg_apply, neg_sq,
      sklyaninDensity_neg]
  have hm := Measure.measurePreserving_neg (volume : Measure (TodaState N))
  have h := integrable_whittaker_entrance N τ x
  rw [heq]
  exact ⟨hm.integrable_comp_of_integrable h, h, hm.integral_comp measurableEmbedding_neg _⟩

/-- The conjugate Gamma pairs in O'Connell `sklyanin` give a real
nonnegative spectral density. -/
theorem sklyaninDensity_real_nonneg (N : ℕ) (a : TodaState N) :
    sklyaninDensity N a = (sklyaninDensity N a).re ∧ 0 ≤ (sklyaninDensity N a).re := by
  rw [PathLaws.Whittaker.sklyanin_density_pair, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (PathLaws.Whittaker.rho_nonneg_slice a) (by positivity)⟩


/-- The Gaussian-damped O'Connell `theta` integrals with a finite Weyl start
converge against compactly supported tests to BCF `WMdef`. The inverse
spectral parameter has been reflected using `sklyaninDensity_neg`. -/
theorem finiteStart_spectral_integrals_tendsto (N : ℕ) (τ : PositiveTime)
    (g : TodaState N → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    let h := integrable_whittaker_entrance N τ
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let J := fun (y a : TodaState N) =>
      have _h := integrable_whittaker_fourier N y a
      ∫ z, whittakerFourierIntegrand N y a z
    let F := fun (n : ℕ) (y a : TodaState N) =>
      (J (entranceRow N (n : ℝ)) (-a) / (ψ (entranceRow N (n : ℝ)) : ℂ)) *
        whittakerEntranceIntegrand N τ y a
    let G := fun n y => g y * (ψ y * (∫ a, F n y a).re)
    let H := fun y => g y * whittakerEntranceDensity N τ h y
    (∀ n y, Integrable (F n y)) ∧ (∀ n, Integrable (G n)) ∧ Integrable H ∧
      (∀ y, Tendsto (fun n => (∫ a, F n y a)) atTop
        (𝓝 (∫ a, whittakerEntranceIntegrand N τ y a))) ∧
      Tendsto (fun n => ∫ y, G n y) atTop (𝓝 (∫ y, H y)) := by
  intro h ψ J F G H
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuous_whittaker_values N
  have hψ (y : TodaState N) : whittaker_value N y (ψ y) :=
    Classical.choose_spec (existsUnique_whittaker_value N y).exists
  have hψc : Continuous ψ := by
    have he : ψ = Ψ := funext fun y => (existsUnique_whittaker_value N y).unique (hψ y) (hΨ y)
    rw [he]
    exact hΨc
  have hψpos (y : TodaState N) : 0 < ψ y := (hψ y).2.1
  have hJ (y a : TodaState N) : ‖J y a‖ ≤ ψ y := by
    rw [(hψ y).2.2]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ (norm_whittakerFourierIntegrand N y a)))
  have hJm : StronglyMeasurable (fun p : TodaState N × TodaState N => J p.1 p.2) := by
    have hc : Continuous (fun p : (TodaState N × TodaState N) × TriangleCoordinates N =>
        whittakerFourierIntegrand N p.1.1 p.1.2 p.2) :=
      (continuous_whittakerFourierIntegrand N).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact hc.stronglyMeasurable.integral_prod_right'
  let R := fun (n : ℕ) (a : TodaState N) =>
    J (entranceRow N (n : ℝ)) (-a) / (ψ (entranceRow N (n : ℝ)) : ℂ)
  have hRm (n : ℕ) : Measurable (R n) :=
    (hJm.measurable.comp (measurable_const.prodMk measurable_neg)).div measurable_const
  have hRl (a : TodaState N) : Tendsto (fun n => R n a) atTop (𝓝 1) :=
    (tendsto_entrance_whittaker_ratio N (-a)).2
  have hR (n : ℕ) (a : TodaState N) : ‖R n a‖ ≤ 1 := by
    change ‖J (entranceRow N (n : ℝ)) (-a) / (ψ (entranceRow N (n : ℝ)) : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hψpos _).le]
    exact (div_le_one (hψpos _)).mpr (hJ _ _)
  let m := fun a : TodaState N => Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) * ‖sklyaninDensity N a‖
  have hm : Integrable m := integrable_whittaker_spectral_weight N τ
  have hm₀ (a : TodaState N) : 0 ≤ m a := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hFm (n : ℕ) : StronglyMeasurable (fun p : TodaState N × TodaState N => F n p.1 p.2) := by
    have hW : Continuous (fun a : TodaState N =>
        (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ)) := by fun_prop
    exact (((hRm n).comp measurable_snd).mul ((hJm.measurable.mul
      (hW.measurable.comp measurable_snd)).mul
      ((continuous_sklyaninDensity N).measurable.comp measurable_snd))).stronglyMeasurable
  have hF (n : ℕ) (y a : TodaState N) : ‖F n y a‖ ≤ ψ y * m a := by
    change ‖R n a * whittakerEntranceIntegrand N τ y a‖ ≤ _
    rw [norm_mul, whittakerEntranceIntegrand]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (hm₀ a)) (hR n a)).trans
      (mul_le_mul_of_nonneg_right (hJ y a) (hm₀ a))
  have hFi (n : ℕ) (y : TodaState N) : Integrable (F n y) :=
    (hm.const_mul (ψ y)).mono' ((hFm n).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hF n y))
  -- First take the limit in the spectral integral. Its majorant is independent of the start.
  have hlim (y : TodaState N) : Tendsto (fun n => ∫ a, F n y a) atTop
      (𝓝 (∫ a, whittakerEntranceIntegrand N τ y a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ψ y * m a)
    · exact Eventually.of_forall fun n => (hFi n y).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ (hF n y)
    · exact hm.const_mul _
    · apply ae_of_all
      intro a
      simpa only [one_mul] using (hRl a).mul
        (tendsto_const_nhds (x := whittakerEntranceIntegrand N τ y a))
  have hGm (n : ℕ) : StronglyMeasurable (G n) :=
    hg.stronglyMeasurable.mul (hψc.stronglyMeasurable.mul
      (Complex.continuous_re.comp_stronglyMeasurable ((hFm n).integral_prod_right')))
  let B := fun y => ‖g y‖ * (ψ y * (ψ y * (∫ a, m a)))
  have hBi : Integrable B :=
    (hg.norm.mul (hψc.mul (hψc.mul continuous_const))).integrable_of_hasCompactSupport
      hgc.norm.mul_right
  have hB (n : ℕ) (y : TodaState N) : ‖G n y‖ ≤ B y := by
    change ‖g y * (ψ y * (∫ a, F n y a).re)‖ ≤ _
    simp only [norm_mul, Real.norm_of_nonneg (hψpos y).le, B]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (g y))
    apply mul_le_mul_of_nonneg_left _ (hψpos y).le
    exact ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hm.const_mul _)
        (ae_of_all _ (hF n y))).trans_eq (integral_const_mul _ _))
  refine ⟨hFi, fun n => hBi.mono' (hGm n).aestronglyMeasurable (ae_of_all _ (hB n)), ?_, hlim, ?_⟩
  · exact (hg.mul (continuous_whittakerEntranceDensity N τ h)).integrable_of_hasCompactSupport hgc.mul_right
  -- Then take the limit in the spatial integral. The compact test absorbs both Whittaker factors.
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall fun n => (hGm n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ (hB n)
  · exact hBi
  · apply ae_of_all
    intro y
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
      (hlim y)))


/-- Reversing the imaginary parameter in O'Connell `if` gives the complex
conjugate kernel used in the inversion accompanying `u`. -/
theorem whittaker_fourier_neg_parameter (N : ℕ) (y a : TodaState N) :
    Integrable (whittakerFourierIntegrand N y a) ∧
      Integrable (whittakerFourierIntegrand N y (-a)) ∧
      (∫ z, whittakerFourierIntegrand N y (-a) z) =
        star (∫ z, whittakerFourierIntegrand N y a z) := by
  refine ⟨integrable_whittaker_fourier N y a, integrable_whittaker_fourier N y (-a), ?_⟩
  exact PathLaws.Whittaker.givental_neg N y a

open scoped CompactlySupported in
/-- A continuous density is determined by its compactly supported tests,
as in the weak form of the Whittaker completeness relation in
Borodin–Corwin `orthcom`. If these tests represent a probability measure,
the density is nonnegative everywhere and integrable. -/
theorem continuous_density_of_compact_tests {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν v : Measure E) [IsProbabilityMeasure ν] [IsLocallyFiniteMeasure v]
    [Measure.IsOpenPosMeasure v] (ρ : E → ℝ) (hρ : Continuous ρ)
    (hTest : ∀ g : C_c(E, ℝ),
      have _hg : Integrable g ν := g.integrable
      have _hρg : Integrable (fun y => g y * ρ y) v :=
        (g.continuous.mul hρ).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
      (∫ y, g y ∂ν) = ∫ y, g y * ρ y ∂v) :
    (∀ y, 0 ≤ ρ y) ∧ Integrable ρ v ∧
      ν = v.withDensity (fun y => ENNReal.ofReal (ρ y)) := by
  -- A negative value would give a negative integral against a nonnegative bump.
  have hn (x : E) : 0 ≤ ρ x := by
    by_contra! hx
    have hs : IsOpen {y : E | ρ y < 0} := isOpen_lt hρ continuous_const
    obtain ⟨g, hg, hgc, hgs, hgn⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (K := {x}) isCompact_singleton hs (singleton_subset_iff.mpr hx)
    let f : C_c(E, ℝ) := ⟨g, hgc⟩
    have hf0 (y : E) : 0 ≤ f y := (hgn y).1
    let F := fun y => -(f y * ρ y)
    have hFc : Continuous F := (f.continuous.mul hρ).neg
    have hFi : Integrable F v :=
      ((f.continuous.mul hρ).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right).neg
    have hFn : 0 ≤ F := by
      intro y
      by_cases hy : y ∈ tsupport g
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hf0 y) (hgs hy).le)
      · change -(g y * ρ y) ≥ 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, neg_zero]
    have hFx : F x ≠ 0 := by
      change -(g x * ρ x) ≠ 0
      rw [show g x = 1 from hg (mem_singleton x), one_mul, neg_ne_zero]
      exact hx.ne
    have hI := integral_pos_of_integrable_nonneg_nonzero hFc hFi hFn hFx
    change 0 < ∫ y, -(f y * ρ y) ∂v at hI
    rw [integral_neg, ← hTest f] at hI
    exact (not_lt_of_ge (neg_nonpos.mpr (integral_nonneg hf0))) hI
  let Q := v.withDensity (fun y => ENNReal.ofReal (ρ y))
  let : IsLocallyFiniteMeasure Q := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  -- Continuous compactly supported tests identify the two regular measures.
  have hQ : ν = Q := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [hTest f]
    unfold Q
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm]
  -- Equality transports unit mass to the nonnegative density.
  have hmass : (∫⁻ y, ENNReal.ofReal (ρ y) ∂v) = 1 := by
    have hs := congrArg (fun m : Measure E => m univ) hQ
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hs
    exact hs.symm
  have hi := integrable_toReal_of_lintegral_ne_top hρ.measurable.ennreal_ofReal.aemeasurable
    (by rw [hmass]; exact ENNReal.one_ne_top)
  exact ⟨hn, hi.congr (ae_of_all _ fun y => ENNReal.toReal_ofReal (hn y)), hQ⟩


/-- Absolute convergence permits the test pairing of O'Connell `theta` to be
written in spectral coordinates. A measurable multiplier of modulus at most one,
such as a finite-start Whittaker ratio, preserves the same Gaussian bound. -/
theorem whittaker_entrance_test_fubini (N : ℕ) (τ : PositiveTime)
    (g : TodaState N → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (b : TodaState N → ℂ) (hb : Measurable b) (hbn : ∀ a, ‖b a‖ ≤ 1) :
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let J := fun (y a : TodaState N) =>
      have _h := integrable_whittaker_fourier N y a
      ∫ z, whittakerFourierIntegrand N y a z
    let U := fun y => g y * ψ y
    let K := fun y a => b a * whittakerEntranceIntegrand N τ y a
    let r := fun y => U y * (∫ a, K y a).re
    let q := fun a =>
      (b a * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ) * sklyaninDensity N a) *
        (∫ y, (U y : ℂ) * J y a)
    MemLp U 2 volume ∧ (∀ y, Integrable (K y)) ∧
      (∀ a, Integrable (fun y => (U y : ℂ) * J y a)) ∧
      Integrable r ∧ Integrable q ∧ (∫ y, r y) = (∫ a, q a).re := by
  intro ψ J U K r q
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuous_whittaker_values N
  have hψ (y : TodaState N) : whittaker_value N y (ψ y) :=
    Classical.choose_spec (existsUnique_whittaker_value N y).exists
  have hψc : Continuous ψ := by
    have he : ψ = Ψ := funext fun y => (existsUnique_whittaker_value N y).unique (hψ y) (hΨ y)
    rw [he]
    exact hΨc
  have hψ₀ (y : TodaState N) : 0 ≤ ψ y := (hψ y).2.1.le
  have hJ (y a : TodaState N) : ‖J y a‖ ≤ ψ y := by
    rw [(hψ y).2.2]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ (norm_whittakerFourierIntegrand N y a)))
  have hJm : StronglyMeasurable (fun p : TodaState N × TodaState N => J p.1 p.2) := by
    have hc : Continuous (fun p : (TodaState N × TodaState N) × TriangleCoordinates N =>
        whittakerFourierIntegrand N p.1.1 p.1.2 p.2) :=
      (continuous_whittakerFourierIntegrand N).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact hc.stronglyMeasurable.integral_prod_right'
  let W := fun a : TodaState N => Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2)
  let m := fun a => W a * ‖sklyaninDensity N a‖
  have hm : Integrable m := integrable_whittaker_spectral_weight N τ
  have hm₀ (a : TodaState N) : 0 ≤ m a := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hW : Continuous W := by dsimp only [W]; fun_prop
  have hKm : StronglyMeasurable (Function.uncurry K) :=
    ((hb.comp measurable_snd).mul ((hJm.measurable.mul
      ((Complex.continuous_ofReal.comp hW).measurable.comp measurable_snd)).mul
      ((continuous_sklyaninDensity N).measurable.comp measurable_snd))).stronglyMeasurable
  have hKb (y a : TodaState N) : ‖K y a‖ ≤ ψ y * m a := by
    change ‖b a * whittakerEntranceIntegrand N τ y a‖ ≤ _
    rw [norm_mul, whittakerEntranceIntegrand]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (hm₀ a)) (hbn a)).trans
      (mul_le_mul_of_nonneg_right (hJ y a) (hm₀ a))
  have hKi (y : TodaState N) : Integrable (K y) :=
    (hm.const_mul (ψ y)).mono' ((hKm.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ (hKb y))
  have hU : Continuous U := hg.mul hψc
  have hUc : HasCompactSupport U := hgc.mul_right
  have hU₂ : MemLp U 2 volume := (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).2
    ((hU.mul hU).integrable_of_hasCompactSupport hUc.mul_right |>.congr
      (ae_of_all _ fun y => (pow_two (U y)).symm))
  have hJi (a : TodaState N) : Integrable (fun y => (U y : ℂ) * J y a) :=
    PathLaws.Whittaker.integrable_givental_compact_input N U hUc hU₂ a
  -- The Gaussian bound in the spectral variable and the compact spatial test
  -- give an integrable product majorant.
  let V := fun (y a : TodaState N) => (U y : ℂ) * K y a
  have hB : Integrable (fun y => ‖U y‖ * ψ y) :=
    (hU.norm.mul hψc).integrable_of_hasCompactSupport hUc.norm.mul_right
  have hV : Integrable (Function.uncurry V)
      ((volume : Measure (TodaState N)).prod volume) := by
    apply (hB.mul_prod hm).mono'
    · have hUm : Measurable (fun p : TodaState N × TodaState N => (U p.1 : ℂ)) :=
        (Complex.continuous_ofReal.comp hU).measurable.comp measurable_fst
      exact (hUm.mul hKm.measurable).aestronglyMeasurable
    · apply ae_of_all
      intro p
      change ‖(U p.1 : ℂ) * K p.1 p.2‖ ≤ (‖U p.1‖ * ψ p.1) * m p.2
      rw [norm_mul, Complex.norm_real, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hKb _ _) (norm_nonneg _)
  -- Evaluate the two iterated integrals in their respective orders.
  have hr (y : TodaState N) : (∫ a, V y a).re = r y := by
    change (∫ a, (U y : ℂ) * K y a).re = _
    simp only [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, r]
  have hq (a : TodaState N) : (∫ y, V y a) = q a := by
    have he (y : TodaState N) : V y a =
        (b a * (W a : ℂ) * sklyaninDensity N a) * ((U y : ℂ) * J y a) := by
      change (U y : ℂ) * (b a * whittakerEntranceIntegrand N τ y a) = _
      unfold whittakerEntranceIntegrand
      change _ * (_ * (J y a * (W a : ℂ) * sklyaninDensity N a)) = _
      ring
    simp_rw [he, integral_const_mul]
    rfl
  refine ⟨hU₂, hKi, hJi, hV.integral_prod_left.re.congr (ae_of_all _ hr),
    hV.integral_prod_right.congr (ae_of_all _ hq), ?_⟩
  calc
    _ = ∫ y, (∫ a, V y a).re := integral_congr_ae (ae_of_all _ fun y => (hr y).symm)
    _ = (∫ y, ∫ a, V y a).re := integral_re hV.integral_prod_left
    _ = (∫ a, ∫ y, V y a).re := congrArg Complex.re (integral_integral_swap hV)
    _ = _ := congrArg Complex.re (integral_congr_ae (ae_of_all _ hq))


/-- This compact-test calculation fills in a detail omitted in O'Connell
`gmy`(4). Fubini and spectral reflection put the finite-start integral in
the conjugated pairing form used by the forward isometry of `u`. -/
theorem finiteStart_spectral_test_pairing (N : ℕ) (τ : PositiveTime) (x : TodaState N)
    (g : TodaState N → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let J := fun (y a : TodaState N) =>
      have _h := integrable_whittaker_fourier N y a
      ∫ z, whittakerFourierIntegrand N y a z
    let U := fun y => g y * ψ y
    let R := fun a => J x a / (ψ x : ℂ)
    let K := fun y a => R (-a) * whittakerEntranceIntegrand N τ y a
    let r := fun y => U y * (∫ a, K y a).re
    let q := fun a =>
      (R a * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ)) *
        starRingEnd ℂ (∫ y, (U y : ℂ) * J y a) * sklyaninDensity N a
    MemLp U 2 volume ∧ (∀ y, Integrable (K y)) ∧
      (∀ a, Integrable (fun y => (U y : ℂ) * J y a)) ∧
      Integrable r ∧ Integrable q ∧ (∫ y, r y) = (∫ a, q a).re := by
  intro ψ J U R K r q
  have hψ : whittaker_value N x (ψ x) :=
    Classical.choose_spec (existsUnique_whittaker_value N x).exists
  have hRm : Measurable (fun a => R (-a)) := by
    have hc : Continuous (fun p : TodaState N × TriangleCoordinates N =>
        whittakerFourierIntegrand N x (-p.1) p.2) :=
      (continuous_whittakerFourierIntegrand N).comp
        (continuous_const.prodMk (continuous_fst.neg.prodMk continuous_snd))
    exact hc.stronglyMeasurable.integral_prod_right'.measurable.div measurable_const
  have hR (a : TodaState N) : ‖R (-a)‖ ≤ 1 := by
    have hJ : ‖J x (-a)‖ ≤ ψ x := by
      rw [hψ.2.2]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ (norm_whittakerFourierIntegrand N x (-a))))
    change ‖J x (-a) / (ψ x : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hψ.2.1.le]
    exact (div_le_one hψ.2.1).mpr hJ
  obtain ⟨hU, hK, hJ, hr, hi, hpair⟩ :=
    whittaker_entrance_test_fubini N τ g hg hgc (fun a => R (-a)) hRm hR
  let Q := fun a => (R (-a) * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ) *
    sklyaninDensity N a) * (∫ y, (U y : ℂ) * J y a)
  change Integrable Q at hi
  change (∫ y, r y) = (∫ a, Q a).re at hpair
  have hQ : Q ∘ Neg.neg = q := by
    funext a
    have hconj : (∫ y, (U y : ℂ) * J y (-a)) =
        starRingEnd ℂ (∫ y, (U y : ℂ) * J y a) := by
      rw [← integral_conj]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change (U y : ℂ) * J y (-a) = starRingEnd ℂ ((U y : ℂ) * J y a)
      rw [map_mul, Complex.conj_ofReal]
      exact congrArg ((U y : ℂ) * ·) (whittaker_fourier_neg_parameter N y a).2.2
    simp only [Function.comp_apply, Q, q, neg_neg, Pi.neg_apply, neg_sq, sklyaninDensity_neg]
    rw [hconj, mul_right_comm]
  have hm := Measure.measurePreserving_neg (volume : Measure (TodaState N))
  have hqI : Integrable q := hQ ▸ hm.integrable_comp_of_integrable hi
  have hq : (∫ a, q a) = ∫ a, Q a := hQ ▸ hm.integral_comp measurableEmbedding_neg Q
  exact ⟨hU, hK, hJ, hr, hqI, hpair.trans (congrArg Complex.re hq.symm)⟩

end
