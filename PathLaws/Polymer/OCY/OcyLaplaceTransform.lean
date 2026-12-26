module

public import PathLaws.LastPassage.BrownianMelonLaw
public import PathLaws.Polymer.OCY.Ensemble
public import PathLaws.Polymer.OCY.OcyLaplaceTransformAux
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import PathLaws.Whittaker.GammaRatio
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! The Brownian expectation and fixed classical contour in the finite-rank OCY Laplace transform. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

/-- BCF `Neilpolyproof`, Step 1, with the Brownian readout of `remsym`.
The transform is supplied by `existsUnique_ocy_transform_provider`.
The parallel inputs are `ocy_zero_drift_spectral_law` from
`KM-PROVE-GT-OCY-SPECTRAL-LAW` and `tendsto_q_whittaker_laplace` from
`KM-PROVE-GT-Q-WHITTAKER-LIMIT`. -/
theorem tendsto_q_whittaker_laplace_ocy (N : ℕ) (τ u : PositiveTime)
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
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ))) :
    let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
    let f := fun B => Real.exp (-u.1 * ocyPartition N τ B)
    let ζ := fun ε : PositiveTime =>
      (⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
        (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩ : Iio (0 : ℝ))
    (∀ ε, Integrable (qLaplaceTest N (qWhittakerQ ε) (ζ ε))
      (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
    Integrable f P ∧
    Tendsto (fun ε : PositiveTime => Complex.ofReal
      (∫ lam, qLaplaceTest N (qWhittakerQ ε) (ζ ε) lam
        ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (Complex.ofReal (∫ B, f B ∂P))) := by
  intro P f ζ
  -- The geometric transform gives the reflected time marginal.
  obtain ⟨T, hT, _⟩ := existsUnique_ocy_transform_provider N
  obtain ⟨h, _, _, _, hreadout, hmap, hpartition⟩ :=
    h_ocy_zero_drift_spectral_law N τ ⟨T, hT⟩
  obtain ⟨_, hq, hg, hlim⟩ := h_tendsto_q_whittaker_laplace N τ u
  let readout := fun (B : InputPaths N) j => T (fun i => -B i) j τ
  let g := fun x : TodaState N => Real.exp (-u.1 * Real.exp (-x (Fin.last N)))
  let μ := (volume : Measure (TodaState N)).withDensity
    (fun x => ENNReal.ofReal (whittakerEntranceDensity N τ h x))
  -- The density guards are proofs of the same proposition, so the image law is
  -- the same measure as the Whittaker limit.
  change AEMeasurable readout P at hreadout
  change P.map readout = μ at hmap
  change Integrable g μ at hg
  rw [← hmap] at hg
  -- Transfer the integrable readout and identify the Brownian Laplace test.
  have heq : g ∘ readout =ᵐ[P] f := by
    filter_upwards [hpartition] with B hB
    change Real.exp (-u.1 * Real.exp (-readout B (Fin.last N))) =
      Real.exp (-u.1 * ocyPartition N τ B)
    rw [hB]
  have htest : Integrable f P := (hg.comp_aemeasurable hreadout).congr heq
  have hexpect : (∫ x, g x ∂μ) = ∫ B, f B ∂P := by
    rw [← hmap, integral_map hreadout hg.aestronglyMeasurable]
    exact integral_congr_ae heq
  -- Carry the q-Laplace convergence into the complex Fredholm normalization.
  change Tendsto _ _ (𝓝 (∫ x, g x ∂μ)) at hlim
  rw [hexpect] at hlim
  exact ⟨hq, htest, (Complex.continuous_ofReal.tendsto _).comp hlim⟩

private theorem norm_sin_sq_eq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  simp only [← pow_two]
  rw [mul_pow, mul_pow, Real.cosh_sq]
  nlinarith only [Real.sin_sq_add_cos_sq z.re,
    congrArg (fun x : ℝ => x * Real.sinh z.im ^ 2) (Real.sin_sq_add_cos_sq z.re)]

private theorem norm_sinh_im_le_norm_sin (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have hs : 0 ≤ Real.sinh |z.im| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
  rw [← sq_le_sq₀ hs (norm_nonneg _), norm_sin_sq_eq]
  have he : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
  rw [he]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, norm_sin_sq_eq]
  have hs := Real.sin_sq_le_one z.re
  have he : Real.sinh z.im ^ 2 = Real.sinh |z.im| ^ 2 := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
  rw [he]
  refine (add_le_add_left hs _).trans ?_
  rw [← Real.cosh_sq']
  apply pow_le_pow_left₀ (Real.cosh_pos _).le _ 2
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (show -|z.im| ≤ |z.im| by linarith [abs_nonneg z.im])]

/-- The Gamma product in BCF `kvvprime` and `445` has an exponential
bound with explicit dependence on the Mellin–Barnes detour height. -/
theorem norm_bcf_mellin_gamma_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ C = max (2 * Real.pi / (1 - Real.exp (-2 * (Real.pi * δ))))
      (Real.pi * Real.exp (Real.pi * δ)) ∧ ∀ s : ℂ, δ ≤ |s.im| ∨ s.re = 1 / 2 →
      ‖Complex.Gamma (-s) * Complex.Gamma (1 + s)‖ ≤
        C * Real.exp (-Real.pi * |s.im|) := by
  let a := Real.pi * δ
  let A := 1 - Real.exp (-2 * a)
  have ha : 0 < a := mul_pos Real.pi_pos hδ
  have hA : 0 < A := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ha]))
  refine ⟨max (2 * Real.pi / A) (Real.pi * Real.exp a), by
    positivity, rfl, fun s hs => ?_⟩
  rw [show (1 : ℂ) + s = 1 - -s by ring, Complex.Gamma_mul_Gamma_one_sub,
    mul_neg, Complex.sin_neg, norm_div, norm_neg, Complex.norm_of_nonneg Real.pi_pos.le]
  have hproj : ((Real.pi : ℂ) * s).im = Real.pi * s.im := by
    simp [Complex.mul_im]
  have hsinh := norm_sinh_im_le_norm_sin ((Real.pi : ℂ) * s)
  rw [hproj, abs_mul, abs_of_pos Real.pi_pos] at hsinh
  let y := Real.pi * |s.im|
  change Real.sinh y ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ at hsinh
  rw [show -Real.pi * |s.im| = -y by dsimp only [y]; ring]
  by_cases hy : a ≤ y
  · have he : Real.exp (-2 * y) ≤ Real.exp (-2 * a) :=
      Real.exp_le_exp.mpr (by linarith only [hy])
    have hsin : A * Real.exp y / 2 ≤ Real.sinh y := by
      rw [Real.sinh_eq, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      have hprod := mul_le_mul_of_nonneg_right he (Real.exp_pos y).le
      rw [← Real.exp_add, show -2 * y + y = -y by ring] at hprod
      dsimp only [A]
      nlinarith only [hprod]
    calc
      _ ≤ Real.pi / (A * Real.exp y / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (hsin.trans hsinh)
      _ = (2 * Real.pi / A) * Real.exp (-y) := by
        rw [Real.exp_neg]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hreal : s.re = 1 / 2 := hs.resolve_left fun h =>
      hy (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
    have hsin : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), norm_sin_sq_eq]
      have hpr : ((Real.pi : ℂ) * s).re = Real.pi / 2 := by
        simp [Complex.mul_re, hreal, div_eq_mul_inv]
      rw [hpr, Real.sin_pi_div_two, one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc
      _ ≤ Real.pi := (div_le_iff₀ (zero_lt_one.trans_le hsin)).2
        (le_mul_of_one_le_right Real.pi_pos.le hsin)
      _ ≤ (Real.pi * Real.exp a) * Real.exp (-y) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [hy]))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem norm_gamma_le_real_gamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  have h := PathLaws.Whittaker.gamma_norm_real_shift z.re z.im hz
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hz)] at h
  have he : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm, Complex.re_add_im]
  rwa [he] at h

private theorem norm_bcf_inv_gamma_vertical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = 2 →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  let f := fun y : ℝ => (Complex.Gamma (2 + (y : ℂ) * Complex.I))⁻¹
  have hf : Continuous f := Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max (M + 1) (1 + Real.pi⁻¹), by positivity, fun z hz => ?_⟩
  by_cases hy : |z.im| ≤ 1
  · have he : f z.im = (Complex.Gamma z)⁻¹ := by
      dsimp only [f]
      rw [← Complex.re_add_im z, hz]
      norm_num
    rw [← he]
    have hmax : M ≤ max (M + 1) (1 + Real.pi⁻¹) :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact (hM _ (abs_le.mp hy)).trans (hmax.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
  -- Reflection at z − 1 followed by the two Gamma recurrences.
  let w := z - 1
  have hwr : w.re = 1 := by norm_num [w, hz]
  have hwi : w.im = z.im := by simp [w]
  have h1wi : (1 - w).im = -z.im := by simp [hwi]
  have hγ : ‖Complex.Gamma (2 - w)‖ ≤ 1 := by
    have hr : (2 - w).re = 1 := by norm_num [hwr]
    have h := norm_gamma_le_real_gamma (z := 2 - w) (by rw [hr]; norm_num)
    rwa [hr, Real.Gamma_one] at h
  have hww : w ≠ 0 := by
    intro h
    simp [h] at hwr
  have h1w : 1 - w ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at h1wi
    have : z.im = 0 := by linarith
    simp [this] at hy
  have hsin : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
    have hs := norm_sinh_im_le_norm_sin ((Real.pi : ℂ) * w)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hwi, abs_mul, abs_of_pos Real.pi_pos] at hs
    exact norm_pos_iff.mp ((Real.sinh_pos_iff.mpr (show
      0 < Real.pi * |z.im| from mul_pos Real.pi_pos (zero_lt_one.trans (lt_of_not_ge hy)))).trans_le hs)
  have hrec : (Complex.Gamma z)⁻¹ =
      Complex.Gamma (2 - w) * Complex.sin ((Real.pi : ℂ) * w) /
        ((Real.pi : ℂ) * w * (1 - w)) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub w
    have hg : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hwr]; norm_num)
    rw [show z = w + 1 by dsimp [w]; ring, Complex.Gamma_add_one _ hww,
      show (2 : ℂ) - w = (1 - w) + 1 by ring, Complex.Gamma_add_one _ h1w]
    field_simp [hg, hww, h1w, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hrefl := (div_eq_iff hsin).mp hr.symm
    rw [mul_comm (Real.pi : ℂ) w] at hrefl
    linear_combination hrefl
  have hw : 1 ≤ ‖w‖ := by simpa only [hwr] using Complex.re_le_norm w
  have hwb : 1 ≤ ‖1 - w‖ := by
    have h := Complex.abs_im_le_norm (1 - w)
    rw [h1wi, abs_neg] at h
    exact (le_of_not_ge hy).trans h
  have hs := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * w)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hwi,
    abs_mul, abs_of_pos Real.pi_pos] at hs
  rw [hrec, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
  have hd : Real.pi ≤ Real.pi * ‖w‖ * ‖1 - w‖ :=
    (le_mul_of_one_le_right Real.pi_pos.le hw).trans
      (le_mul_of_one_le_right (by positivity) hwb)
  calc
    _ ≤ Real.exp (Real.pi * |z.im|) / Real.pi := by
      apply div_le_div₀ (by positivity) ?_ Real.pi_pos hd
      exact (mul_le_mul hγ hs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _)

private theorem bcf_ocy_integrand_norm_le (N : ℕ) (τ u : PositiveTime) (r r' t : ℝ) :
    let k := Real.tan (Real.pi / 8)
    let v := bcfOcyContour r
    let s := mellinBarnesLine (2 - v.1.re) (k / 4) t
    let D := ‖v.2‖ * (4 * (1 + 1 / k)) * ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖⁻¹
    ‖bcfOcyIntegrand N τ u r r' t‖ ≤ D * (‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ *
        (‖Complex.Gamma v.1‖ * ‖(Complex.Gamma (v.1 + s.1))⁻¹‖) ^ (N + 1) *
        Real.exp (Real.log u.1 * s.1.re +
          τ.1 * (v.1 * s.1 + s.1 ^ 2 / 2).re) * ‖s.2‖) := by
  intro k v s D
  let v' := bcfOcyContour r'
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have hc := bcf_ocy_classical_contour_denominator_bound r r' t
  change 1 / (4 * (1 + 1 / k)) ≤ ‖v.1 + s.1 - v'.1‖ at hc
  have hd : ‖v.1 + s.1 - v'.1‖⁻¹ ≤ 4 * (1 + 1 / k) := by
    have hcpos : 0 < 1 / (4 * (1 + 1 / k)) := by positivity
    simpa only [one_div, inv_inv] using (inv_le_inv₀ (hcpos.trans_le hc) hcpos).mpr hc
  let E := Real.exp (Real.log u.1 * s.1.re + τ.1 * (v.1 * s.1 + s.1 ^ 2 / 2).re)
  have hE : ‖Complex.exp ((Real.log u.1 : ℂ) * s.1 +
      (τ.1 : ℂ) * (v.1 * s.1 + s.1 ^ 2 / 2))‖ = E := by
    simp only [E, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  let G := ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ *
    (‖Complex.Gamma v.1‖ * ‖(Complex.Gamma (v.1 + s.1))⁻¹‖) ^ (N + 1) * E * ‖s.2‖
  let c := ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖⁻¹
  have hf : ‖bcfOcyIntegrand N τ u r r' t‖ = ‖v.2‖ * ‖v.1 + s.1 - v'.1‖⁻¹ * c * G := by
    change ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1) *
      (Complex.Gamma v.1 / Complex.Gamma (s.1 + v.1)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * s.1 +
        (τ.1 : ℂ) * (v.1 * s.1 + s.1 ^ 2 / 2)) /
      (v.1 + s.1 - v'.1) * s.2 * v.2 / (2 * Real.pi * Complex.I) ^ 2‖ = _
    rw [add_comm s.1 v.1]
    simp only [G, c, norm_div, norm_mul, norm_pow, norm_inv, hE]
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [hf]
  change _ ≤ ‖v.2‖ * (4 * (1 + 1 / k)) * c * G
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (by positivity)) (by positivity)

private theorem measurable_bcf_ocy_entry (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    Measurable (bcfOcyIntegrand N τ u r r') := by
  have hpair : Measurable (fun t : ℝ => ((r, r'), t)) := measurable_const.prodMk measurable_id
  have hcomp := (measurable_bcf_ocy_integrand N τ u).comp hpair
  exact hcomp

private theorem bcf_ocy_integrableOn_detour (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    IntegrableOn (bcfOcyIntegrand N τ u r r') (Ico 0 3) := by
  let φ := Real.pi / 8
  let k := Real.tan φ
  let δ := k / 4
  let v := bcfOcyContour r
  let R := 2 - v.1.re
  let s := fun t => mellinBarnesLine R δ t
  let f := bcfOcyIntegrand N τ u r r'
  have hφ : 0 < φ ∧ φ < Real.pi / 2 := by dsimp [φ]; constructor <;> linarith [Real.pi_pos]
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hδ : 0 < δ := by positivity
  have hvre : v.1.re = 1 - Real.cos φ * |r| := by
    simp [v, bcfOcyContour, Complex.add_re, Complex.mul_re, φ]
  have hvim : v.1.im = Real.sin φ * r := by
    simp [v, bcfOcyContour, Complex.add_im, Complex.mul_im, φ]
  have hR : 1 / 2 ≤ R := by
    have h := mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩)
      (abs_nonneg r)
    dsimp only [R]
    linarith only [hvre, h]
  have hf : Measurable f := measurable_bcf_ocy_entry N τ u r r'
  obtain ⟨M, hM, _, hgamma⟩ := norm_bcf_mellin_gamma_le δ hδ
  let D := ‖v.2‖ * (4 * (1 + 1 / k)) * ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖⁻¹
  have hraw (t : ℝ) := bcf_ocy_integrand_norm_le N τ u r r' t
  have hgamma' (t : ℝ) (ht : δ ≤ |(s t).1.im| ∨ (s t).1.re = 1 / 2) :
      ‖Complex.Gamma (-(s t).1) * Complex.Gamma (1 + (s t).1)‖ ≤ M :=
    (hgamma _ ht).trans (mul_le_of_le_one_right hM.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _))))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (‖v.1‖ + R + δ)).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let A := Real.exp (|Real.log u.1| * R + 6 * τ.1)
  let E := D * (M * (‖Complex.Gamma v.1‖ * max C 0) ^ (N + 1) * A * (R + 2 * δ))
  -- The reciprocal Gamma is continuous even where Gamma has poles.
  have hconst : IntegrableOn (fun _ : ℝ => E) (Ico 0 3) :=
    integrableOn_const (by simp [Real.volume_Ico])
  apply hconst.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 3))]
    with t ht
  obtain ⟨⟨hx, hx', hy⟩, hsep, htan⟩ := bcf_ocy_detour_bounds hR hδ ht
  have hmem : v.1 + (s t).1 ∈ Metric.closedBall (0 : ℂ) (‖v.1‖ + R + δ) := by
    rw [Metric.mem_closedBall, dist_zero_right, add_assoc]
    apply (norm_add_le _ _).trans (add_le_add_right ?_ _)
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonneg (by linarith only [hx])]
    exact add_le_add hx' hy
  have hphase := bcf_ocy_detour_phase_bound r v.1 (s t).1 hvre hvim hx hx' hy
  have hexp : Real.exp (Real.log u.1 * (s t).1.re +
      τ.1 * (v.1 * (s t).1 + (s t).1 ^ 2 / 2).re) ≤ A := by
    apply Real.exp_le_exp.mpr
    have hlog := mul_le_mul (le_abs_self (Real.log u.1)) hx'
      (by linarith only [hx]) (abs_nonneg _)
    have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩
    have hh := mul_nonneg (mul_nonneg hc (abs_nonneg r)) (show 0 ≤ (s t).1.re by linarith)
    have hb : (v.1 * (s t).1 + (s t).1 ^ 2 / 2).re ≤ 6 := by linarith only [hphase, hh]
    have := mul_le_mul_of_nonneg_left hb τ.2.le
    linarith only [hlog, this]
  have hi := (hC _ hmem).trans (le_max_left C 0)
  have hg := hgamma' t hsep
  change ‖f t‖ ≤ E
  refine (hraw t).trans ?_
  dsimp only [E]
  gcongr

private theorem bcf_ocy_integrableOn_rays (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    IntegrableOn (bcfOcyIntegrand N τ u r r') (Iio 0) ∧
      IntegrableOn (bcfOcyIntegrand N τ u r r') (Ici 3) := by
  let φ := Real.pi / 8
  let k := Real.tan φ
  let δ := k / 4
  let v := bcfOcyContour r
  let R := 2 - v.1.re
  let s := fun t => mellinBarnesLine R δ t
  let f := bcfOcyIntegrand N τ u r r'
  have hφ : 0 < φ ∧ φ < Real.pi / 2 := by dsimp [φ]; constructor <;> linarith [Real.pi_pos]
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hδ : 0 < δ := by positivity
  have hvre : v.1.re = 1 - Real.cos φ * |r| := by
    simp [v, bcfOcyContour, Complex.add_re, Complex.mul_re, φ]
  have hvim : v.1.im = Real.sin φ * r := by
    simp [v, bcfOcyContour, Complex.add_im, Complex.mul_im, φ]
  have hf : Measurable f := measurable_bcf_ocy_entry N τ u r r'
  obtain ⟨M, hM, _, hgamma⟩ := norm_bcf_mellin_gamma_le δ hδ
  let D := ‖v.2‖ * (4 * (1 + 1 / k)) * ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖⁻¹
  have hraw (t : ℝ) := bcf_ocy_integrand_norm_le N τ u r r' t
  have hgamma' (t : ℝ) (ht : δ ≤ |(s t).1.im| ∨ (s t).1.re = 1 / 2) :
      ‖Complex.Gamma (-(s t).1) * Complex.Gamma (1 + (s t).1)‖ ≤ M :=
    (hgamma _ ht).trans (mul_le_of_le_one_right hM.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _))))
  obtain ⟨B, _, hinv⟩ := norm_bcf_inv_gamma_vertical_le
  -- The vertical rays have unit tangent and a shifted Gaussian majorant.
  let β := τ.1 / 2
  let a := (N + 1 : ℝ) * Real.pi
  let L := D * (M * (‖Complex.Gamma v.1‖ * B) ^ (N + 1) *
    Real.exp (Real.log u.1 * R + τ.1 * (7 / 2 - r ^ 2 / 8)))
  let g := fun y : ℝ => L * Real.exp (-β * y ^ 2 + a * |y|)
  have hg : Integrable g := by
    have h := (bcf_ocy_vertical_majorant β a (half_pos τ.2) (by positivity) 0).1.const_mul L
    simpa only [g, add_zero] using h
  have hray (t y : ℝ) (he : s t = ((R : ℂ) + (y : ℂ) * Complex.I, Complex.I))
      (hy : δ ≤ |y|) : ‖f t‖ ≤ g (y + v.1.im) := by
    have hsr : (s t).1.re = R := by rw [he]; simp [Complex.mul_re]
    have hsi : (s t).1.im = y := by rw [he]; simp [Complex.mul_im]
    have hsarg : (v.1 + (s t).1).re = 2 := by rw [Complex.add_re, hsr]; dsimp [R]; ring
    have hsheight : (v.1 + (s t).1).im = y + v.1.im := by rw [Complex.add_im, hsi, add_comm]
    have hinv' := hinv (v.1 + (s t).1) hsarg
    rw [hsheight] at hinv'
    have hphase := bcf_ocy_vertical_phase_bound r v.1 (s t).1 hvre hvim hsr
    rw [hsi] at hphase
    have hexp : Real.exp (Real.log u.1 * (s t).1.re +
        τ.1 * (v.1 * (s t).1 + (s t).1 ^ 2 / 2).re) ≤
        Real.exp (Real.log u.1 * R + τ.1 * (7 / 2 - r ^ 2 / 8) - β * (y + v.1.im) ^ 2) := by
      rw [hsr, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hphase τ.2.le
      dsimp only [β]
      linarith only [this]
    have hg' := hgamma' t (Or.inl (hsi.symm ▸ hy))
    have htan : ‖(s t).2‖ = 1 := by rw [he, Complex.norm_I]
    refine (hraw t).trans ?_
    rw [htan, mul_one]
    calc
      _ ≤ D * (M * (‖Complex.Gamma v.1‖ * (B * Real.exp (Real.pi * |y + v.1.im|))) ^ (N + 1) *
          Real.exp (Real.log u.1 * R + τ.1 * (7 / 2 - r ^ 2 / 8) - β * (y + v.1.im) ^ 2)) := by
        gcongr
      _ = _ := by
        dsimp only [g, L, a]
        rw [← mul_assoc ‖Complex.Gamma v.1‖, mul_pow, ← Real.exp_nat_mul]
        push_cast
        rw [show (↑N + 1 : ℝ) * (Real.pi * |y + v.1.im|) =
          (↑N + 1) * Real.pi * |y + v.1.im| by ring, Real.exp_sub,
          Real.exp_add (-β * (y + v.1.im) ^ 2), neg_mul, Real.exp_neg, div_eq_mul_inv]
        ring
  have hl : IntegrableOn f (Iio 0) := by
    have hi := (measurePreserving_add_right volume (v.1.im - δ)).integrable_comp_of_integrable hg
    apply hi.integrableOn.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with t ht
    have he : s t = ((R : ℂ) + ((t - δ : ℝ) : ℂ) * Complex.I, Complex.I) := by
      exact ite_eq_left ht
    have ht' : t < 0 := ht
    have hty : δ ≤ |t - δ| := by
      rw [abs_of_neg (sub_neg.mpr (ht'.trans hδ))]
      linarith only [ht']
    simpa only [Function.comp_apply, show t - δ + v.1.im = t + (v.1.im - δ) by ring]
      using hray t (t - δ) he hty
  have hu : IntegrableOn f (Ici 3) := by
    have hi := (measurePreserving_add_right volume (v.1.im + δ - 3)).integrable_comp_of_integrable hg
    apply hi.integrableOn.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (3 : ℝ)))] with t ht
    have he : s t = ((R : ℂ) + ((t - 3 + δ : ℝ) : ℂ) * Complex.I, Complex.I) := by
      dsimp only [s, mellinBarnesLine]
      have h3 : 3 ≤ t := ht
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt.mpr ht)]
    simpa only [Function.comp_apply, show t - 3 + δ + v.1.im = t + (v.1.im + δ - 3) by ring] using
      hray t (t - 3 + δ) he (by
        have h3 : 3 ≤ t := ht
        exact (show δ ≤ t - 3 + δ by linarith only [h3]).trans (le_abs_self _))
  exact ⟨hl, hu⟩

/-- Absolute integrability of each classical BCF `kvvprime` entry on the
five segments of `CaCsdef`. The detour step and the shifted Gaussian on the
vertical rays follow the proof of `postasymlemma`. -/
theorem integrable_bcf_ocy_integrand (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    Integrable (bcfOcyIntegrand N τ u r r') := by
  obtain ⟨hl, hu⟩ := bcf_ocy_integrableOn_rays N τ u r r'
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)),
    ← Ico_union_Ici_eq_Ici (show (0 : ℝ) ≤ 3 by norm_num)]
  exact hl.union ((bcf_ocy_integrableOn_detour N τ u r r').union hu)

/-- In BCF `CwPredef`, the condition on the short vertical segment also
excludes Cauchy poles under a horizontal sweep to its right within the
closed detour strip. -/
theorem bcf_ocy_q_detour_strip_ne_zero (q : QParameter) (a : Ioo (0 : ℝ) 1)
    (R δ : ℝ → ℝ) (h : qLaplaceContourAdmissible q a.1 R δ) (r r' : ℝ) (s : ℂ)
    (hx : 1 / 2 ≤ s.re) (hy : |s.im| ≤ δ r) :
    Complex.exp ((Real.log q.1 : ℂ) * s) * (qLaplaceContour a.1 r).1 -
      (qLaplaceContour a.1 r').1 ≠ 0 := by
  let k := Real.tan (Real.pi / 8)
  let w := (qLaplaceContour a.1 r).1
  let s₀ := (1 / 2 : ℂ) + (s.im : ℂ) * Complex.I
  let t := 1 + (1 + s.im / δ r) / 2
  have hd := (h r).2.1
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hlow := (le_div_iff₀ hd).2 (show -1 * δ r ≤ s.im by simpa using hy₁)
  have ht₁ : 1 ≤ t := by dsimp only [t]; linarith only [hlow]
  have hline : (mellinBarnesLine (R r) (δ r) t).1 = s₀ := by
    rcases lt_or_eq_of_le hy₂ with hlt | heq
    · have hhi := (div_lt_iff₀ hd).2 (show s.im < 1 * δ r by simpa using hlt)
      have ht₂ : t < 2 := by dsimp only [t]; linarith only [hhi]
      rw [mellinBarnesLine, ite_eq_right (by linarith only [ht₁]), ite_eq_right (not_lt.mpr ht₁),
        ite_eq_left ht₂]
      dsimp only [s₀, t]
      congr 3
      field_simp [hd.ne']
      ring
    · have ht : t = 2 := by dsimp only [t]; rw [heq, div_self hd.ne']; norm_num
      rw [ht]
      norm_num [mellinBarnesLine, s₀, heq]
  let z₀ := Complex.exp ((Real.log q.1 : ℂ) * s₀) * w
  have hz₀ := (h r).2.2 t |>.1
  rw [hline] at hz₀
  change z₀.re < a.1 + |z₀.im| / k at hz₀
  -- On a horizontal segment the q-coordinate is a real contraction of z₀.
  let c := Real.exp (Real.log q.1 * (s.re - 1 / 2))
  have hc : 0 < c := Real.exp_pos _
  have hc' : c ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos q.2.1.le q.2.2.le) (sub_nonneg.mpr hx))
  have he : Complex.exp ((Real.log q.1 : ℂ) * s) * w = (c : ℂ) * z₀ := by
    have hshift : s = ((s.re - 1 / 2 : ℝ) : ℂ) + s₀ := calc
      s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
      _ = _ := by dsimp only [s₀]; push_cast; ring
    conv_lhs => rw [hshift, mul_add, Complex.exp_add, mul_assoc]
    rw [show (c : ℂ) = Complex.exp ((Real.log q.1 : ℂ) * ((s.re - 1 / 2 : ℝ) : ℂ)) by
      simp [c, Complex.ofReal_exp]]
  have hz : ((c : ℂ) * z₀).re < a.1 + |((c : ℂ) * z₀).im| / k := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, abs_mul, abs_of_pos hc, mul_div_assoc]
    have hm := mul_lt_mul_of_pos_left hz₀ hc
    have ha := mul_le_of_le_one_left a.2.1.le hc'
    linarith only [hm, ha]
  -- The second outer coordinate is on the boundary of the open V.
  let w' := (qLaplaceContour a.1 r').1
  have hw' : w'.re = a.1 + |w'.im| / k := by
    have hφ : 0 < Real.pi / 8 := by linarith [Real.pi_pos]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith [Real.pi_pos])
    have hcos := Real.cos_pos_of_mem_Ioo (x := Real.pi / 8)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp only [w', qLaplaceContour, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hsin, k, Real.tan_eq_sin_div_cos]
    field_simp [hsin.ne', hcos.ne']
  exact sub_ne_zero.mpr fun heq => by
    change Complex.exp ((Real.log q.1 : ℂ) * s) * w = w' at heq
    rw [← heq, he] at hw'
    exact (ne_of_lt hz) hw'

/-- The full vertical ray in BCF `CwPredef` forces its image circle to lie
strictly inside the radius of the outer vertex. In `finiteSprop` this gives
radial separation along horizontal connectors to the right of that ray. -/
theorem bcf_ocy_q_vertical_radius_lt (q : QParameter) (a : Ioo (0 : ℝ) 1)
    (R δ : ℝ → ℝ) (h : qLaplaceContourAdmissible q a.1 R δ) (r : ℝ) :
    Real.exp (Real.log q.1 * R r) * ‖(qLaplaceContour a.1 r).1‖ < a.1 := by
  let w := (qLaplaceContour a.1 r).1
  let ℓ := Real.log q.1
  have hℓ : ℓ < 0 := Real.log_neg q.2.1 q.2.2
  -- Choose a point on the upper ray whose image is positive real.
  obtain ⟨n, hn⟩ := exists_nat_gt ((-δ r * ℓ - w.arg) / (2 * Real.pi))
  let y := (-w.arg - (n : ℝ) * (2 * Real.pi)) / ℓ
  have hy : δ r ≤ y := (le_div_iff_of_neg hℓ).2 (by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hn
    linarith only [hh])
  let t := 3 + y - δ r
  have ht : 3 ≤ t := by dsimp only [t]; linarith only [hy]
  have hline : (mellinBarnesLine (R r) (δ r) t).1 = (R r : ℂ) + (y : ℂ) * Complex.I := by
    rw [mellinBarnesLine, ite_eq_right (by linarith only [ht]),
      ite_eq_right (by linarith only [ht]), ite_eq_right (by linarith only [ht]),
      ite_eq_right (not_lt.mpr ht), show t - 3 + δ r = y by dsimp only [t]; ring]
  have hp : ℓ * y = -w.arg - (n : ℝ) * (2 * Real.pi) := by
    dsimp only [y]
    field_simp [hℓ.ne]
  have hp' : (ℓ : ℂ) * ((R r : ℂ) + (y : ℂ) * Complex.I) =
      ((ℓ * R r : ℝ) : ℂ) - (w.arg : ℂ) * Complex.I - n * (2 * Real.pi * Complex.I) := by
    rw [mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, hp]
    push_cast
    ring
  have hz : Complex.exp ((ℓ : ℂ) * ((R r : ℂ) + (y : ℂ) * Complex.I)) * w =
      ((Real.exp (ℓ * R r) * ‖w‖ : ℝ) : ℂ) := by
    have hw : Complex.exp (-((w.arg : ℂ) * Complex.I)) * w = (‖w‖ : ℂ) := by
      calc
        _ = (‖w‖ : ℂ) * (Complex.exp (-((w.arg : ℂ) * Complex.I)) *
            Complex.exp ((w.arg : ℂ) * Complex.I)) := by
          conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
          ring
        _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hp', Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one, sub_eq_add_neg,
      Complex.exp_add, mul_assoc, hw, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hs := (h r).2.2 t |>.1
  change (Complex.exp ((ℓ : ℂ) * (mellinBarnesLine (R r) (δ r) t).1) * w).re <
    a.1 + |(Complex.exp ((ℓ : ℂ) * (mellinBarnesLine (R r) (δ r) t).1) * w).im| /
      Real.tan (Real.pi / 8) at hs
  simpa only [hline, hz, Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_div, add_zero] using hs

end KPZErgodicity.GridTail
