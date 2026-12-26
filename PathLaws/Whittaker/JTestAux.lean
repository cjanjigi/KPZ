module

public import PathLaws.Whittaker.Defs
public import PathLaws.Whittaker.GammaStrip
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

open MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped ContDiff

namespace PathLaws.Whittaker

noncomputable section
/-- Astra (6) and (24). Gamma recurrence gives an absolutely integrable Laplace factor
for every entry of the regularized rectangular kernel. -/
private theorem gamma_eq_shift_mul_laplace {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-z * u)) (Ioi 0) ∧
    Complex.Gamma z =
      Complex.Gamma (z + 1) * (∫ u : ℝ in Ioi 0, Complex.exp (-z * u)) := by
  have hneg : (-z).re < 0 := by simpa only [Complex.neg_re, neg_lt_zero] using hz
  have hz₀ : z ≠ 0 := by
    intro h
    simp [h] at hz
  refine ⟨integrableOn_exp_mul_complex_Ioi hneg 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hneg, Complex.Gamma_add_one z hz₀]
  simp [hz₀, mul_comm z (Complex.Gamma z), div_eq_mul_inv]
/-- Astra (6) and (24). On the fixed positive orthant, Laplace factors combine to give
the rectangular Gamma kernel after its real-part shift by one. -/
theorem gammaProduct_eq_shift_mul_laplace {n m : ℕ} {α : ℝ} (hα : 0 < α)
    (w : Fin n → ℝ) (b : Fin m → ℝ) :
    let μ : Measure (Fin n × Fin m → ℝ) :=
      Measure.pi (fun _ => volume.restrict (Ioi 0))
    let L := fun u : Fin n × Fin m → ℝ =>
      ∏ i, Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1 - b i.2)) * u i)
    Integrable L μ ∧
      gammaProduct α w b = gammaProduct (α + 1) w b * (∫ u, L u ∂μ) := by
  let z (i : Fin n × Fin m) : ℂ := (α : ℂ) + Complex.I * ↑(w i.1 - b i.2)
  have hz (i : Fin n × Fin m) : 0 < (z i).re := by
    simpa [z, Complex.mul_re] using hα
  -- Apply the one-variable integral independently in each of the rectangular entries.
  refine ⟨Integrable.fintype_prod (fun i => (gamma_eq_shift_mul_laplace (hz i)).1), ?_⟩
  change gammaProduct α w b = gammaProduct (α + 1) w b *
    (∫ u : Fin n × Fin m → ℝ, ∏ i, Complex.exp (-z i * u i) ∂Measure.pi (fun _ => volume.restrict (Ioi 0)))
  rw [integral_fintype_prod_eq_prod
    (fun (i : Fin n × Fin m) (u : ℝ) => Complex.exp (-z i * u))]
  unfold gammaProduct
  rw [← Finset.prod_product', ← Finset.prod_product']
  simp only [Finset.univ_product_univ]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← show z i + 1 = (((α + 1 : ℝ) : ℂ) + Complex.I * ↑(w i.1 - b i.2)) by
    simp only [z, Complex.ofReal_add, Complex.ofReal_one]
    ring]
  exact (gamma_eq_shift_mul_laplace (hz i)).2

section IntegrationByParts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def fourierPhase (ℓ : E →L[ℝ] ℝ) (x : E) : ℂ :=
  Complex.exp (Complex.I * ℓ x)
private theorem hasLineDerivAt_fourierPhase (ℓ : E →L[ℝ] ℝ) (x v : E) :
    HasLineDerivAt ℝ (fourierPhase ℓ) (fourierPhase ℓ x * (Complex.I * ℓ v)) x v := by
  change HasDerivAt (fun t : ℝ => fourierPhase ℓ (x + t • v)) _ 0
  have hlin : HasDerivAt (fun t : ℝ => (ℓ x : ℂ) + (t : ℂ) * (ℓ v : ℂ)) (ℓ v) 0 :=
    by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (ℓ v : ℂ)).const_add (ℓ x : ℂ)
  have he := (hlin.const_mul Complex.I).cexp
  simpa [fourierPhase, map_add, map_smul, smul_eq_mul] using he
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Astra (24), integration by parts in the direction of the common spectral shift.
Using one minus the directional derivative retains the estimate at zero frequency. -/
private theorem integral_fourierPhase_sub_fderiv (f : E → ℂ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ℓ : E →L[ℝ] ℝ) (v : E) :
    Integrable (fun x => f x * Complex.exp (Complex.I * ℓ x)) μ ∧
    Integrable (fun x => (f x - fderiv ℝ f x v) * Complex.exp (Complex.I * ℓ x)) μ ∧
    (∫ x, (f x - fderiv ℝ f x v) * Complex.exp (Complex.I * ℓ x) ∂μ) =
      (1 + Complex.I * ℓ v) * (∫ x, f x * Complex.exp (Complex.I * ℓ x) ∂μ) := by
  let g := fourierPhase ℓ
  let f' (x : E) := fderiv ℝ f x v
  let c : ℂ := Complex.I * ℓ v
  have hg : Continuous g := by unfold g fourierPhase; fun_prop
  have hfg : Integrable (fun x => f x * g x) μ :=
    (hf.continuous.mul hg).integrable_of_hasCompactSupport hs.mul_right
  have hf'g : Integrable (fun x => f' x * g x) μ :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_right
  have hfg' : Integrable (fun x => f x * (g x * c)) μ := by
    simpa only [mul_assoc] using hfg.mul_const c
  -- Transfer the directional derivative to the exponential.
  have hIBP : (∫ x, f x * (g x * c) ∂μ) = -∫ x, f' x * g x ∂μ :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) hf'g hfg' hfg
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
      (fun x _ => hasLineDerivAt_fourierPhase ℓ x v)
  have hIBP' := congrArg Neg.neg hIBP.symm
  rw [neg_neg] at hIBP'
  change Integrable (fun x => f x * g x) μ ∧
    Integrable (fun x => (f x - f' x) * g x) μ ∧
    (∫ x, (f x - f' x) * g x ∂μ) = (1 + c) * (∫ x, f x * g x ∂μ)
  simp_rw [sub_mul]
  refine ⟨hfg, hfg.sub hf'g, ?_⟩
  rw [integral_sub hfg hf'g, hIBP', sub_neg_eq_add, add_mul, one_mul]
  congr 1
  simp_rw [← mul_assoc, integral_mul_const, mul_comm _ c]
/-- The amplitude after transferring a power of one minus the directional derivative
in the Fourier estimate in Astra (24). -/
def jTestDifferentiatedAmplitude (v : E) : ℕ → (E → ℂ) → E → ℂ
  | 0, f => f
  | k + 1, f => fun x =>
      jTestDifferentiatedAmplitude v k f x - fderiv ℝ (jTestDifferentiatedAmplitude v k f) x v
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Each integration by parts used in Astra (24) preserves smoothness and keeps the
differentiated test supported inside the original compact support. -/
theorem jTestDifferentiatedAmplitude_smooth_support (v : E) (k : ℕ) {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (jTestDifferentiatedAmplitude v k f) ∧
      tsupport (jTestDifferentiatedAmplitude v k f) ⊆ tsupport f := by
  induction k with
  | zero => exact ⟨hf, Subset.rfl⟩
  | succ k ih =>
      obtain ⟨hd, hs⟩ := ih
      have hD := (contDiff_infty_iff_fderiv.mp hd).2.clm_apply
        (contDiff_const (c := v))
      refine ⟨hd.sub hD, ?_⟩
      exact (tsupport_sub _ _).trans (union_subset hs
        ((tsupport_fderiv_apply_subset ℝ v).trans hs))
/-- Astra (24), repeated integration by parts. For each power the two Fourier integrals
are absolute, and the transformed amplitude is divided by the power of the frequency factor. -/
theorem integral_fourierPhase_eq_div (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ℓ : E →L[ℝ] ℝ) (v : E) (k : ℕ) :
    Integrable (fun x => f x * Complex.exp (Complex.I * ℓ x)) μ ∧
    Integrable (fun x => jTestDifferentiatedAmplitude v k f x *
      Complex.exp (Complex.I * ℓ x)) μ ∧
    (∫ x, f x * Complex.exp (Complex.I * ℓ x) ∂μ) =
      (∫ x, jTestDifferentiatedAmplitude v k f x * Complex.exp (Complex.I * ℓ x) ∂μ) /
        (1 + Complex.I * ℓ v) ^ k := by
  have hphase : Continuous (fourierPhase ℓ) := by unfold fourierPhase; fun_prop
  have hi : Integrable (fun x => f x * Complex.exp (Complex.I * ℓ x)) μ :=
    (hf.continuous.mul hphase).integrable_of_hasCompactSupport hs.mul_right
  have hc : (1 + Complex.I * (ℓ v : ℂ)) ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp [Complex.mul_re] at hre
  induction k with
  | zero => exact ⟨hi, hi, by simp [jTestDifferentiatedAmplitude]⟩
  | succ k ih =>
      obtain ⟨hd, hS⟩ := jTestDifferentiatedAmplitude_smooth_support v k hf
      have hcomp := hs.of_isClosed_subset (isClosed_tsupport _) hS
      obtain ⟨_, hi', hparts⟩ := integral_fourierPhase_sub_fderiv _
        (hd.of_le (by simp)) hcomp μ ℓ v
      refine ⟨hi, hi', ?_⟩
      apply (eq_div_iff_mul_eq (pow_ne_zero (k + 1) hc)).2
      rw [mul_comm]
      change _ = ∫ x, (jTestDifferentiatedAmplitude v k f x -
        fderiv ℝ (jTestDifferentiatedAmplitude v k f) x v) * Complex.exp (Complex.I * ℓ x) ∂μ
      rw [hparts, pow_succ', mul_assoc]
      apply congrArg ((1 + Complex.I * (ℓ v : ℂ)) * ·)
      exact (mul_comm _ _).trans ((eq_div_iff_mul_eq (pow_ne_zero k hc)).mp ih.2.2)

end IntegrationByParts

/-- The integration by parts in Astra (24) preserves joint smoothness in external
parameters and in the compactly supported integration variable. -/
theorem jTestDifferentiatedAmplitude_contDiffOn {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set P} (hs : IsOpen s) {A : P → E → ℂ}
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) (s ×ˢ (univ : Set E)))
    (v : E) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : P × E => jTestDifferentiatedAmplitude v k (A q.1) q.2)
      (s ×ˢ (univ : Set E)) := by
  induction k with
  | zero => exact hA
  | succ k ih =>
      let G (q : P × E) := jTestDifferentiatedAmplitude v k (A q.1) q.2
      have ho : IsOpen (s ×ˢ (univ : Set E)) := hs.prod isOpen_univ
      have hG := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp ih
      have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ G q (0, v)) (s ×ˢ (univ : Set E)) :=
        hG.2.clm_apply contDiffOn_const
      refine (ih.sub hD).congr fun q hq => ?_
      have hslice : HasFDerivAt (fun p : E => (q.1, p))
          (ContinuousLinearMap.inr ℝ P E) q.2 := by
        simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
          ((ContinuousLinearMap.inr ℝ P E).hasFDerivAt (x := q.2)).const_add (q.1, 0)
      have hderiv := ((hG.1 q hq).differentiableAt (ho.mem_nhds hq)).hasFDerivAt
      have heq := congrArg (fun L : E →L[ℝ] ℂ => L v) (hderiv.comp q.2 hslice).fderiv
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        at heq
      change G q - fderiv ℝ (jTestDifferentiatedAmplitude v k (A q.1)) q.2 v =
        G q - fderiv ℝ G q (0, v)
      rw [heq]

universe u
/-- Finite-order form of dominated parameter differentiation, as in
`MeasureTheory.contDiff_integral_of_locally_dominated`. Only the derivative orders
up to the requested order require integrable majorants. -/
theorem jTest_contDiff_nat_integral_of_dominated {U E F : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ) (μ : Measure U) (f : E → U → F)
    (hc : ContDiff ℝ ∞ (Function.uncurry f))
    (hb : ∀ m ≤ n, ∀ (x : E), ∃ g : U → ℝ, Integrable g μ ∧
      ∀ᵐ v ∂μ, ∀ y ∈ Metric.ball x 1, ‖iteratedFDeriv ℝ m (fun z => f z v) y‖ ≤ g v) :
    (∀ x, Integrable (f x) μ) ∧ ContDiff ℝ n (fun x => ∫ v, f x v ∂μ) := by
  have hi (x : E) : Integrable (f x) μ := by
    obtain ⟨g, hg, hgb⟩ := hb 0 (Nat.zero_le n) x
    refine hg.mono' (hc.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hgb] with v hv
    simpa only [norm_iteratedFDeriv_zero] using hv x (Metric.mem_ball_self zero_lt_one)
  refine ⟨hi, ?_⟩
  induction n generalizing F with
  | zero =>
    change ContDiff ℝ 0 (fun x => ∫ v, f x v ∂μ)
    rw [contDiff_zero]
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g, hg, hgb⟩ := hb 0 le_rfl x
    apply continuousAt_of_dominated (bound := g) (.of_forall fun y => (hi y).aestronglyMeasurable)
      ?_ hg (.of_forall fun v =>
        (hc.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    filter_upwards [hgb] with v hv
    simpa only [norm_iteratedFDeriv_zero] using hv y hy
  | succ n ih =>
    let f' : E → U → E →L[ℝ] F := fun x v => fderiv ℝ (fun y => f y v) x
    have hcc : ContDiff ℝ ∞ (fun q : (E × U) × E => f q.2 q.1.2) :=
      hc.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hc' : ContDiff ℝ ∞ (Function.uncurry f') :=
      hcc.fderiv contDiff_fst (by simp only [ENat.coe_top_add_one, le_refl])
    have hb' (m : ℕ) (hm : m ≤ n) (x : E) : ∃ g : U → ℝ, Integrable g μ ∧
        ∀ᵐ v ∂μ, ∀ y ∈ Metric.ball x 1, ‖iteratedFDeriv ℝ m (fun z => f' z v) y‖ ≤ g v := by
      obtain ⟨g, hg, hgb⟩ := hb (m + 1) (Nat.succ_le_succ hm) x
      exact ⟨g, hg, hgb.mono fun v hv y hy => by
        simpa only [f', norm_iteratedFDeriv_fderiv] using hv y hy⟩
    -- The derivative is the integral of the first partial derivative.
    have hd (x : E) : HasFDerivAt (fun y => ∫ v, f y v ∂μ) (∫ v, f' x v ∂μ) x := by
      obtain ⟨g, hg, hgb⟩ := hb 1 (Nat.succ_le_succ (Nat.zero_le n)) x
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.ball_mem_nhds x zero_lt_one)
        (.of_forall fun y => (hi y).aestronglyMeasurable)
        (hi x) (hc'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact hgb.mono fun v hv y hy => by
          simpa only [f', norm_iteratedFDeriv_one] using hv y hy
      · exact hg
      · exact .of_forall fun v y _ =>
          ((hc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨(fun x => ∫ v, f' x v ∂μ), ?_, hd⟩
    apply ih f' hc' hb'
    intro x
    obtain ⟨g, hg, hgb⟩ := hb' 0 (Nat.zero_le n) x
    refine hg.mono' (hc'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hgb] with v hv
    simpa only [norm_iteratedFDeriv_zero] using hv x (Metric.mem_ball_self zero_lt_one)
/-- Differentiating the Fourier phase in Astra (24) costs at most one power of
the frequency operator norm per derivative. -/
private theorem jTest_norm_iteratedFDeriv_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (x : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => Complex.exp (Complex.I * ℓ y)) x‖ ≤ ‖ℓ‖ ^ m := by
  let f (z : ℂ) := Complex.exp (Complex.I * z)
  let L := Complex.ofRealCLM.comp ℓ
  have hf : ContDiff ℂ ∞ f := by unfold f; fun_prop
  have hn : (m : ℕ∞ω) ≤ ∞ := by simp
  have hL : ‖L‖ ≤ ‖ℓ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    rw [show L y = ((ℓ y : ℝ) : ℂ) from rfl, Complex.norm_real]
    exact ℓ.le_opNorm _
  have h1 : ‖iteratedFDeriv ℝ m f (L x)‖ = 1 := by
    rw [← (hf.contDiffAt.of_le hn).restrictScalars_iteratedFDeriv (𝕜 := ℝ),
      Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simp [f, L, iteratedDeriv_cexp_const_mul, Complex.norm_exp, Complex.mul_re]
  change ‖iteratedFDeriv ℝ m (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (hf.restrict_scalars ℝ) x hn]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hL _
private theorem norm_derivatives_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) (m : ℕ)
    {C D : ℝ} (hC : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (hD : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ m * (C * D) := by
  have hC₀ := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := m) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * D) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hC i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (hD (m - i) (Nat.sub_le _ _)) (norm_nonneg _) hC₀) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num
private theorem norm_derivatives_mul_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (ℓ : E →L[ℝ] ℝ) (x : E) (m : ℕ)
    {C : ℝ} (hC : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun y => f y * Complex.exp (Complex.I * ℓ y)) x‖ ≤
      (2 : ℝ) ^ m * C * (1 + ‖ℓ‖) ^ m := by
  have hg : ContDiff ℝ ∞ (fun y => Complex.exp (Complex.I * ℓ y)) := by
    change ContDiff ℝ ∞ (fun y => Complex.exp (Complex.I * Complex.ofRealCLM (ℓ y)))
    fun_prop
  rw [mul_assoc]
  exact norm_derivatives_mul hf hg x m hC fun j hj =>
    (jTest_norm_iteratedFDeriv_phase ℓ x j).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj))
/-- The differentiated Fourier estimate in Astra (24), with enough extra integrations
by parts to absorb every frequency power produced by the output derivatives. -/
theorem jTest_norm_iteratedFDeriv_phase_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (ℓ : E →L[ℝ] ℝ) (x : E)
    {m n : ℕ} (hm : m ≤ n) (d : ℕ) (c b : ℂ) (hc : 1 ≤ ‖c‖) (hb : ‖b‖ ≤ 1)
    (hℓ : 1 + ‖ℓ‖ ≤ 2 * ‖c‖)
    {C : ℝ} (hC : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun y => b / c ^ (n + d) *
      (f y * Complex.exp (Complex.I * ℓ y))) x‖ ≤ 4 ^ n * C * ‖c‖⁻¹ ^ d := by
  have hfφ : ContDiff ℝ ∞ (fun y => f y * Complex.exp (Complex.I * ℓ y)) := by
    apply hf.mul
    change ContDiff ℝ ∞ (fun y => Complex.exp (Complex.I * Complex.ofRealCLM (ℓ y)))
    fun_prop
  have hC₀ := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hc₀ : 0 < ‖c‖ := zero_lt_one.trans_le hc
  change ‖iteratedFDeriv ℝ m (fun y => (b / c ^ (n + d)) •
    (f y * Complex.exp (Complex.I * ℓ y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hfφ.contDiffAt.of_le (by simp)), norm_smul, norm_div,
    norm_pow]
  have hmono : (2 : ℝ) ^ m * C * (1 + ‖ℓ‖) ^ m ≤ 4 ^ n * C * ‖c‖ ^ n := by
    calc
      _ ≤ (2 : ℝ) ^ m * C * (2 * ‖c‖) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hℓ _) (by positivity)
      _ = 4 ^ m * C * ‖c‖ ^ m := by rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hC₀)
          (pow_le_pow_right₀ hc hm) (by positivity) (by positivity)
  calc
    _ ≤ (1 / ‖c‖ ^ (n + d)) * (4 ^ n * C * ‖c‖ ^ n) := by
      exact mul_le_mul (div_le_div_of_nonneg_right hb (by positivity))
        ((norm_derivatives_mul_phase hf ℓ x m (fun j hj => hC j (hj.trans hm))).trans hmono)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [pow_add, inv_pow]
      field_simp
/-- The subtraction and fixed direction in Astra (24) cost at most a factor of two
per integration by parts when the direction has norm at most one. -/
private theorem jTest_norm_differentiatedAmplitude {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) {v : E} (hv : ‖v‖ ≤ 1) (k : ℕ) (x : E)
    {C : ℝ} (hC : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖jTestDifferentiatedAmplitude v k f x‖ ≤ 2 ^ k * C := by
  suffices h : ∀ j, j + k ≤ k →
      ‖iteratedFDeriv ℝ j (jTestDifferentiatedAmplitude v k f) x‖ ≤ 2 ^ k * C by
    simpa only [norm_iteratedFDeriv_zero] using h 0 (by simp)
  have h₀ : ∀ l j, j + l ≤ k →
      ‖iteratedFDeriv ℝ j (jTestDifferentiatedAmplitude v l f) x‖ ≤ 2 ^ l * C := by
    intro l
    induction l with
    | zero => simpa [jTestDifferentiatedAmplitude] using hC
    | succ l ih =>
      intro j hj
      have hd := (jTestDifferentiatedAmplitude_smooth_support v l hf).1
      have hD := (contDiff_infty_iff_fderiv.mp hd).2
      have hDv := hD.clm_apply (contDiff_const (c := v))
      have hj' : j + l ≤ k := by omega
      have hj'' : j + 1 + l ≤ k := by omega
      change ‖iteratedFDeriv ℝ j (jTestDifferentiatedAmplitude v l f -
        (fun y => fderiv ℝ (jTestDifferentiatedAmplitude v l f) y v)) x‖ ≤ _
      rw [iteratedFDeriv_sub_apply
        (hd.contDiffAt.of_le (by simp)) (hDv.contDiffAt.of_le (by simp))]
      have h := norm_iteratedFDeriv_clm_apply_const (c := v) (x := x) (n := j)
        hD.contDiffAt (by simp)
      rw [norm_iteratedFDeriv_fderiv] at h
      have h' := h.trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (ih (j + 1) hj''))
      exact (norm_sub_le _ _).trans ((add_le_add (ih j hj') h').trans_eq (by rw [pow_succ]; ring))
  exact h₀ k
/-- Gamma is smooth on the pole-free half-plane used in Astra (8). -/
theorem contDiffOn_gamma_positive : ContDiffOn ℂ ∞ Complex.Gamma {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.contDiffOn _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  refine (Complex.differentiableAt_Gamma z (fun m he => ?_)).differentiableWithinAt
  have hr := congrArg Complex.re he
  rw [Complex.neg_re, Complex.natCast_re] at hr
  exact (not_le_of_gt hz) (hr.trans_le (neg_nonpos.mpr (Nat.cast_nonneg m)))
/-- The Gamma strip estimate used in Astra (24) transfers to real affine Gamma
arguments whose linear term is imaginary and has operator norm at most one. -/
private theorem jTest_norm_iteratedFDeriv_gamma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) (hLre : ∀ x, (L x).re = 0)
    (a : ℂ) (ha : 0 < a.re) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => Complex.Gamma (a + L y)) x‖ ≤
      ‖iteratedDeriv j Complex.Gamma (a + L x)‖ := by
  let s := {z : ℂ | 0 < (a + z).re}
  have ho : IsOpen s := isOpen_lt continuous_const (by fun_prop)
  have hΓ : ContDiffOn ℂ ∞ (fun z => Complex.Gamma (a + z)) s :=
    contDiffOn_gamma_positive.comp (f := fun z : ℂ => a + z) (by fun_prop) (fun _ hz => hz)
  have hmem (y : E) : L y ∈ s := by simpa [s, Complex.add_re, hLre] using ha
  have hpre : L ⁻¹' s = univ := eq_univ_of_forall hmem
  have hu : UniqueDiffOn ℝ (L ⁻¹' s) := by rw [hpre]; exact uniqueDiffOn_univ
  have hn : (j : ℕ∞ω) ≤ ∞ := by simp
  have hcomp := L.iteratedFDerivWithin_comp_right (hΓ.restrict_scalars ℝ) ho.uniqueDiffOn hu
    (hmem x) hn
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen j ho (hmem x)] at hcomp
  rw [show (fun y => Complex.Gamma (a + L y)) = ((fun z => Complex.Gamma (a + z)) ∘ L) from rfl,
    hcomp]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (fun z => Complex.Gamma (a + z)) (L x)) (fun _ => L)
  refine hnorm.trans ?_
  rw [← ((hΓ _ (hmem x)).contDiffAt (ho.mem_nhds (hmem x))).of_le hn
      |>.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_add]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

local notation:max "Input " N:arg => TodaState N × ℝ
private theorem fixed_gamma_strip (k : ℕ) :
    ∃ A : ℝ, ∃ M : ℕ, 0 < A ∧ ∀ j ≤ k, ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖iteratedDeriv j Complex.Gamma z‖ ≤ A * (1 + |z.im|)^M *
        Real.exp (-Real.pi * |z.im| / 2) := by
  choose A M hA hΓ using gamma_strip 1 2 zero_lt_one
  let C := ∑ j ∈ Finset.range (k + 1), A j
  let L := ∑ j ∈ Finset.range (k + 1), M j
  have hC j (hj : j ≤ k) : A j ≤ C :=
    Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨C, L, (hA 0).trans_le (hC 0 (Nat.zero_le k)), fun j hj z hlo hhi => ?_⟩
  refine (hΓ j z hlo hhi).trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (hC j hj) ?_ (by positivity) ((hA j).le.trans (hC j hj))) (by positivity)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _))
    (Finset.single_le_sum (fun i _ => Nat.zero_le (M i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
private theorem gamma_shift_compact_bound (A : ℝ) (M : ℕ) (hA : 0 ≤ A)
    {B W x y : ℝ} (hB : 0 ≤ B) (hy : |y| ≤ B) (hx : |x| ≤ W) :
    A * (1 + |x - y|)^M * Real.exp (-Real.pi * |x - y| / 2) ≤
      (A * (1 + B)^M * Real.exp (Real.pi * B / 2)) * (1 + W)^M *
        Real.exp (-Real.pi * |x| / 2) := by
  have hxy := abs_sub_abs_le_abs_sub x (x - y)
  rw [show x - (x - y) = y by ring] at hxy
  have hW := (abs_nonneg _).trans hx
  have hp : 1 + |x - y| ≤ (1 + B) * (1 + W) := by
    nlinarith only [(abs_sub x y).trans (add_le_add hx hy), mul_nonneg hB hW]
  have he : Real.exp (-Real.pi * |x - y| / 2) ≤
      Real.exp (Real.pi * B / 2) * Real.exp (-Real.pi * |x| / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (hxy.trans hy) Real.pi_pos.le]
  rw [show A * (1 + B)^M * Real.exp (Real.pi * B / 2) * (1 + W)^M *
    Real.exp (-Real.pi * |x| / 2) = A * ((1 + B) * (1 + W))^M *
      (Real.exp (Real.pi * B / 2) * Real.exp (-Real.pi * |x| / 2)) by rw [mul_pow]; ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) hA)
    he (by positivity) (by positivity)
/-- The differentiated amplitude in Astra (24) retains one exponential factor per
input-output pair. The time phase contributes a polynomial. -/
theorem differentiated_jTest_amplitude_decay (N k : ℕ) (H : Input N → ℂ)
    (hH : ContDiff ℝ ∞ H) {K : Set (Input N)} (hK : IsCompact K) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧
      ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (w : TodaState (N + 1)) (p : Input N),
        p ∈ K → ‖jTestDifferentiatedAmplitude (fun _ => 1, 0) k
          (fun q => H q * gammaProduct (α + 1) w q.1 * Complex.exp (Complex.I * ↑(q.2 * trace w))) p‖ ≤
          C * (1 + ‖w‖)^M * Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ i, |w i|) / 2) := by
  obtain ⟨A, M, hA, hΓ⟩ := fixed_gamma_strip k
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  choose E hE using fun j : ℕ => hK.exists_bound_of_continuousOn
    (hH.continuous_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ ∞)).continuousOn
  let T := 1 + ∑ j ∈ Finset.range (k + 1), max 0 (E j)
  let ι := Fin (N + 2) × Fin (N + 1)
  let I := Option (Option ι)
  let P (j : ℕ) := ∑ m ∈ (Finset.univ : Finset I).sym j, ((m : Multiset I).countPerms : ℝ)
  let C := 1 + ∑ j ∈ Finset.range (k + 1), P j
  let n : ℝ := N + 2
  let D := A * (1 + max 0 B)^M * Real.exp (Real.pi * max 0 B / 2)
  refine ⟨2 ^ k * C * n ^ k * T * D ^ Fintype.card ι, k + M * Fintype.card ι, by positivity, ?_⟩
  intro α hα hα' w p hp
  let L (i : ι) : (Input N) →L[ℝ] ℂ := (-Complex.I) • Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.fst ℝ (TodaState N) ℝ))
  let a (i : ι) : ℂ := ((α + 1 : ℝ) : ℂ) + Complex.I * w i.1
  let f (i : ι) (q : Input N) : ℂ := Complex.Gamma (a i + L i q)
  have hL (i : ι) (q : Input N) : L i q = -Complex.I * (q.1 i.2 : ℂ) := by
    simp [L, smul_eq_mul]
  have hA' (i : ι) (q : Input N) :
      a i + L i q = ((α + 1 : ℝ) : ℂ) + Complex.I * ↑(w i.1 - q.1 i.2) := by
    rw [hL, Complex.ofReal_sub]
    dsimp only [a]
    ring
  have hzr (i : ι) (q : Input N) : (a i + L i q).re = α + 1 := by
    rw [hA']; simp [Complex.mul_re]
  have hzi (i : ι) (q : Input N) : (a i + L i q).im = w i.1 - q.1 i.2 := by
    rw [hA']; simp [Complex.mul_im]
  have hGamma (i : ι) : ContDiff ℝ ∞ (f i) := by
    have hop (q : Input N) : a i + L i q ∈ {z : ℂ | 0 < z.re} := by
      simp [hzr, show 0 < α + 1 by positivity]
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    exact contDiffOn_univ.mp ((contDiffOn_gamma_positive.restrict_scalars ℝ).comp
      ((contDiff_const.add (L i).contDiff).contDiffOn)
      (fun q _ => hop q))
  let W (i : ι) := D * (1 + ‖w‖)^M * Real.exp (-Real.pi * |w i.1| / 2)
  have hb (i : ι) (l : ℕ) (hl : l ≤ k) : ‖iteratedFDeriv ℝ l (f i) p‖ ≤ W i := by
    have hLnorm : ‖L i‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro q
      rw [hL, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
      simpa only [one_mul] using (norm_le_pi_norm q.1 i.2).trans (norm_fst_le q)
    refine (jTest_norm_iteratedFDeriv_gamma (L i) hLnorm
      (fun q => by simp [hL, Complex.mul_re]) _ (by simp [a, Complex.mul_re]; positivity) p l).trans ?_
    refine (hΓ l hl _ (by rw [hzr]; linarith only [hα]) (by rw [hzr]; linarith only [hα'])).trans ?_
    rw [hzi]
    exact gamma_shift_compact_bound A M hA.le (le_max_left 0 B)
      ((norm_le_pi_norm p.1 i.2).trans ((norm_fst_le p).trans ((hB p hp).trans (le_max_right _ _)))) (norm_le_pi_norm w i.1)
  let ℓ : (Input N) →L[ℝ] ℝ := trace w • ContinuousLinearMap.snd ℝ (TodaState N) ℝ
  have hℓ q : ℓ q = q.2 * trace w := by simp [ℓ, smul_eq_mul, mul_comm]
  have hℓn : ‖ℓ‖ ≤ n * ‖w‖ := by
    have ht : |trace w| ≤ n * ‖w‖ := by
      unfold trace
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin (N + 2), ‖w‖ :=
          Finset.sum_le_sum fun i _ => norm_le_pi_norm w i
        _ = _ := by simp [n, nsmul_eq_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    rw [hℓ, norm_mul, mul_comm (n * ‖w‖) ‖q‖]
    exact mul_le_mul (norm_snd_le q) ht (abs_nonneg _) (by positivity)

  -- The two extra product factors are the time phase and the compact test.
  let g : Option (Option ι) → Input N → ℂ
    | none => fun q => Complex.exp (Complex.I * Complex.ofRealCLM (ℓ q))
    | some none => H
    | some (some i) => f i
  let V : Option (Option ι) → ℝ
    | none => (n * (1 + ‖w‖)) ^ k
    | some none => T
    | some (some i) => W i
  have hg (i : I) : ContDiff ℝ ∞ (g i) := by
    change Option (Option ι) at i
    rcases i with _ | (_ | i)
    · unfold g; fun_prop
    · exact hH
    · exact hGamma i
  have hV i l (hl : l ≤ k) : ‖iteratedFDeriv ℝ l (g i) p‖ ≤ V i := by
    rcases i with _ | (_ | i)
    · have hn : 1 ≤ n := by unfold n; linarith only [Nat.cast_nonneg (α := ℝ) N]
      have hW : 1 ≤ n * (1 + ‖w‖) := one_le_mul_of_one_le_of_one_le hn (le_add_of_nonneg_right (norm_nonneg _))
      have hnorm : ‖ℓ‖ ≤ n * (1 + ‖w‖) := hℓn.trans (by rw [mul_add, mul_one]; exact le_add_of_nonneg_left (by positivity))
      exact (jTest_norm_iteratedFDeriv_phase ℓ p l).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans (pow_le_pow_right₀ hW hl))
    · exact (hE l p hp).trans ((le_max_right _ _).trans ((Finset.single_le_sum
        (fun l _ => le_max_left 0 (E l)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
        (le_add_of_nonneg_left zero_le_one)))
    · exact hb i l hl
  have hprod : (fun q : Input N =>
      H q * gammaProduct (α + 1) w q.1 * Complex.exp (Complex.I * ↑(q.2 * trace w))) =
      fun q => ∏ i, g i q := by
    funext q
    simp only [Fintype.prod_option, g, Complex.ofRealCLM_apply, hℓ]
    unfold gammaProduct
    rw [← Finset.prod_product', Finset.univ_product_univ]
    have he := Finset.prod_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun i _ => congrArg Complex.Gamma (hA' i q))
    rw [show (fun i : ι => f i q) = (fun i => Complex.Gamma (a i + L i q)) from rfl, he]
    ring
  rw [hprod]
  have hdir : ‖(fun _ : Fin (N + 1) => (1 : ℝ), (0 : ℝ))‖ ≤ 1 := by
    simp [Prod.norm_def, pi_norm_const]
  have hV₀ (i : I) : 0 ≤ V i := (norm_nonneg _).trans (hV i 0 (Nat.zero_le k))
  refine (jTest_norm_differentiatedAmplitude (contDiff_prod fun i _ => hg i) hdir k p
    (C := C * ∏ i, V i) fun j hj => ?_).trans_eq ?_
  · refine (norm_iteratedFDeriv_prod_le (u := Finset.univ) (f := g) (fun i _ => hg i)
      (n := j) (by simp)).trans ?_
    calc
      _ ≤ ∑ m ∈ (Finset.univ : Finset I).sym j, ((m : Multiset I).countPerms : ℝ) * ∏ i, V i :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun _ _ => norm_nonneg _) (fun i _ => hV i _
            ((Multiset.count_le_card _ _).trans (m.2.le.trans hj)))) (by positivity)
      _ = P j * ∏ i, V i := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (f := P) (fun l _ => by unfold P; positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one))
        (Finset.prod_nonneg fun i _ => hV₀ i)
  · -- Each output coordinate contributes the same decay factor for every input index.
    have hS : (∑ i : ι, -Real.pi * |w i.1| / 2) =
        -Real.pi * (N + 1 : ℝ) * (∑ i, |w i|) / 2 := by
      unfold ι
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [show ∀ x : ℝ, (↑(N + 1) : ℝ) * (-Real.pi * x / 2) =
        (-Real.pi * (N + 1 : ℝ) / 2) * x by push_cast; intro x; ring]
      rw [← Finset.mul_sum]
      ring
    change 2 ^ k * (C * ∏ i : Option (Option ι), V i) = _
    simp only [Fintype.prod_option, V, W, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ← Real.exp_sum, hS, mul_pow, pow_add]
    ring

end

end PathLaws.Whittaker
