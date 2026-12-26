module

public import PathLaws.Whittaker.Measure
public import PathLaws.Whittaker.JTestAux
public import PathLaws.Whittaker.GustafsonAux
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

open MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped BigOperators ComplexInnerProductSpace ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace PathLaws.Whittaker

noncomputable section

/-- Gamma products in Astra (19) are continuous jointly in both spectral rows
when the regulator is positive, by `contDiffOn_gamma_positive`. -/
theorem continuous_gammaProduct {n m : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) => gammaProduct α p.1 p.2) := by
  unfold gammaProduct
  apply continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  let z (p : (Fin n → ℝ) × (Fin m → ℝ)) : ℂ := (α : ℂ) + Complex.I * ↑(p.1 i - p.2 j)
  have hz : Continuous z := by unfold z; fun_prop
  apply continuousOn_univ.mp
  exact contDiffOn_gamma_positive.continuousOn.comp hz.continuousOn (fun p _ => by simpa [z] using hα)

/-- The positive-regulator spectral slice in Astra (S) is absolutely integrable
for every spectral row and Fourier parameter. -/
theorem integrable_sliceIntegrand (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (α : ℝ) (hα : 0 < α)
    (w : TodaState N) (t : ℝ) :
    Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)) := by
  have : IsLocallyFiniteMeasure (sklyaninMeasure (N + 1)) :=
    ⟨fun a => ⟨Metric.closedBall a 1, Metric.closedBall_mem_nhds a zero_lt_one,
      (sklyanin_measure_properties (N + 1)).2.1 _ (isCompact_closedBall a 1)⟩⟩
  have hΓ : Continuous (fun a : TodaState (N + 1) => gammaProduct α w a) := by
    let e (a : TodaState (N + 1)) := (w, a)
    have he : Continuous e := continuous_const.prodMk continuous_id
    change Continuous ((fun p : TodaState N × TodaState (N + 1) => gammaProduct α p.1 p.2) ∘ e)
    exact (continuous_gammaProduct hα).comp he
  have hphase : Continuous (fun a : TodaState (N + 1) =>
      Complex.exp (Complex.I * ↑(t * trace a))) := by
    unfold trace
    fun_prop
  have hsupport : HasCompactSupport (sliceIntegrand N F α w t) := by
    unfold sliceIntegrand
    exact (hF.1.mul_left).mul_right
  exact ((hphase.mul hF.2.1.continuous).mul hΓ).integrable_of_hasCompactSupport hsupport

/-- Translation in the last coordinate of the inverse trace chart in Astra §7, (19). -/
def sliceTraceShear (N : ℕ) : (TodaState N × ℝ) ≃ᵐ (TodaState N × ℝ) where
  toFun := fun p => (p.1, p.2 - trace p.1)
  invFun := fun p => (p.1, p.2 + trace p.1)
  left_inv := fun p => by simp
  right_inv := fun p => by simp
  measurable_toFun := by
    change Measurable (fun p : TodaState N × ℝ => (p.1, p.2 - trace p.1))
    unfold trace
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : TodaState N × ℝ => (p.1, p.2 + trace p.1))
    unfold trace
    fun_prop

/-- The inverse trace chart in Astra §7, (19), with trace as the first coordinate. -/
def sliceTraceChart (N : ℕ) : (ℝ × TodaState N) ≃ᵐ TodaState (N + 1) :=
  MeasurableEquiv.prodComm.trans ((sliceTraceShear N).trans
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last (N + 1))).symm))

/-- The inverse trace chart has Jacobian one, as used in Astra §7, (19). -/
theorem measurePreserving_sliceTraceChart (N : ℕ) : MeasurePreserving (sliceTraceChart N) := by
  have hshear : MeasurePreserving (sliceTraceShear N) (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun p : TodaState N × ℝ => (p.1, p.2 - trace p.1))
      (volume.prod volume) (volume.prod volume)
    refine (MeasurePreserving.id (volume : Measure (TodaState N))).skew_product
      (g := fun b (s : ℝ) => s + (-trace b)) ?_
      (ae_of_all _ fun b => map_add_right_eq_self volume (-trace b))
    unfold trace
    fun_prop
  rw [Measure.volume_eq_prod]
  exact (((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (N + 1))).symm.comp
    Measure.measurePreserving_swap).comp hshear).comp Measure.measurePreserving_swap

/-- The trace chart in Astra §7, (19) preserves the free coordinates. -/
theorem sliceTraceChart_apply (N : ℕ) (s : ℝ) (b : TodaState N) :
    sliceTraceChart N (s, b) = Fin.snoc b (s - trace b) := by
  change Fin.insertNth (α := fun _ => ℝ) (Fin.last (N + 1)) (s - trace b) b = _
  exact Fin.insertNth_last' _ _

/-- The scalar variable of the trace chart in Astra §7, (19) is the sum of the row. -/
theorem trace_sliceTraceChart (N : ℕ) (s : ℝ) (b : TodaState N) :
    trace (sliceTraceChart N (s, b)) = s := by
  rw [sliceTraceChart_apply, trace, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact add_sub_cancel _ _

/-- The inverse chart in Astra §7, (19) is continuous. -/
theorem continuous_sliceTraceChart (N : ℕ) : Continuous (sliceTraceChart N) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [show ∀ p : ℝ × TodaState N, sliceTraceChart N p =
      Fin.snoc p.2 (p.1 - trace p.2) from fun p => sliceTraceChart_apply N p.1 p.2, Fin.snoc_last, trace] using
      (show Continuous (fun p : ℝ × TodaState N => p.1 - ∑ j, p.2 j) by fun_prop)
  · simpa only [show ∀ p : ℝ × TodaState N, sliceTraceChart N p =
      Fin.snoc p.2 (p.1 - trace p.2) from fun p => sliceTraceChart_apply N p.1 p.2, Fin.snoc_castSucc] using
      (show Continuous (fun p : ℝ × TodaState N => p.2 j) by fun_prop)

private theorem continuous_sliceTraceChart_symm (N : ℕ) : Continuous (sliceTraceChart N).symm := by
  have h (a : TodaState (N + 1)) :
      (sliceTraceChart N).symm a = (trace a, fun j => a j.castSucc) := by
    apply (sliceTraceChart N).injective
    rw [MeasurableEquiv.apply_symm_apply, sliceTraceChart_apply, trace, Fin.sum_univ_castSucc]
    have he : (∑ i : Fin (N + 1), a i.castSucc) + a (Fin.last (N + 1)) -
        trace (fun j => a j.castSucc) = a (Fin.last (N + 1)) := by
      unfold trace
      ring
    rw [he]
    exact (Fin.snoc_init_self a).symm
  rw [show (⇑(sliceTraceChart N).symm) = _ from funext h]
  unfold trace
  fun_prop

/-- Pullback of a compactly supported amplitude to the coordinates of Astra §7, (19)
retains compact support. -/
theorem hasCompactSupport_comp_sliceTraceChart {N : ℕ} {A : TodaState (N + 1) → ℂ}
    (hA : HasCompactSupport A) : HasCompactSupport (A ∘ sliceTraceChart N) := by
  apply ((hA.image (continuous_sliceTraceChart_symm N))).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ (hA.image (continuous_sliceTraceChart_symm N)).isClosed
  intro p hp
  exact ⟨sliceTraceChart N p, subset_tsupport _ hp, (sliceTraceChart N).symm_apply_apply p⟩

/-- Integrating out the free coordinates in Astra §7, (19) gives a continuous
compactly supported trace marginal with an absolutely integrable defining slice. -/
theorem slice_trace_marginal {N : ℕ} {A : ℝ × TodaState N → ℂ} (hA : Continuous A)
    (hK : HasCompactSupport A) :
    (∀ s, Integrable (fun b => A (s, b))) ∧
    Continuous (fun s => ∫ b, A (s, b)) ∧ HasCompactSupport (fun s => ∫ b, A (s, b)) := by
  -- Both projections of the support are compact.
  let K := Prod.snd '' tsupport A
  have hKc : IsCompact K := hK.image continuous_snd
  have hsub (s : ℝ) : Function.support (fun b => A (s, b)) ⊆ K :=
    fun b hb => ⟨(s, b), subset_tsupport _ hb, rfl⟩
  have hInt (s : ℝ) : Integrable (fun b => A (s, b)) :=
    (hA.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hKc.of_isClosed_subset isClosed_closure (closure_minimal (hsub s) hKc.isClosed))
  refine ⟨hInt, ?_, ?_⟩
  · have hfun (s : ℝ) : (∫ b, A (s, b)) = ∫ b in K, A (s, b) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb =>
        not_not.mp (fun h => hb (hsub s h))).symm
    simp only [hfun]
    exact continuous_parametric_integral_of_continuous (f := fun s b => A (s, b)) hA hKc
  · have hS : IsCompact (Prod.fst '' tsupport A) := hK.image continuous_fst
    apply hS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hS.isClosed
    intro s hs
    by_contra hm
    apply hs
    have he (b : TodaState N) : A (s, b) = 0 := by
      by_contra hb
      exact hm ⟨(s, b), subset_tsupport _ hb, rfl⟩
    simp only [he, integral_zero]

/-- On the integrable domain, the scalar L² transform agrees with the Fourier integral.
This follows the scalar auxiliary argument in RankOne.lean, used here for Astra §7, (19). -/
private theorem fourier_toLp_ae {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (fun x => Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f) x) =ᵐ[volume] 𝓕 f := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (h₂.toLp f)
  change (F : ℝ → ℂ) =ᵐ[volume] 𝓕 f
  -- Both representatives are locally integrable, so smooth compact tests determine them.
  have hcontinuous : Continuous (𝓕 f) := by
    have hf : MemLp f 1 := memLp_one_iff_integrable.mpr h₁
    rw [← Real.fourierTransform_toLp hf]
    exact (Real.Lp.fourierTransform (hf.toLp f)).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hcontinuous.locallyIntegrable
  intro φ hφsmooth hφcompact
  have hcompact : HasCompactSupport (Complex.ofRealCLM ∘ φ) :=
    hφcompact.comp_left rfl
  have hsmooth : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hcompact.toSchwartzMap hsmooth
  -- On Schwartz tests, the distributional transform moves Fourier onto the test.
  have hpair :
      ∫ x, ψ x • F x =
        ∫ x, (𝓕 ψ) x • (h₂.toLp f) x := by
    rw [← Lp.toTemperedDistribution_apply F ψ,
      ← Lp.toTemperedDistribution_apply (h₂.toLp f) (𝓕 ψ)]
    dsimp only [F]
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
  -- The absolutely integrable Fourier pairing gives the same identity for the integral.
  have hswap :
      ∫ x, ψ x • (𝓕 f) x = ∫ x, (𝓕 ψ) x • f x := by
    have hfubini := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (ν := (volume : Measure ℝ))
      Real.continuous_fourierChar continuous_inner h₁ ψ.integrable
    rw [flip_innerₗ] at hfubini
    change (∫ x, (𝓕 f) x • ψ x) = ∫ x, f x • (𝓕 ψ) x at hfubini
    simpa only [smul_eq_mul, mul_comm] using hfubini
  change (∫ x, ψ x • F x) = ∫ x, ψ x • (𝓕 f) x
  rw [hpair, hswap]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (fun z => (𝓕 ψ) x • z) hx)

/-- Scalar Fourier Plancherel in Astra §7, (19), at frequency `-t/(2π)`.
Both pairings are absolutely integrable. -/
theorem slice_fourier_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2) (hg₂ : MemLp g 2) :
    let c : ℝ := -(2 * Real.pi)⁻¹
    let u := fun t : ℝ => (𝓕 f) (c * t)
    let v := fun t : ℝ => (𝓕 g) (c * t)
    MemLp u 2 ∧ MemLp v 2 ∧ Integrable (fun t => u t * star (v t)) ∧
      Integrable (fun s => f s * star (g s)) ∧
      (∫ t, u t * star (v t)) = (↑(2 * Real.pi) : ℂ) * ∫ s, f s * star (g s) := by
  dsimp only
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let F := Lp.fourierTransformₗᵢ ℝ ℂ (hf₂.toLp f)
  let G := Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp g)
  have hF := fourier_toLp_ae hf hf₂
  have hG := fourier_toLp_ae hg hg₂
  have hF₂ : MemLp (𝓕 f) 2 := (Lp.memLp F).ae_eq hF
  have hG₂ : MemLp (𝓕 g) 2 := (Lp.memLp G).ae_eq hG
  have hscale (k : ℝ → ℂ) (hk : MemLp k 2) : MemLp (fun t => k (c * t)) 2 := by
    have hmeas : Measure.QuasiMeasurePreserving (fun t : ℝ => c * t) volume volume := by
      refine ⟨by fun_prop, ?_⟩
      rw [Real.map_volume_mul_left hc]
      exact Measure.smul_absolutelyContinuous
    exact (memLp_two_iff_integrable_sq_norm
      (hk.aestronglyMeasurable.comp_quasiMeasurePreserving hmeas)).2
      ((memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk |>.comp_mul_left' hc)
  have hpair {a b : ℝ → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
      Integrable (fun s => a s * star (b s)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hb.toLp b) (ha.toLp a)).congr
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with s hs ht
    rw [RCLike.inner_apply, hs, ht]
    rfl
  refine ⟨hscale _ hF₂, hscale _ hG₂, hpair (hscale _ hF₂) (hscale _ hG₂), hpair hf₂ hg₂, ?_⟩
  have hinner : (∫ y, (𝓕 f) y * star ((𝓕 g) y)) = ∫ y, f y * star (g y) := by
    calc
      (∫ y, (𝓕 f) y * star ((𝓕 g) y)) = ⟪G, F⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hF, hG] with y hy hz
        rw [RCLike.inner_apply, hy, hz]
        rfl
      _ = ⟪hg₂.toLp g, hf₂.toLp f⟫_ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map _ _
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with y hy hz
        rw [RCLike.inner_apply, hy, hz]
        rfl
  let k (y : ℝ) := (𝓕 f) y * star ((𝓕 g) y)
  change (∫ t, k (c * t)) = _
  rw [Measure.integral_comp_mul_left k c]
  change |c⁻¹| • (∫ y, (𝓕 f) y * star ((𝓕 g) y)) = _
  rw [hinner]
  simp [c, abs_of_pos (mul_pos two_pos Real.pi_pos), Complex.real_smul]


/-- The paired real Sklyanin weight in Astra (19) is nonnegative, by `gap_nonneg`. -/
theorem rho_nonneg_slice {n : ℕ} (a : Fin n → ℝ) : 0 ≤ rho a := by
  exact Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => GustafsonAux.gap_nonneg (a j - a i)

private theorem gamma_factor_decay (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C > 0, ∀ x : ℝ, ‖Complex.Gamma ((α : ℂ) + Complex.I * ↑x)‖ ≤
      C * Real.exp ((-Real.pi / 2 + δ) * |x|) := by
  obtain ⟨A, m, hA, hΓ⟩ := gamma_strip α α hα 0
  let D : ℝ := (m.factorial : ℝ) / δ^m * Real.exp δ
  refine ⟨A * D, mul_pos hA (by dsimp [D]; positivity), fun x => ?_⟩
  have hp : (1 + |x|)^m ≤ D * Real.exp (δ * |x|) := by
    have hb := Real.pow_div_factorial_le_exp (x := δ * (1 + |x|)) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at hb
    dsimp [D]
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_comm ((1 + |x|)^m)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hb
  have h := hΓ ((α : ℂ) + Complex.I * ↑x) (by simp) (by simp)
  simp only [iteratedDeriv_zero, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
    Complex.ofReal_re, zero_add] at h
  calc
    _ ≤ A * (D * Real.exp (δ * |x|)) * Real.exp (-Real.pi * |x| / 2) :=
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA.le) (Real.exp_nonneg _))
    _ = _ := by
      rw [show (-Real.pi / 2 + δ) * |x| = δ * |x| + -Real.pi * |x| / 2 by ring, Real.exp_add]
      ring

private theorem gamma_product_decay (N : ℕ) (α R δ : ℝ) (hα : 0 < α)
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ (w : TodaState N) (a : TodaState (N + 1)), ‖a‖ ≤ R →
      ‖gammaProduct α w a‖ ≤
        C * Real.exp (((N + 2 : ℝ) * (-Real.pi / 2 + δ)) * ∑ i, |w i|) := by
  obtain ⟨D, hD, hΓ⟩ := gamma_factor_decay α δ hα hδ
  let c := -Real.pi / 2 + δ
  let E := D * Real.exp (-c * R)
  have hE : 0 < E := mul_pos hD (Real.exp_pos _)
  refine ⟨(E ^ (N + 2)) ^ (N + 1), by positivity, fun w a ha => ?_⟩
  unfold gammaProduct
  have hrow (i : Fin (N + 1)) :
      ‖∏ j : Fin (N + 2), Complex.Gamma ((α : ℂ) + Complex.I * ↑(w i - a j))‖ ≤
        E ^ (N + 2) * Real.exp (((N + 2 : ℝ) * c) * |w i|) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ j : Fin (N + 2), E * Real.exp (c * |w i|) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        have haj : |a j| ≤ R := (norm_le_pi_norm a j).trans ha
        have hw := abs_sub_le (w i) (a j) 0
        simp only [sub_zero] at hw
        have hx : c * |w i - a j| ≤ -c * R + c * |w i| := by
          nlinarith only [mul_nonneg (show 0 ≤ -c by dsimp [c]; linarith only [hδπ])
            (show 0 ≤ |w i - a j| + R - |w i| by linarith only [hw, haj])]
        refine (hΓ _).trans ?_
        dsimp [E, c] at *
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hD.le
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    GustafsonShiftAux.gamma_rows_product_bound w _ (fun _ => E ^ (N + 2)) _ hrow

private theorem rho_exp_bound (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C > 0, ∀ w : TodaState N,
      rho w ≤ C * Real.exp (((Real.pi + δ) * (N + 1 : ℝ)) * ∑ i, |w i|) := by
  obtain ⟨D, _, hD⟩ := GustafsonShiftAux.pair_bounds hδ
  let q (w : TodaState N) (i j : Fin (N + 1)) :=
    GustafsonShiftAux.pairFactor (((w j - w i : ℝ) : ℂ) * Complex.I)
  have hq (w : TodaState N) (i j : Fin (N + 1)) :
      q w i j = (GustafsonAux.gap (w j - w i) : ℂ) := by
    dsimp only [q]
    generalize w j - w i = x
    simp only [ GustafsonShiftAux.pairFactor, GustafsonShiftAux.sineFactor,
      GustafsonAux.gap, Complex.ofReal_div, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    linear_combination (-(x : ℂ) * (Real.sinh (Real.pi * x) : ℂ) / (Real.pi : ℂ)) *
      Complex.I_mul_I
  refine ⟨(max 1 D ^ (N + 1)) ^ (N + 1), by positivity, fun w => ?_⟩
  have hb := GustafsonShiftAux.triangular_product_bound w (q w) (le_max_left 1 D)
    (show 0 ≤ Real.pi + δ by positivity) (fun i j _ => ?_)
  · simp only [hq, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs,
      Nat.cast_add, Nat.cast_one] at hb
    change |rho w| ≤ _ at hb
    exact (abs_of_nonneg (rho_nonneg_slice w)) ▸ hb
  · have h := (hD (((w j - w i : ℝ) : ℂ) * Complex.I) (by simp)).1
    refine h.trans ?_
    simp only [Complex.mul_I_im, Complex.ofReal_re, abs_sub_comm (w j) (w i)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- On bounded input rows, the product of the two regulated Gamma kernels and the
paired Sklyanin weight has the integrable exponential majorant used in Astra (19).
This is the compact-input form of `gamma_strip` and `triangular_product_bound`. -/
theorem slice_gamma_pair_decay (N : ℕ) (α β R : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > 0, Integrable (fun w : TodaState N => C * Real.exp (-(Real.pi / 2) * ∑ i, |w i|)) ∧
      ∀ (w : TodaState N) (a b : TodaState (N + 1)), ‖a‖ ≤ R → ‖b‖ ≤ R →
        rho w * (‖gammaProduct α w a‖ * ‖gammaProduct β w b‖) ≤
          C * Real.exp (-(Real.pi / 2) * ∑ i, |w i|) := by
  let δ := Real.pi / (8 * (N + 2 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδπ : δ ≤ Real.pi / 2 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) N])
  obtain ⟨A, hA, hAdecay⟩ := gamma_product_decay N α R δ hα hδ hδπ
  obtain ⟨B, hB, hBdecay⟩ := gamma_product_decay N β R δ hβ hδ hδπ
  obtain ⟨D, hD, hDdecay⟩ := rho_exp_bound N δ hδ
  refine ⟨D * (A * B), by positivity,
    GustafsonShiftAux.integrable_exp_sum _ (by positivity), fun w a b ha hb => ?_⟩
  let n : ℝ := N + 2
  have hrate : (Real.pi + δ) * (N + 1 : ℝ) + 2 * (n * (-Real.pi / 2 + δ)) ≤
      -(Real.pi / 2) := by
    have hδn : δ * n = Real.pi / 8 := by dsimp [δ, n]; field_simp
    dsimp [n] at hδn ⊢
    nlinarith only [hδn, hδ, Real.pi_pos]
  have hsum : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul (hDdecay w)
    (mul_le_mul (hAdecay w a ha) (hBdecay w b hb) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [show D * Real.exp (((Real.pi + δ) * (N + 1 : ℝ)) * ∑ i, |w i|) *
      (A * Real.exp ((n * (-Real.pi / 2 + δ)) * ∑ i, |w i|) *
        (B * Real.exp ((n * (-Real.pi / 2 + δ)) * ∑ i, |w i|))) =
      D * (A * B) *
        Real.exp (((Real.pi + δ) * (N + 1 : ℝ) + 2 * (n * (-Real.pi / 2 + δ))) *
          ∑ i, |w i|) by
      rw [show ((Real.pi + δ) * (N + 1 : ℝ) + 2 * (n * (-Real.pi / 2 + δ))) *
          (∑ i, |w i|) = (Real.pi + δ) * (N + 1 : ℝ) * (∑ i, |w i|) +
          ((n * (-Real.pi / 2 + δ)) * (∑ i, |w i|) +
            (n * (-Real.pi / 2 + δ)) * (∑ i, |w i|)) by ring,
        Real.exp_add, Real.exp_add]
      ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hsum))
    (by positivity)

end
end PathLaws.Whittaker
