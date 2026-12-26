module

public import PathLaws.Whittaker.JBoundaryAux
public import PathLaws.Whittaker.CauchyFull
import all PathLaws.Whittaker.JTest
import all PathLaws.Whittaker.SBoundaryAux
import all PathLaws.Whittaker.CauchyFull
import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

open MeasureTheory Set Filter
open PathLaws.Polymer.OCY
open scoped BigOperators Topology ContDiff

namespace PathLaws.Whittaker

noncomputable section

/-- The regulator, first spectral row and two times in the pairing of Astra (25). -/
abbrev JPairParameter (N : ℕ) := ℝ × TodaState N × ℝ × ℝ

/-- The test and shifted-Gamma factors of the smooth amplitude in Astra (25). -/
def jPairBase {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (p : JPairParameter N) (d : TodaState N) : ℂ :=
  let b := p.2.1
  let b' := b + d
  let t := p.2.2.1
  let t' := p.2.2.2
  R (b, t) * star (R (b', t')) *
    ↑(vandermonde b * r b * (vandermonde b' * r b')) *
      gammaProduct (1 + 2 * p.1) b' b

/-- The smooth amplitude of Astra (25) in the difference variable after Gamma recurrence
and Cauchy determinant expansion. The scalar beta density belongs to the outer pairing. -/
def jPairAmplitude {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (L : ℝ) (p : JPairParameter N) (d : TodaState N) : ℂ :=
  jPairBase R r p d * jAmp N L p.1 p.2.1 (p.2.1 + d) (p.2.2.1 - p.2.2.2)

@[local fun_prop] private theorem contDiff_ofReal_jPair : ContDiff ℝ ∞ Complex.ofReal :=
  Complex.ofRealCLM.contDiff

private theorem contDiffOn_jPairAmplitude {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) (L : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (jPairAmplitude R r L))
      {x | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1} ∧
    ContDiffOn ℝ ∞ (Function.uncurry (jPairBase R r))
      {x : JPairParameter N × TodaState N | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1} := by
  let X := JPairParameter N × TodaState N
  let S : Set X := {x | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1}
  let α (x : X) := x.1.1
  let b (x : X) := x.1.2.1
  let b' (x : X) := x.1.2.1 + x.2
  let u (x : X) := x.1.2.2.1 - x.1.2.2.2
  have hco : ContDiff ℝ ∞ (fun x : X => Real.log (2 * Real.cosh (u x / 2))) := by
    refine ContDiff.log (by dsimp [u]; fun_prop) fun x => ?_
    exact ne_of_gt (mul_pos two_pos (Real.cosh_pos (u x / 2)))
  have htest := hR.2.1
  have hv : ContDiff ℝ ∞ (fun a : TodaState N => vandermonde a) := by unfold vandermonde; fun_prop
  have hΓ (f : X → ℂ) (hf : ContDiff ℝ ∞ f) (hf' : ∀ x ∈ S, 0 < (f x).re) :
      ContDiffOn ℝ ∞ (Complex.Gamma ∘ f) S := by
    intro x hx
    exact ((contDiffAt_gamma_positive (hf' x hx)).comp x hf.contDiffAt).contDiffWithinAt
  have hplus (j : Fin (N + 1)) :
      ContDiffOn ℝ ∞ (fun x : X => Complex.Gamma (↑(L + α x) + Complex.I * b' x j)) S := by
    refine hΓ _ (by dsimp [α, b', X]; fun_prop) fun x hx => ?_
    have h := hx.1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self, add_zero]
    change -L < α x at h
    linarith only [h]
  have hminus (j : Fin (N + 1)) :
      ContDiffOn ℝ ∞ (fun x : X => Complex.Gamma (↑(L + α x) - Complex.I * b x j)) S := by
    refine hΓ _ (by dsimp [α, b]; fun_prop) fun x hx => ?_
    have h := hx.1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self, sub_zero]
    change -L < α x at h
    linarith only [h]
  have hshift (j k : Fin (N + 1)) :
      ContDiffOn ℝ ∞ (fun x : X => Complex.Gamma
        (↑(1 + 2 * α x) + Complex.I * ↑(b' x j - b x k))) S := by
    refine hΓ _ (by dsimp [α, b', b, X]; fun_prop) fun x hx => ?_
    have h := hx.2
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self, add_zero]
    change -(1 / 2 : ℝ) < α x at h
    linarith only [h]
  have hpow (c : ℂ) (v : ℝ) :
      ((2 * Real.cosh (v / 2) : ℝ) : ℂ)^c =
        Complex.exp ((Real.log (2 * Real.cosh (v / 2)) : ℂ) * c) := by
    have hp : 0 < 2 * Real.cosh (v / 2) := mul_pos two_pos (Real.cosh_pos _)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le]
  have hamp : ContDiffOn ℝ ∞ (fun x : X => jAmp N L (α x) (b x) (b' x) (u x)) S := by
    unfold jAmp
    simp_rw [hpow]
    have hphase : ContDiff ℝ ∞ (fun x : X => Complex.exp
        (Complex.I * ↑(u x / 2 * (trace (b x) + trace (b' x))))) := by
      dsimp [trace, u, b, b', X]
      fun_prop
    have hpower : ContDiff ℝ ∞ (fun x : X => Complex.exp
        ((Real.log (2 * Real.cosh (u x / 2)) : ℂ) *
          (-↑(2 * (N + 1 : ℝ) * α x) - Complex.I * ↑(trace (b' x) - trace (b x))))) := by
      dsimp only [α, b, b', trace, X]
      fun_prop
    exact (hphase.contDiffOn.mul hpower.contDiffOn).mul
      (contDiffOn_prod fun j _ => ((hminus j).mul (hplus j)).div_const _)
  have hγ : ContDiffOn ℝ ∞ (fun x : X => gammaProduct (1 + 2 * α x) (b' x) (b x)) S :=
    contDiffOn_prod fun j _ => contDiffOn_prod fun k _ => hshift j k
  have hleft : ContDiff ℝ ∞ (fun x : X => R (b x, x.1.2.2.1)) :=
    htest.comp (by dsimp [b]; fun_prop)
  have hright : ContDiff ℝ ∞ (fun x : X => star (R (b' x, x.1.2.2.2))) :=
    Complex.conjCLE.contDiff.comp (htest.comp (by dsimp [b']; fun_prop))
  have hb : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  have hb' : ContDiff ℝ ∞ b' := by dsimp [b']; fun_prop
  have hdensity : ContDiff ℝ ∞ (fun x : X =>
      ((vandermonde (b x) * r (b x) * (vandermonde (b' x) * r (b' x)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((hv.comp hb).mul (hr.comp hb)).mul ((hv.comp hb').mul (hr.comp hb')))
  have hbase := ((hleft.mul hright).mul hdensity).contDiffOn.mul hγ
  exact ⟨hbase.mul hamp, hbase⟩

private theorem tsupport_jPairAmplitude {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (r : TodaState N → ℝ) (L : ℝ) (p : JPairParameter N) {A : ℝ}
    (hA : tsupport R ⊆ Metric.closedBall 0 A) :
    tsupport (jPairAmplitude R r L p) ⊆ Metric.closedBall 0 (2 * A) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro d hd
  have hb : R (p.2.1, p.2.2.1) ≠ 0 := by
    intro h
    exact hd (by simp [jPairAmplitude, jPairBase, h])
  have hb' : R (p.2.1 + d, p.2.2.2) ≠ 0 := by
    intro h
    exact hd (by simp [jPairAmplitude, jPairBase, h])
  have h₁ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R hb))
  have h₂ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R hb'))
  simp only [sub_zero] at h₁ h₂
  have hb₁ := (norm_fst_le (p.2.1, p.2.2.1)).trans h₁
  have hb₂ := (norm_fst_le (p.2.1 + d, p.2.2.2)).trans h₂
  rw [mem_closedBall_iff_norm, sub_zero]
  calc
    ‖d‖ = ‖p.2.1 + d - p.2.1‖ := by rw [add_comm p.2.1 d, add_sub_cancel_right]
    _ ≤ ‖p.2.1 + d‖ + ‖p.2.1‖ := norm_sub_le _ _
    _ ≤ 2 * A := by linarith only [hb₁, hb₂]

private theorem isOpen_jPairParameter (N : ℕ) (L : ℝ) :
    IsOpen {x : JPairParameter N × TodaState N | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1} :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst))

private theorem jPairAmplitude_slice_smooth {N : ℕ} {R : TodaState N × ℝ → ℂ}
    (hR : productTest N R) {r : TodaState N → ℝ} (hr : ContDiff ℝ ∞ r)
    {L : ℝ} (hL : 0 < L) (p : JPairParameter N) (hp : 0 ≤ p.1) :
    ContDiff ℝ ∞ (jPairAmplitude R r L p) := by
  rw [← contDiffOn_univ]
  refine (contDiffOn_jPairAmplitude R hR r hr L).1.comp
    (contDiffOn_const.prodMk contDiffOn_id) fun d _ => ?_
  exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hL) hp, lt_of_lt_of_le (by norm_num) hp⟩

private theorem jPairAmplitude_uniform_derivatives {N : ℕ} {R : TodaState N × ℝ → ℂ}
    (hR : productTest N R) {r : TodaState N → ℝ} (hr : ContDiff ℝ ∞ r)
    {L : ℝ} (hL : 0 < L) {A : ℝ} (hA : tsupport R ⊆ Metric.closedBall 0 A)
    {K : Set (JPairParameter N)} (hK : IsCompact K) (hK₀ : ∀ p ∈ K, 0 ≤ p.1) (k : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ d, ‖iteratedFDeriv ℝ k (jPairAmplitude R r L p) d‖ ≤ C := by
  let X := JPairParameter N × TodaState N
  let U : Set X := {x | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1}
  let f : X → ℂ := Function.uncurry (jPairAmplitude R r L)
  have hU : IsOpen U := isOpen_jPairParameter N L
  have hf : ContDiffOn ℝ ∞ f U := (contDiffOn_jPairAmplitude R hR r hr L).1
  have hKU : K ×ˢ Metric.closedBall 0 (2 * A) ⊆ U := fun x hx =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hL) (hK₀ x.1 hx.1),
      lt_of_lt_of_le (by norm_num) (hK₀ x.1 hx.1)⟩
  -- The unrestricted derivative in all variables is bounded on the supporting product compact.
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : TodaState N) (2 * A))).bddAbove_image
    ((ContinuousOn.continuousOn_iteratedFDeriv hf hU (by simp : (k : WithTop ℕ∞) ≤ ∞)).norm.mono hKU)
  refine ⟨max C 0, fun p hp d => ?_⟩
  by_cases hd : d ∈ Metric.closedBall 0 (2 * A)
  · let e : TodaState N →L[ℝ] X := ContinuousLinearMap.inr ℝ (JPairParameter N) (TodaState N)
    have he (u : TodaState N) : (p, 0) + e u = (p, u) := by
      change (p, 0) + (0, u) = (p, u)
      simp
    have h := norm_iteratedFDeriv_j_affine hU hf (p, 0) e d (he d ▸ hKU ⟨hp, hd⟩) k
    simp_rw [he] at h
    refine h.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _))).trans ?_)
    exact (hC (mem_image_of_mem _ (show (p, d) ∈ K ×ˢ Metric.closedBall 0 (2 * A) from
      ⟨hp, hd⟩))).trans (le_max_left _ _)
  · have hs := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := jPairAmplitude R r L p) k).trans
      (tsupport_jPairAmplitude R r L p hA)
    rw [image_eq_zero_of_notMem_tsupport (fun h => hd (hs h)), norm_zero]
    exact le_max_right _ _

/-- The lower difference-row integral has the orthant boundary of Astra (17) at
fixed cutoff in (25), with compact support and uniform derivative bounds for the
actual Gamma amplitude. -/
theorem j_pair_cauchy_boundary {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) (L : ℝ)
    (hL : 0 < L) (b : TodaState N) (t t' : ℝ) :
    ∃ hi : ∀ v, Integrable (boundaryFourierIntegrand (jPairAmplitude R r L (0, b, t, t')) v),
      let B₀ := jPairAmplitude R r L (0, b, t, t')
      let f := fun (α : ℝ) (d : TodaState N) =>
        jPairAmplitude R r L (α, b, t, t') d * ∏ j, ((↑(2 * α) : ℂ) + Complex.I * d j)⁻¹
      Integrable (boundaryFourier B₀ hi) ∧
        (∀ α > 0, Integrable (f α)) ∧
        Tendsto (fun α => ∫ d, f α d) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ v in {v : TodaState N | ∀ j, 0 ≤ v j}, boundaryFourier B₀ hi v)) := by
  obtain ⟨A, hA⟩ := hR.1.isBounded.subset_closedBall (0 : TodaState N × ℝ)
  let K : Set (JPairParameter N) := Icc (0 : ℝ) 1 ×ˢ {(b, t, t')}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  let U : Set (JPairParameter N × TodaState N) := {x | -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1}
  have hU : IsOpen U := isOpen_jPairParameter N L
  have hAcont : ContDiffOn ℝ ∞ (Function.uncurry (jPairAmplitude R r L)) U :=
    (contDiffOn_jPairAmplitude R hR r hr L).1
  -- The compact family includes zero regulator, and every Gamma argument stays in its
  -- positive-real-part domain on an open neighborhood.
  let I := Icc (0 : ℝ) 1
  let I₀ : I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let l : Filter I := comap Subtype.val (𝓝[>] (0 : ℝ))
  let B (α : I) := jPairAmplitude R r L (α, b, t, t')
  have hF (α : I) : ContDiff ℝ ∞ (B α) :=
    jPairAmplitude_slice_smooth hR hr hL (α, b, t, t') α.property.1
  have hsup (α : I) : tsupport (B α) ⊆ Metric.closedBall 0 (2 * A) :=
    tsupport_jPairAmplitude R r L (α, b, t, t') hA
  have hderiv (k : ℕ) : ∃ C : ℝ, ∀ α : I, ∀ d, ‖iteratedFDeriv ℝ k (B α) d‖ ≤ C := by
    obtain ⟨C, hC⟩ := jPairAmplitude_uniform_derivatives hR hr hL hA hK
      (fun p hp => hp.1.1) k
    exact ⟨C, fun α d => hC (α, b, t, t') ⟨α.property, rfl⟩ d⟩
  have hval : Tendsto (Subtype.val : I → ℝ) l (𝓝[>] (0 : ℝ)) := tendsto_comap
  have hpos : ∀ᶠ α : I in l, 0 < 2 * α.val :=
    (hval.eventually self_mem_nhdsWithin).mono fun _ h => mul_pos two_pos h
  have hzero : Tendsto (fun α : I => 2 * α.val) l (𝓝 0) := by
    simpa only [mul_zero] using (hval.mono_right nhdsWithin_le_nhds).const_mul 2
  have hpoint (d : TodaState N) : Tendsto (fun α : I => B α d) l (𝓝 (B I₀ d)) := by
    have hu : ((0, b, t, t'), d) ∈ U := ⟨neg_lt_zero.mpr hL, by norm_num⟩
    have hc : ContinuousAt (fun α : ℝ => jPairAmplitude R r L (α, b, t, t') d) 0 :=
      ((hAcont.continuousOn.continuousAt (hU.mem_nhds hu)).comp
        (f := fun α : ℝ => ((α, b, t, t'), d)) (by fun_prop))
    exact hc.tendsto.comp (hval.mono_right nhdsWithin_le_nhds)
  obtain ⟨hi, hfi, _, hlim⟩ := tendsto_cauchy_full_boundary_family l
    (isCompact_closedBall 0 (2 * A)) B I₀ hF hsup hderiv hpoint
    (fun α : I => 2 * α.val) hpos hzero 0
  refine ⟨hi I₀, hfi I₀, ?_, ?_⟩
  · intro α hα
    -- Absolute convergence holds at every positive regulator, even outside the limiting window.
    let Bα := jPairAmplitude R r L (α, b, t, t')
    have hc : HasCompactSupport Bα :=
      (isCompact_closedBall (0 : TodaState N) (2 * A)).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_jPairAmplitude R r L (α, b, t, t') hA)
    have hs : ContDiff ℝ ∞ Bα := jPairAmplitude_slice_smooth hR hr hL _ hα.le
    obtain ⟨_, _, hC, _⟩ := cauchy_full_boundary (N + 1) Bα hc hs
    simpa only [Bα, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      (hC 0).1 (2 * α) (mul_pos two_pos hα)
  · have hmap : map (Subtype.val : I → ℝ) l = 𝓝[>] (0 : ℝ) := by
      rw [map_comap_of_mem (show Set.range (Subtype.val : I → ℝ) ∈ 𝓝[>] (0 : ℝ) from ?_)]
      exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun α hα => ⟨⟨α, hα.1.le, hα.2⟩, rfl⟩
    rw [← hmap, tendsto_map'_iff]
    simpa only [B, I₀, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      neg_zero, Function.comp_def] using hlim

private theorem jPairAmplitude_perm {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hr : ∀ b, rho b = vandermonde b ^ 2 * r b)
    (L α : ℝ) (b c : TodaState N) (t t' : ℝ) (σ : Equiv.Perm (Fin (N + 1))) :
    jPairAmplitude R r L (α, b, t, t') ((fun j => c (σ j)) - b) =
      (σ.sign : ℂ) * jPairAmplitude R r L (α, b, t, t') (c - b) := by
  have hv : vandermonde (fun j => c (σ j)) * r (fun j => c (σ j)) =
      (σ.sign : ℝ) * (vandermonde c * r c) := by
    cases N with
    | zero =>
        have h : σ = 1 := Equiv.ext fun j => by fin_cases j; exact Fin.eq_zero _
        simp [h]
    | succ N => exact vandermonde_mul_smoothFactor_perm r hr c σ
  have htr : trace (fun j => c (σ j)) = trace c := Equiv.sum_comp σ c
  have hAmp : jAmp N L α b (fun j => c (σ j)) (t - t') =
      jAmp N L α b c (t - t') := by
    unfold jAmp
    rw [htr]
    simp only [mul_div_assoc, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun j : Fin (N + 1) => Complex.Gamma
      (↑(L + α) + Complex.I * c j) / Complex.Gamma L ^ 2)]
  simp only [jPairAmplitude, jPairBase, add_sub_cancel, hR.2.2 σ c t', hv, hAmp, gammaProduct_first_perm]
  push_cast
  ring

/-- Gamma recurrence and `cauchy_determinant` reduce every permutation term of the
positive-regulator pairing in Astra (25) to the same difference-row integral.
The factorial counts those equal terms. -/
theorem integral_j_pair_cauchy {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hrS : ContDiff ℝ ∞ r)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) (L α : ℝ) (hL : 0 < L) (hα : 0 < α)
    (b : TodaState N) (t t' : ℝ) :
    let Q := fun c : TodaState N => R (b, t) * star (R (c, t')) *
      ↑(rho b * rho c) * jAmp N L α b c (t - t') * gammaProduct (2 * α) c b
    let f := fun d : TodaState N => jPairAmplitude R r L (α, b, t, t') d *
      ∏ j, ((↑(2 * α) : ℂ) + Complex.I * d j)⁻¹
    Integrable Q ∧ Integrable f ∧ (∫ c, Q c) = ((N + 1).factorial : ℂ) * ∫ d, f d := by
  classical
  intro Q f
  let ε := 2 * α
  have hε : 0 < ε := mul_pos two_pos hα
  let A (c : TodaState N) := jPairAmplitude R r L (α, b, t, t') (c - b)
  let D (c : TodaState N) := A c * ∏ j, traceCauchy ε (c j - b j)
  have hf : Integrable f := (j_pair_cauchy_boundary R hR r hrS L hL b t t').choose_spec.2.1 α hα
  have he (c : TodaState N) : D c = f (c - b) := rfl
  let e := MeasurableEquiv.addRight (-b)
  have hme : MeasurePreserving e volume volume := measurePreserving_add_right volume (-b)
  have hD : Integrable D := by
    change Integrable (fun c => D c)
    simp_rw [he, sub_eq_add_neg]
    exact hme.integrable_comp_of_integrable hf
  have htranslate : ∫ c, D c = ∫ d, f d := by
    simp_rw [he, sub_eq_add_neg]
    exact hme.integral_comp' f
  -- Recurrence supplies the linear denominators for the Cauchy determinant.
  have hdet (c : TodaState N) :
      Q c = A c * (Matrix.of fun j k => traceCauchy ε (c k - b j)).det := by
    dsimp only [Q]
    rw [show (Matrix.of fun j k => traceCauchy ε (c k - b j)).det = _ from
      cauchy_determinant (N + 1) b c ε hε, gammaProduct_recurrence hε, hr b, hr c]
    simp only [A, jPairAmplitude, jPairBase, add_sub_cancel, traceCauchy, Finset.prod_inv_distrib]
    rw [Finset.prod_comm (f := fun j k => (ε : ℂ) + Complex.I * ↑(c j - b k))]
    rw [show ε + 1 = 1 + 2 * α by dsimp [ε]; ring]
    push_cast
    ring
  let π (σ : Equiv.Perm (Fin (N + 1))) := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => ℝ) σ
  have hπ (σ : Equiv.Perm (Fin (N + 1))) : MeasurePreserving (π σ) volume volume :=
    volume_measurePreserving_piCongrLeft _ σ
  have hterm (σ : Equiv.Perm (Fin (N + 1))) (c : TodaState N) :
      A c * ((σ.sign : ℂ) * ∏ j, traceCauchy ε (c j - b (σ j))) = D (π σ c) := by
    have hπapply : π σ c = fun j => c (σ.symm j) := by
      funext j
      change MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => ℝ) σ c j = _
      rw [← MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ c (σ.symm j), Equiv.apply_symm_apply]
    rw [hπapply]
    unfold D A
    rw [jPairAmplitude_perm R hR r hr]
    have hp := Equiv.prod_comp σ (fun j => traceCauchy ε (c (σ.symm j) - b j))
    simp only [Equiv.symm_apply_apply] at hp
    rw [← hp, show Equiv.Perm.sign σ.symm = σ.sign from Equiv.Perm.sign_inv σ]
    ring
  have hsum (c : TodaState N) : Q c = ∑ σ : Equiv.Perm (Fin (N + 1)), D (π σ c) := by
    simp only [hdet, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, hterm]
  have hint (σ : Equiv.Perm (Fin (N + 1))) : Integrable (fun c => D (π σ c)) :=
    (hπ σ).integrable_comp_of_integrable hD
  refine ⟨(integrable_finsetSum _ (fun σ _ => hint σ)).congr (ae_of_all _ fun c => (hsum c).symm),
    hf, ?_⟩
  -- Permuting the row preserves Lebesgue measure, so only the number of terms remains.
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun σ _ => hint σ)]
  simp_rw [fun σ : Equiv.Perm (Fin (N + 1)) => (hπ σ).integral_comp' D]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    htranslate]

/-- The order (N+2) tail of `boundary_fourier_uniform_tail` gives a single
integrable frequency majorant on every compact parameter set at fixed cutoff
in Astra (25). The majorant controls the positive-regulator integrals as well. -/
theorem j_pair_cauchy_uniform_bound {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) (L : ℝ)
    (hL : 0 < L) {K : Set (JPairParameter N)} (hK : IsCompact K) (hK₀ : ∀ p ∈ K, 0 ≤ p.1) :
    ∃ C > 0, ∀ p ∈ K, 0 < p.1 →
      let f := fun d : TodaState N => jPairAmplitude R r L p d *
        ∏ j, ((↑(2 * p.1) : ℂ) + Complex.I * d j)⁻¹
      Integrable f ∧ ‖∫ d, f d‖ ≤ C := by
  obtain ⟨A, hA⟩ := hR.1.isBounded.subset_closedBall (0 : TodaState N × ℝ)
  let B (p : K) := jPairAmplitude R r L p
  have hB (p : K) : ContDiff ℝ ∞ (B p) :=
    jPairAmplitude_slice_smooth hR hr hL p (hK₀ p p.property)
  have hsup (p : K) := tsupport_jPairAmplitude R r L p hA
  have hderiv (k : ℕ) : ∃ C : ℝ, ∀ p : K, ∀ d, ‖iteratedFDeriv ℝ k (B p) d‖ ≤ C := by
    obtain ⟨C, hC⟩ := jPairAmplitude_uniform_derivatives hR hr hL hA hK hK₀ k
    exact ⟨C, fun p => hC p p.property⟩
  obtain ⟨hi, htail⟩ := boundary_fourier_uniform_tail (N + 1) _ (isCompact_closedBall 0 _)
    B hB hsup hderiv
  obtain ⟨D, hD, htail⟩ := htail (N + 2)
  let g (v : TodaState N) := D * (1 + ‖v‖) ^ (-((N + 2 : ℕ) : ℝ))
  have hg : Integrable g := by
    refine Integrable.const_mul ?_ D
    apply integrable_one_add_norm
    rw [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self (N + 1)
  let S : Set (TodaState N) := {v | ∀ j, 0 ≤ v j}
  refine ⟨1 + ∫ v in S, g v,
    add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => by dsimp [g]; positivity),
    fun p hp hpos => ?_⟩
  let q : K := ⟨p, hp⟩
  have hb : Integrable (B q) := (hB q).continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall (0 : TodaState N) (2 * A)).of_isClosed_subset (isClosed_tsupport _) (hsup q))
  obtain ⟨h, _, he⟩ := regulated_orthant (B q) (hi q) (hB q).continuous hb 0 (2 * p.1)
    (mul_pos two_pos hpos)
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero] at h he
  refine ⟨h, ?_⟩
  change ‖∫ d, B q d * ∏ j, ((↑(2 * p.1) : ℂ) + Complex.I * d j)⁻¹‖ ≤ _
  rw [he]
  refine (norm_integral_le_of_norm_le hg.integrableOn ?_).trans (le_add_of_nonneg_left zero_le_one)
  refine (ae_restrict_mem (isClosed_Ici (a := 0)).measurableSet).mono fun v hv => ?_
  have hs : 0 ≤ trace (v + fun _ : Fin (N + 1) => (0 : ℝ)) :=
    Finset.sum_nonneg fun j _ => by simpa only [Pi.add_apply, add_zero, Pi.zero_apply] using hv j
  have hdamp : Real.exp (-(2 * p.1) * trace (v + fun _ : Fin (N + 1) => (0 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos]) hs)
  rw [norm_mul, Complex.norm_exp_ofReal]
  refine (mul_le_of_le_one_left (norm_nonneg _) hdamp).trans ?_
  simpa only [g, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖v‖), Real.rpow_natCast,
    zpow_neg, zpow_natCast] using htail q v

/-- At fixed (L), the regulator limit in the lower pairing of Astra (25) passes
through the outer spectral row and the two times by the compact-support majorant
from `j_pair_cauchy_uniform_bound`. -/
theorem tendsto_j_pair_beta_integral {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) (L : ℝ) (hL : 0 < L) :
    ∃ (hi : ∀ (p : TodaState N × ℝ × ℝ) v,
        Integrable (boundaryFourierIntegrand (jPairAmplitude R r L (0, p)) v)),
    let S : Set (TodaState N) := {v | ∀ j, 0 ≤ v j}
    let f := fun (α : ℝ) (p : TodaState N × ℝ × ℝ) (d : TodaState N) =>
      jPairAmplitude R r L (α, p) d * ∏ j, ((↑(2 * α) : ℂ) + Complex.I * d j)⁻¹
    let F := fun (α : ℝ) (p : TodaState N × ℝ × ℝ) =>
      (jBeta L hL (p.2.1 - p.2.2) : ℂ) * ∫ d, f α p d
    let F₀ := fun p : TodaState N × ℝ × ℝ => (jBeta L hL (p.2.1 - p.2.2) : ℂ) *
      ∫ v in S, boundaryFourier (jPairAmplitude R r L (0, p)) (hi p) v
    (∀ α > 0, ∀ p, Integrable (f α p)) ∧
      (∀ p, Integrable (boundaryFourier (jPairAmplitude R r L (0, p)) (hi p))) ∧
      (∀ α > 0, Integrable (F α)) ∧ Integrable F₀ ∧
      Tendsto (fun α => ∫ p, F α p) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, F₀ p)) := by
  classical
  let P := TodaState N × ℝ × ℝ
  choose hi hFourier hf hpoint using fun p : P => j_pair_cauchy_boundary R hR r hr L hL p.1 p.2.1 p.2.2
  refine ⟨hi, ?_⟩
  intro S f F F₀
  obtain ⟨A, hA⟩ := hR.1.isBounded.subset_closedBall (0 : TodaState N × ℝ)
  let K := Metric.closedBall (0 : P) A
  have hK : IsCompact K := isCompact_closedBall _ _
  have hzero (p : P) (hp : p ∉ K) (α : ℝ) :
      jPairAmplitude R r L (α, p) = 0 := by
    have hR₀ : R (p.1, p.2.1) = 0 ∨ ∀ d : TodaState N, R (p.1 + d, p.2.2) = 0 := by
      by_cases h : R (p.1, p.2.1) = 0
      · exact Or.inl h
      · right
        intro d
        by_contra hd
        have hp₁ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R h))
        have hp₂ := mem_closedBall_iff_norm.mp (hA (subset_tsupport R hd))
        apply hp
        change p ∈ Metric.closedBall 0 A
        rw [mem_closedBall_iff_norm, sub_zero]
        change max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ≤ A
        simp only [sub_zero, Prod.norm_def, max_le_iff] at hp₁ hp₂
        exact max_le hp₁.1 (max_le hp₁.2 hp₂.2)
    funext d
    rcases hR₀ with h | h <;> simp [jPairAmplitude, jPairBase, h]
  have hFzero (α : ℝ) (p : P) (hp : p ∉ K) : F α p = 0 := by
    simp only [F, f, hzero p hp α, Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  have hb :
      Continuous (fun p : P => jBeta L hL (p.2.1 - p.2.2) : P → ℝ) := by
    unfold jBeta
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun p => Or.inl ?_)
    exact ne_of_gt (mul_pos two_pos (Real.cosh_pos _))
  have hFc (α : ℝ) (hα : 0 < α) : AEStronglyMeasurable (F α) volume := by
    have hAcont : Continuous (fun z : P × TodaState N => jPairAmplitude R r L (α, z.1) z.2) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have hh := (contDiffOn_jPairAmplitude R hR r hr L).1.continuousOn
      have hmem : ((α, z.1), z.2) ∈ {x : JPairParameter N × TodaState N |
          -L < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1} :=
        ⟨(neg_lt_zero.mpr hL).trans hα, (by norm_num : -(1 / 2 : ℝ) < 0).trans hα⟩
      exact (hh.continuousAt ((isOpen_jPairParameter N L).mem_nhds hmem)).comp
        (f := fun x : P × TodaState N => ((α, x.1), x.2)) (by fun_prop)
    have hc (j : Fin (N + 1)) :
        Continuous (fun z : P × TodaState N => ((↑(2 * α) : ℂ) + Complex.I * z.2 j)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun z hz => ?_
      have heq := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.zero_re] at heq
      linarith only [heq, hα]
    have hfcont : Continuous (fun z : P × TodaState N => f α z.1 z.2) :=
      hAcont.mul (continuous_finsetProd _ fun j _ => hc j)
    exact (((Complex.continuous_ofReal.comp hb).stronglyMeasurable).mul
      hfcont.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hlim (p : P) : Tendsto (fun α => F α p) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ p)) :=
    (hpoint p).const_mul _
  -- The family majorant is independent of the small positive regulator.
  have hmajor (a : ℝ) (ha : 0 < a) :
      ∃ C > 0, ∀ α ∈ Ioc (0 : ℝ) a, ∀ p, ‖F α p‖ ≤ K.indicator (fun _ => C) p := by
    obtain ⟨D, hD, hbound⟩ := j_pair_cauchy_uniform_bound R hR r hr L hL
      (isCompact_Icc.prod hK : IsCompact (Icc (0 : ℝ) a ×ˢ K)) (fun p hp => hp.1.1)
    obtain ⟨E, hE⟩ := hK.bddAbove_image hb.norm.continuousOn
    refine ⟨(1 + max E 0) * D, by positivity, fun α hα p => ?_⟩
    by_cases hp : p ∈ K
    · dsimp only [F]
      rw [indicator_of_mem hp, norm_mul, Complex.norm_real]
      have hβ : ‖jBeta L hL (p.2.1 - p.2.2)‖ ≤ E :=
        hE (mem_image_of_mem (fun p : P => ‖jBeta L hL (p.2.1 - p.2.2)‖) hp)
      have hβ' : ‖jBeta L hL (p.2.1 - p.2.2)‖ ≤ 1 + max E 0 :=
        (hβ.trans (le_max_left E 0)).trans (le_add_of_nonneg_left zero_le_one)
      have hD' : ‖∫ d, f α p d‖ ≤ D := (hbound (α, p) ⟨⟨hα.1.le, hα.2⟩, hp⟩ hα.1).2
      exact mul_le_mul hβ' hD' (norm_nonneg _) (by positivity)
    · rw [hFzero α p hp, norm_zero, indicator_of_notMem hp]
  have hCi (C : ℝ) : Integrable (K.indicator (fun _ => C)) :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet
  refine ⟨fun α hα p => hf p α hα, hFourier, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨C, _, hC⟩ := hmajor α hα
    exact (hCi C).mono'
      (hFc α hα) (ae_of_all _ (hC α ⟨hα, le_rfl⟩))
  · obtain ⟨C, _, hC⟩ := hmajor 1 zero_lt_one
    have hm : AEStronglyMeasurable F₀ volume := by
      let u : Filter {r : ℝ // 0 < r} := comap Subtype.val (𝓝[>] (0 : ℝ))
      have : NeBot u := (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
        (mem_of_superset self_mem_nhdsWithin fun x hx => ⟨⟨x, hx⟩, rfl⟩)
      exact aestronglyMeasurable_of_tendsto_ae u (fun α => hFc α α.property)
        (ae_of_all _ fun p => (hlim p).comp tendsto_comap)
    exact (hCi C).mono'
      hm (ae_of_all _ fun p => le_of_tendsto (hlim p).norm
        ((show ∀ᶠ α : ℝ in 𝓝[>] 0, α ∈ Ioc (0 : ℝ) 1 from
          Ioc_mem_nhdsGT zero_lt_one).mono fun α hα => hC α hα p))
  · obtain ⟨C, _, hC⟩ := hmajor 1 zero_lt_one
    exact tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => C)
      ((show ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α from self_mem_nhdsWithin).mono fun α hα => hFc α hα)
      ((show ∀ᶠ α : ℝ in 𝓝[>] 0, α ∈ Ioc (0 : ℝ) 1 from
          Ioc_mem_nhdsGT zero_lt_one).mono fun α hα => ae_of_all _ (hC α hα))
      (hCi C)
      (ae_of_all _ hlim)

/-- Lebesgue form of `j_weighted_norm` in Astra (25), with the integral of the
Cauchy determinant evaluated in the difference row. -/
theorem integral_j_weighted_cauchy {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hrS : ContDiff ℝ ∞ r)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) :
    ∃ hi : ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N),
      let W := fun w => jWeight N L hL w * ‖jTransform N R α hi w‖^2
      let F := fun p : TodaState N × ℝ × ℝ =>
        (jBeta L hL (p.2.1 - p.2.2) : ℂ) * ∫ d, jPairAmplitude R r L (α, p) d *
          ∏ j, ((↑(2 * α) : ℂ) + Complex.I * d j)⁻¹
      let Z : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
      Integrable W (sklyaninMeasure (N + 1)) ∧ Integrable F ∧
        ((∫ w, W w ∂sklyaninMeasure (N + 1)) : ℂ) =
          (((N + 1).factorial : ℂ) / (Z : ℂ)^2) * ∫ p, F p := by
  obtain ⟨hi, hW, hQ, heq⟩ := j_weighted_norm N R hR L α hL hα
  refine ⟨hi, hW, (tendsto_j_pair_beta_integral R hR r hrS L hL).choose_spec.2.2.1 α hα, ?_⟩
  let V := TodaState N
  let P := V × ℝ
  let Z : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  have hρ : Measurable (ENNReal.ofReal ∘ jTestDensity N) :=
    ENNReal.measurable_ofReal.comp (jTestDensity_smooth N).continuous.measurable
  let ρ (x : P × P) := ENNReal.ofReal (jTestDensity N x.1 * jTestDensity N x.2)
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp
    (((jTestDensity_smooth N).continuous.comp continuous_fst).mul
      ((jTestDensity_smooth N).continuous.comp continuous_snd)).measurable
  have hμ : (spectralProduct N).prod (spectralProduct N) = volume.withDensity ρ := by
    rw [spectralProduct_eq_withDensity, prod_withDensity hρ hρ, ← Measure.volume_eq_prod]
    congr 1; funext x; exact (ENNReal.ofReal_mul (jTestDensity_nonneg N x.1)).symm
  let e : ((V × ℝ × ℝ) × V) ≃ᵐ (P × P) :=
    ((MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl V)).trans
      MeasurableEquiv.prodAssoc).trans ((MeasurableEquiv.refl P).prodCongr MeasurableEquiv.prodComm)
  have hme : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id (volume : Measure P)).prod Measure.measurePreserving_swap).comp
      (volume_preserving_prodAssoc.comp
        (volume_preserving_prodAssoc.symm.prod (MeasurePreserving.id (volume : Measure V))))
  rw [hμ, integrable_withDensity_iff_integrable_smul' hρm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    at hQ
  rw [heq, hμ, integral_withDensity_eq_integral_toReal_smul hρm (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← hme.integral_comp' _, Measure.volume_eq_prod]
  have hprod := integral_prod _ (hme.integrable_comp_of_integrable hQ)
  simp only [Function.comp_apply] at hprod
  rw [hprod]
  have hsection (p : V × ℝ × ℝ) := (integral_j_pair_cauchy R hR r hrS hr L α hL hα p.1 p.2.1 p.2.2).2.2
  have he (x : (V × ℝ × ℝ) × V) : e x = ((x.1.1, x.1.2.1), (x.2, x.1.2.2)) := rfl
  have hρreal (x : P × P) : (ρ x).toReal = jTestDensity N x.1 * jTestDensity N x.2 :=
    ENNReal.toReal_ofReal (mul_nonneg (jTestDensity_nonneg _ _) (jTestDensity_nonneg _ _))
  simp only [he, hρreal, Complex.real_smul]
  simp only [jTestDensity]
  have hd (p : V × ℝ × ℝ) (c : V) :
      (((rho p.1 / Z) * (rho c / Z) : ℝ) : ℂ) *
        (R (p.1, p.2.1) * star (R (c, p.2.2)) * ↑(jBeta L hL (p.2.1 - p.2.2)) *
          jAmp N L α p.1 c (p.2.1 - p.2.2) * gammaProduct (2 * α) c p.1) =
      ((jBeta L hL (p.2.1 - p.2.2) : ℂ) / (Z : ℂ)^2) *
        (R (p.1, p.2.1) * star (R (c, p.2.2)) * ↑(rho p.1 * rho c) *
          jAmp N L α p.1 c (p.2.1 - p.2.2) * gammaProduct (2 * α) c p.1) := by
    push_cast
    ring
  conv_lhs => enter [2, p, 2, c]; exact hd p c
  conv_lhs => enter [2, p]; rw [integral_const_mul, hsection p]
  rw [← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun _ => by ring)

end

end PathLaws.Whittaker
