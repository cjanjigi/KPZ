module

public import PathLaws.Whittaker.JBoundaryParts
import all PathLaws.Whittaker.JBoundaryParts
import all PathLaws.Whittaker.BarnesFirst
import all PathLaws.Whittaker.CauchyFull
import all PathLaws.Whittaker.JBeta
import all PathLaws.Whittaker.JTest
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open MeasureTheory Set Filter
open PathLaws.Polymer.OCY
open scoped BigOperators Topology ContDiff ENNReal

namespace PathLaws.Whittaker

noncomputable section

private abbrev JOuter (N : ℕ) := TodaState N × ℝ × ℝ

@[local fun_prop] private theorem contDiff_ofReal_jLarge : ContDiff ℝ ∞ Complex.ofReal :=
  Complex.ofRealCLM.contDiff

private def jPairPhase (L u : ℝ) := Real.log L - Real.log (2 * Real.cosh (u / 2))

private def jPairLimit {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (p : JOuter N) (d : TodaState N) :=
  jPairBase R r (0, p) d *
    Complex.exp (Complex.I * ↑((p.2.1 - p.2.2) / 2 * (trace p.1 + trace (p.1 + d))))

private def jPairResidual {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (L : ℝ) (p : JOuter N) (d : TodaState N) :=
  jPairLimit R r p d * ∏ j, gammaRatio L (-Complex.I * p.1 j) *
    gammaRatio L (Complex.I * (p.1 + d) j)

private theorem jAmp_phase (N : ℕ) (L u : ℝ) (hL : 0 < L) (b c : TodaState N) :
    jAmp N L 0 b c u =
      Complex.exp (Complex.I * ↑(u / 2 * (trace b + trace c))) *
        (∏ j, gammaRatio L (-Complex.I * b j) * gammaRatio L (Complex.I * c j)) *
        Complex.exp (Complex.I * ↑(jPairPhase L u * (trace c - trace b))) := by
  let a := 2 * Real.cosh (u / 2)
  have ha : 0 < a := mul_pos two_pos (Real.cosh_pos _)
  have hL₀ := Complex.ofReal_ne_zero.mpr hL.ne'
  have hcoord (j : Fin (N + 1)) :
      Complex.Gamma ((L : ℂ) - Complex.I * b j) *
        Complex.Gamma ((L : ℂ) + Complex.I * c j) / Complex.Gamma L ^ 2 =
      (gammaRatio L (-Complex.I * b j) * gammaRatio L (Complex.I * c j)) *
        Complex.exp ((Real.log L : ℂ) * (-Complex.I * b j + Complex.I * c j)) := by
    have he : (L : ℂ) - Complex.I * b j = (L : ℂ) + (-Complex.I * b j) := by ring
    rw [he, pow_two, ← div_mul_div_comm, gamma_div_eq_ratio hL, gamma_div_eq_ratio hL]
    rw [Complex.cpow_def_of_ne_zero hL₀, Complex.cpow_def_of_ne_zero hL₀,
      ← Complex.ofReal_log hL.le, mul_add, Complex.exp_add]
    ring
  have hsum : (∑ j : Fin (N + 1), (Real.log L : ℂ) * (-Complex.I * b j + Complex.I * c j)) =
      Complex.I * ↑(Real.log L * (trace c - trace b)) := by
    simp only [trace, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  unfold jAmp
  simp only [add_zero, mul_zero, Complex.ofReal_zero, neg_zero, zero_sub, hcoord,
    Finset.prod_mul_distrib, ← Complex.exp_sum, hsum]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le, jPairPhase]
  have hcombine :
      Complex.exp ((Real.log a : ℂ) * (-(Complex.I * ↑(trace c - trace b)))) *
        Complex.exp (Complex.I * ↑(Real.log L * (trace c - trace b))) =
      Complex.exp (Complex.I * ↑((Real.log L - Real.log a) * (trace c - trace b))) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  change _ = _ * Complex.exp (Complex.I * ↑((Real.log L - Real.log a) * (trace c - trace b)))
  rw [← hcombine]
  ring

private theorem jPairAmplitude_phase {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (L : ℝ) (hL : 0 < L) (p : JOuter N) (d : TodaState N) :
    jPairAmplitude R r L (0, p) d = jPairResidual R r L p d *
      Complex.exp (Complex.I * ↑(jPairPhase L (p.2.1 - p.2.2) * trace d)) := by
  have htr : trace (p.1 + d) - trace p.1 = trace d := by
    simp only [trace, Pi.add_apply, Finset.sum_add_distrib, add_sub_cancel_left]
  simp only [jPairAmplitude, jAmp_phase N L _ hL, jPairResidual, jPairLimit, htr]
  ring

private theorem contDiff_jPairLimit {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (Function.uncurry (jPairLimit R r)) := by
  let E := JOuter N × TodaState N
  let e : E → JPairParameter N × TodaState N := fun x => ((0, x.1), x.2)
  have hb : ContDiff ℝ ∞ (fun x : E => jPairBase R r (0, x.1) x.2) := by
    rw [← contDiffOn_univ]
    have hm : MapsTo e univ {x : JPairParameter N × TodaState N |
        -(1 : ℝ) < x.1.1 ∧ -(1 / 2 : ℝ) < x.1.1} := by
      intro x _
      change -(1 : ℝ) < 0 ∧ -(1 / 2 : ℝ) < 0
      norm_num
    exact (contDiffOn_jPairAmplitude R hR r hr 1).2.comp
      (ContDiff.contDiffOn (show ContDiff ℝ ∞ e by dsimp [e, E]; fun_prop)) hm
  have hp : ContDiff ℝ ∞ (fun x : E => Complex.exp (Complex.I *
      ↑((x.1.2.1 - x.1.2.2) / 2 * (trace x.1.1 + trace (x.1.1 + x.2))))) := by
    dsimp only [trace, E]
    fun_prop
  exact hb.mul hp

private theorem tsupport_jPairResidual {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    {L : ℝ} (hL : 0 < L) (p : JOuter N) {A : ℝ}
    (hA : tsupport R ⊆ Metric.closedBall 0 A) :
    tsupport (jPairResidual R r L p) ⊆ Metric.closedBall 0 (2 * A) := by
  refine (closure_mono fun d hd => ?_).trans (tsupport_jPairAmplitude R r L (0, p) hA)
  change jPairAmplitude R r L (0, p) d ≠ 0
  rw [jPairAmplitude_phase R r L hL p d]
  exact mul_ne_zero hd (Complex.exp_ne_zero _)

private theorem norm_iteratedFDeriv_j_prod {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]
    (f : I → E → ℂ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (C : ℕ → I → ℝ)
    (x : E) (hC : ∀ k j, ‖iteratedFDeriv ℝ k (f j) x‖ ≤ C k j) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun d => ∏ j, f j d) x‖ ≤
      ∑ m ∈ (Finset.univ : Finset I).sym k,
        (m : Multiset I).countPerms * ∏ j, C ((m : Multiset I).count j) j := by
  have h := norm_iteratedFDeriv_prod_le (fun j (_ : j ∈ (Finset.univ : Finset I)) => hf j)
    (x := x) (n := k) (by simp : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  refine h.trans (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hC _ j)

private theorem jPairResidual_derivatives {N : ℕ} (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : tsupport R ⊆ Metric.closedBall 0 A) :
    (∀ (n : ℕ) p, ContDiff ℝ ∞ (jPairResidual R r ((n : ℝ) + 1) p)) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (p : JOuter N), ‖p‖ ≤ A → ∀ d,
        ‖iteratedFDeriv ℝ k (jPairResidual R r ((n : ℝ) + 1) p) d‖ ≤ C := by
  classical
  let V := TodaState N
  let I := Fin (N + 1) ⊕ Fin (N + 1)
  let L (n : ℕ) : ℝ := n + 1
  let a (b : V) : I → ℂ := Sum.elim (fun j => -Complex.I * b j) (fun j => Complex.I * b j)
  let e : I → V →L[ℝ] ℂ := Sum.elim (fun _ => 0) fun j =>
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  have hre (b d : V) (j : I) : (a b j + e j d).re = 0 := by
    cases j <;> simp [a, e, Complex.mul_re]
  have hnorm (b d : V) (j : I) : ‖a b j + e j d‖ ≤ ‖b‖ + ‖d‖ := by
    cases j with
    | inl j =>
      have h := norm_le_pi_norm b j
      simpa [a, e, norm_mul] using h.trans (le_add_of_nonneg_right (norm_nonneg d))
    | inr j =>
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [a, norm_mul] using norm_le_pi_norm b j
      · change ‖Complex.I * (d j : ℂ)‖ ≤ ‖d‖
        simpa [norm_mul] using norm_le_pi_norm d j
  let K := Metric.closedBall (0 : ℂ) (3 * A) ∩ {z : ℂ | 0 ≤ z.re}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hK' (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re := hz.2
  let U : Set ℂ := {z | -(1 : ℝ) < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hΓ : ∀ n, ContDiffOn ℝ ∞ (gammaRatio (L n)) U :=
    (j_gamma_ratio_real_derivatives hK hK' 0).1
  let factors (n : ℕ) (p : JOuter N) : Option I → V → ℂ :=
    fun j => j.elim (jPairLimit R r p) (fun i d => gammaRatio (L n) (a p.1 i + e i d))
  have hbase := contDiff_jPairLimit R hR r hr
  have hf (n : ℕ) (p : JOuter N) (j : Option I) : ContDiff ℝ ∞ (factors n p j) := by
    cases j with
    | none => exact hbase.comp (contDiff_const.prodMk contDiff_id)
    | some i =>
      rw [← contDiffOn_univ]
      exact (hΓ n).comp (contDiffOn_const.add (e i).contDiff.contDiffOn) fun d _ => by
        change -(1 : ℝ) < (a p.1 i + e i d).re
        rw [hre]
        norm_num
  have heq (n : ℕ) (p : JOuter N) :
      jPairResidual R r (L n) p = (fun d => ∏ j, factors n p j d) := by
    funext d
    simp only [jPairResidual, Fintype.prod_option, factors, Option.elim_none, Option.elim_some]
    dsimp only [I, a, e]
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_apply, add_zero,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.add_apply,
      Complex.ofReal_add, mul_add, Finset.prod_mul_distrib]
    rfl
  refine ⟨fun n p => ?_, fun k => ?_⟩
  · rw [heq]
    exact contDiff_prod fun j _ => hf n p j
  -- Bounds on the affine arguments use the compact row and difference support.
  have hm (m : ℕ) (j : Option I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n (p : JOuter N), ‖p‖ ≤ A →
      ∀ d : V, ‖d‖ ≤ 2 * A → ‖iteratedFDeriv ℝ m (factors n p j) d‖ ≤ C := by
    cases j with
    | some i =>
      obtain ⟨C, hC, hb⟩ := (j_gamma_ratio_real_derivatives hK hK' m).2
      refine ⟨C * ‖e i‖^m, by positivity, fun n p hp d hd => ?_⟩
      have heK : a p.1 i + e i d ∈ K := by
        refine ⟨mem_closedBall_iff_norm.mpr ?_, le_of_eq (hre p.1 d i).symm⟩
        rw [sub_zero]
        exact (hnorm p.1 d i).trans (by linarith only [hd, (norm_fst_le p).trans hp])
      have hu : a p.1 i + e i d ∈ U := by change -(1 : ℝ) < _; rw [hre]; norm_num
      exact (norm_iteratedFDeriv_j_affine hU (hΓ n) (a p.1 i) (e i) d hu m).trans
        (mul_le_mul_of_nonneg_right (hb n _ heK) (by positivity))
    | none =>
      let T := Metric.closedBall (0 : JOuter N × V) (2 * A)
      obtain ⟨C, hC⟩ := (isCompact_closedBall _ _ : IsCompact T).bddAbove_image
        (hbase.continuous_iteratedFDeriv (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).norm.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun n p hp d hd => ?_⟩
      let i : V →L[ℝ] JOuter N × V := ContinuousLinearMap.inr ℝ (JOuter N) V
      have hi (y : V) : (p, 0) + i y = (p, y) := by
        change (p, 0) + (0, y) = _
        simp
      have hb := norm_iteratedFDeriv_j_affine isOpen_univ hbase.contDiffOn (p, 0) i d (mem_univ _) m
      simp_rw [hi] at hb
      have hmem : (p, d) ∈ T := by
        rw [show T = Metric.closedBall 0 (2 * A) from rfl, mem_closedBall_iff_norm, sub_zero, Prod.norm_def]
        exact max_le (by linarith only [hp, hA₀]) hd
      have hi₁ := ContinuousLinearMap.norm_inr_le_one ℝ (JOuter N) V
      exact hb.trans ((mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hi₁)).trans
          ((hC (mem_image_of_mem _ hmem)).trans (le_max_left _ _)))
  choose C hC hbound using hm
  refine ⟨∑ m ∈ (Finset.univ : Finset (Option I)).sym k,
    (m : Multiset (Option I)).countPerms * ∏ j, C ((m : Multiset (Option I)).count j) j,
    fun n p hp d => ?_⟩
  by_cases hd : ‖d‖ ≤ 2 * A
  · rw [heq]
    exact norm_iteratedFDeriv_j_prod _ (hf n p) C d (fun m j => hbound m j n p hp d hd) k
  · have hs := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := jPairResidual R r (L n) p) k).trans
      (tsupport_jPairResidual R r (by dsimp [L]; positivity) p hA)
    have hzero : iteratedFDeriv ℝ k (jPairResidual R r (L n) p) d = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hd
        (by simpa only [mem_closedBall_iff_norm, sub_zero] using hs h))
    rw [hzero, norm_zero]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun j _ => hC _ j)

/-- The actual phase-extracted amplitude in (25) satisfies the uniform integrable
Fourier tail of Astra (17) for all positive integer cutoffs. -/
private theorem j_pair_residual_uniform_tail {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : tsupport R ⊆ Metric.closedBall 0 A) :
    ∃ hi : ∀ (n : ℕ) (p : JOuter N) v,
        Integrable (boundaryFourierIntegrand (jPairResidual R r ((n : ℝ) + 1) p) v),
      ∃ C > 0,
        Integrable (fun v : TodaState N => C * (1 + ‖v‖)^(-((N + 2 : ℕ) : ℝ))) ∧
          ∀ (n : ℕ) (p : JOuter N), ‖p‖ ≤ A → ∀ v,
            ‖boundaryFourier (jPairResidual R r ((n : ℝ) + 1) p) (hi n p) v‖ ≤
              C * (1 + ‖v‖)^(-((N + 2 : ℕ) : ℝ)) := by
  obtain ⟨hs, hderiv⟩ := jPairResidual_derivatives R hR r hr hA₀ hA
  let P := {p : JOuter N // ‖p‖ ≤ A}
  let B (i : ℕ × P) := jPairResidual R r ((i.1 : ℝ) + 1) i.2
  have hsup (n : ℕ) (p : JOuter N) := tsupport_jPairResidual R r
    (show 0 < (n : ℝ) + 1 by positivity) p hA
  have hD (k : ℕ) : ∃ C : ℝ, ∀ i d, ‖iteratedFDeriv ℝ k (B i) d‖ ≤ C := by
    obtain ⟨C, hC⟩ := hderiv k
    exact ⟨C, fun i => hC i.1 i.2 i.2.property⟩
  obtain ⟨_, htail⟩ := boundary_fourier_uniform_tail (N + 1) _
    (isCompact_closedBall (0 : TodaState N) (2 * A)) B
    (fun i => hs i.1 i.2) (fun i => hsup i.1 i.2) hD
  obtain ⟨C, hC, hCbound⟩ := htail (N + 2)
  have hi (n : ℕ) (p : JOuter N) : ∀ v, Integrable
      (boundaryFourierIntegrand (jPairResidual R r ((n : ℝ) + 1) p) v) :=
    (boundary_fourier_integrable
      ((isCompact_closedBall (0 : TodaState N) (2 * A)).of_isClosed_subset
        (isClosed_tsupport _) (hsup n p))
      (hs n p)).choose
  refine ⟨hi, C, hC, Integrable.const_mul ?_ C, fun n p hp v => ?_⟩
  · apply integrable_one_add_norm
    rw [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self (N + 1)
  · simpa only [B, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖v‖), Real.rpow_natCast,
      zpow_neg, zpow_natCast] using hCbound (n, ⟨p, hp⟩) v

private theorem integral_j_pair_orthant {N : ℕ} (R : TodaState N × ℝ → ℂ) (r : TodaState N → ℝ)
    (L : ℝ) (hL : 0 < L) (p : JOuter N)
    (hi : ∀ v, Integrable (boundaryFourierIntegrand (jPairAmplitude R r L (0, p)) v))
    (hr : ∀ v, Integrable (boundaryFourierIntegrand (jPairResidual R r L p) v))
    (_hiF : Integrable (boundaryFourier (jPairAmplitude R r L (0, p)) hi))
    (_hrF : Integrable (boundaryFourier (jPairResidual R r L p) hr)) :
    (∫ v : TodaState N in {v | ∀ j, 0 ≤ v j},
      boundaryFourier (jPairAmplitude R r L (0, p)) hi v) =
    ∫ v : TodaState N in {v | ∀ j, -(jPairPhase L (p.2.1 - p.2.2)) ≤ v j},
      boundaryFourier (jPairResidual R r L p) hr v := by
  let T := jPairPhase L (p.2.1 - p.2.2)
  let a : TodaState N := fun _ => -T
  let e := MeasurableEquiv.addRight a
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  have heS : e ⁻¹' {v : TodaState N | ∀ j, -T ≤ v j} = {v | ∀ j, 0 ≤ v j} := by
    ext v
    change (∀ j, -T ≤ v j + -T) ↔ ∀ j, 0 ≤ v j
    simp
  rw [← heS, ← he.setIntegral_preimage_emb e.measurableEmbedding
    (fun v => boundaryFourier (jPairResidual R r L p) hr v)]
  apply integral_congr_ae (ae_of_all _ fun v => ?_)
  unfold boundaryFourier
  apply integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [boundaryFourierIntegrand, jPairAmplitude_phase R r L hL, mul_assoc, ← Complex.exp_add]
  congr 2
  change Complex.I * ↑(T * trace d) + -Complex.I * ↑(∑ j, v j * d j) =
    -Complex.I * ↑(∑ j, (v j + -T) * d j)
  simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, trace]
  push_cast
  ring

private theorem norm_jGammaRatio_le_one {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.re = 0) :
    ‖gammaRatio L z‖ ≤ 1 := by
  have hp : ‖(L : ℂ)^z‖ = 1 := by simp [Complex.norm_cpow_eq_rpow_re_of_pos hL, hz]
  have he := congrArg norm (gamma_div_eq_ratio hL z)
  rw [norm_div, norm_mul, hp, mul_one] at he
  rw [← he]
  have h := gamma_norm_real_shift L z.im hL
  rw [show Complex.I * (z.im : ℂ) = z from by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]] at h
  exact div_le_one_of_le₀ h (norm_nonneg _)

private theorem norm_j_prod_sub_one {I : Type*} (s : Finset I) (a : I → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ ∑ i ∈ s, ‖a i - 1‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, show a i * (∏ j ∈ s, a j) - 1 =
        (a i - 1) + a i * ((∏ j ∈ s, a j) - 1) by ring]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i (Finset.mem_insert_self _ _))).trans
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private theorem jPairResidual_diagonal {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r) (A : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (p : JOuter N) => jPairResidual R r ((n : ℝ) + 1) p 0)
      (fun p => jPairLimit R r p 0) atTop (Metric.closedBall 0 A) := by
  let V := TodaState N
  let P := JOuter N
  let K := Metric.closedBall (0 : P) A
  let L (n : ℕ) : ℝ := n + 1
  have hc : Continuous (fun p : P => jPairLimit R r p 0) :=
    (contDiff_jPairLimit R hR r hr).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _ : IsCompact K).bddAbove_image hc.norm.continuousOn
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let m : ℝ := N + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have ht := (tendstoLocallyUniformly_iff_forall_isCompact.mp (gamma_ratio_locally_uniform 0))
    (Metric.closedBall (0 : ℂ) A) (isCompact_closedBall _ _)
  have hL : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (4 * m * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hL.eventually (Metric.tendstoUniformlyOn_iff.mp ht δ hδ)] with n hn p hp
  have hrow : ‖p.1‖ ≤ A :=
    (norm_fst_le p).trans (by simpa only [mem_closedBall_iff_norm, sub_zero] using hp)
  have hγ (j : Fin (N + 1)) (e : ℂ) (he : ‖e‖ = 1) :
      ‖gammaRatio (L n) (e * p.1 j) - 1‖ ≤ δ := by
    have he' : e * (p.1 j : ℂ) ∈ Metric.closedBall 0 A := by
      rw [mem_closedBall_iff_norm, sub_zero, norm_mul, he, one_mul, Complex.norm_real]
      exact (norm_le_pi_norm p.1 j).trans hrow
    simpa only [iteratedDeriv_zero, dist_eq_norm, norm_sub_rev, gammaRatio] using (hn _ he').le
  let q (j : Fin (N + 1)) := gammaRatio (L n) (-Complex.I * p.1 j) *
    gammaRatio (L n) (Complex.I * p.1 j)
  have hL₀ : 0 < L n := by dsimp [L]; positivity
  have ha (j : Fin (N + 1)) : ‖gammaRatio (L n) (-Complex.I * p.1 j)‖ ≤ 1 :=
    norm_jGammaRatio_le_one hL₀ (by simp [Complex.mul_re])
  have hb (j : Fin (N + 1)) : ‖gammaRatio (L n) (Complex.I * p.1 j)‖ ≤ 1 :=
    norm_jGammaRatio_le_one hL₀ (by simp [Complex.mul_re])
  have hq (j : Fin (N + 1)) : ‖q j‖ ≤ 1 := by
    dsimp only [q]
    rw [norm_mul]
    simpa using mul_le_mul (ha j) (hb j) (norm_nonneg _) zero_le_one
  have hq₁ (j : Fin (N + 1)) : ‖q j - 1‖ ≤ 2 * δ := by
    let x := gammaRatio (L n) (-Complex.I * p.1 j)
    let y := gammaRatio (L n) (Complex.I * p.1 j)
    change ‖x * y - 1‖ ≤ _
    rw [show x * y - 1 = (x - 1) + x * (y - 1) by ring]
    calc
      _ ≤ ‖x - 1‖ + ‖x‖ * ‖y - 1‖ := by simpa only [norm_mul] using norm_add_le (x - 1) (x * (y - 1))
      _ ≤ δ + δ := add_le_add (hγ j (-Complex.I) (by simp))
        ((mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (hγ j Complex.I (by simp)))
      _ = _ := by ring
  have hqprod := (norm_j_prod_sub_one Finset.univ q (fun j _ => hq j)).trans
    (Finset.sum_le_sum fun j _ => hq₁ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hqprod
  rw [dist_comm, dist_eq_norm]
  simp only [jPairResidual, add_zero]
  change ‖jPairLimit R r p 0 * (∏ j, q j) - jPairLimit R r p 0‖ < ε
  rw [← mul_sub_one, norm_mul]
  refine (mul_le_mul ((hC (mem_image_of_mem _ hp)).trans (le_max_left _ _)) hqprod
    (norm_nonneg _) hM.le).trans_lt ?_
  have hδeq : 4 * m * M * δ = ε := by dsimp [δ]; field_simp
  rw [Nat.cast_succ]
  change M * (m * (2 * δ)) < ε
  nlinarith only [hδeq, hε]

/-- Astra (17) gives the uniform large-cutoff diagonal limit after the phase translation
of (25). The error from the moving orthant is controlled by the common Fourier majorant. -/
private theorem j_pair_orthant_diagonal {N : ℕ} (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (r : TodaState N → ℝ) (hr : ContDiff ℝ ∞ r)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : tsupport R ⊆ Metric.closedBall 0 A) :
    ∃ hi : ∀ (n : ℕ) (p : JOuter N) v,
        Integrable (boundaryFourierIntegrand (jPairAmplitude R r ((n : ℝ) + 1) (0, p)) v),
      (∀ (n : ℕ) (p : JOuter N), Integrable (boundaryFourier (jPairAmplitude R r ((n : ℝ) + 1) (0, p)) (hi n p))) ∧
      TendstoUniformlyOn (fun (n : ℕ) (p : JOuter N) =>
        ∫ v in {v : TodaState N | ∀ j, 0 ≤ v j},
          boundaryFourier (jPairAmplitude R r ((n : ℝ) + 1) (0, p)) (hi n p) v)
        (fun p => ((2 * Real.pi : ℝ) : ℂ)^(N + 1) * jPairLimit R r p 0)
        atTop (Metric.closedBall 0 A) := by
  let P := JOuter N
  let V := TodaState N
  let K := Metric.closedBall (0 : P) A
  let L (n : ℕ) : ℝ := n + 1
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  choose hi hFi _ _ using fun (i : ℕ × P) =>
    j_pair_cauchy_boundary R hR r hr (L i.1) (hL i.1) i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨hRhi, C, hC, hGi, hbound⟩ := j_pair_residual_uniform_tail R hR r hr hA₀ hA
  let G (v : V) := C * (1 + ‖v‖)^(-((N + 2 : ℕ) : ℝ))
  have hG₀ (v : V) : 0 ≤ G v := by dsimp [G]; positivity
  let F (n : ℕ) (p : P) := boundaryFourier (jPairResidual R r (L n) p) (hRhi n p)
  let T (n : ℕ) (p : P) := jPairPhase (L n) (p.2.1 - p.2.2)
  let S (n : ℕ) (p : P) : Set V := {v | ∀ j, -(T n p) ≤ v j}
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)^(N + 1)
  have hs := (jPairResidual_derivatives R hR r hr hA₀ hA).1
  have hbi (n : ℕ) (p : P) : Integrable (jPairResidual R r (L n) p) :=
    (hs n p).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (0 : V) (2 * A)).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_jPairResidual R r (hL n) p hA))
  have hFi' (n : ℕ) (p : P) : Integrable (F n p) :=
    (boundary_fourier_integrable ((isCompact_closedBall (0 : V) (2 * A)).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_jPairResidual R r (hL n) p hA)) (hs n p)).choose_spec
  have hfull (n : ℕ) (p : P) : (∫ v, F n p v) = c * jPairResidual R r (L n) p 0 :=
    integral_boundary_fourier (hs n p).continuous (hbi n p) (hRhi n p) (hFi' n p)
  let H (b : ℝ) := {v : V | b < ‖v‖}
  have hH (b : ℝ) : MeasurableSet (H b) := measurableSet_lt measurable_const continuous_norm.measurable
  have htail : Tendsto (fun b : ℝ => ∫ v in H b, G v) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (hH _)]
    rw [← integral_zero (α := V) (G := ℝ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence G
      (.of_forall fun b => (hGi.indicator (hH b)).aestronglyMeasurable)
      (.of_forall fun b => ae_of_all _ fun v => ?_) hGi (ae_of_all _ fun v => ?_)
    · by_cases hv : v ∈ H b
      · rw [indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (hG₀ v)]
      · rw [indicator_of_notMem hv, norm_zero]
        exact hG₀ v
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖v‖] with b hb
      exact (indicator_of_notMem (show v ∉ H b from not_lt_of_ge hb) _).symm
  refine ⟨fun n p => hi (n, p), fun n p => hFi (n, p), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨b, hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail (ε / 2) (half_pos hε))
  have hb' : ∫ v in H b, G v < ε / 2 :=
    (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hb b le_rfl :
      |∫ v in H b, G v| < ε / 2)).2
  have hlogc : Continuous (fun p : P => Real.log (2 * Real.cosh ((p.2.1 - p.2.2) / 2))) :=
    Continuous.log (by fun_prop) fun p => (mul_pos two_pos (Real.cosh_pos _)).ne'
  obtain ⟨D, hD⟩ := (isCompact_closedBall _ _ : IsCompact K).bddAbove_image hlogc.continuousOn
  have hlog : Tendsto (fun n => Real.log (L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity)))
  filter_upwards [hlog.eventually (eventually_ge_atTop (b + D)),
    Metric.tendstoUniformlyOn_iff.mp (jPairResidual_diagonal R hR r hr A)
      (ε / (2 * ‖c‖)) (by positivity)] with n hn hdiag p hp
  rw [integral_j_pair_orthant R r (L n) (hL n) p (hi (n, p)) (hRhi n p) (hFi (n, p)) (hFi' n p)]
  change dist (c * jPairLimit R r p 0) (∫ v in S n p, F n p v) < ε
  have hbT : b ≤ T n p := by
    dsimp only [T, jPairPhase]
    linarith only [hn, hD (mem_image_of_mem _ hp)]
  have hS : MeasurableSet (S n p) := (isClosed_Ici (a := fun _ : Fin (N + 1) => -T n p)).measurableSet
  have hsub : (S n p)ᶜ ⊆ H b := by
    intro v hv
    change ¬ ∀ j, -T n p ≤ v j at hv
    push Not at hv
    obtain ⟨j, hj⟩ := hv
    exact hbT.trans_lt ((lt_neg.mpr hj).trans_le
      ((neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)))
  have herr : ‖∫ v in (S n p)ᶜ, F n p v‖ < ε / 2 := by
    refine ((norm_integral_le_of_norm_le hGi.integrableOn (ae_of_all _ fun v => ?_)).trans
      (setIntegral_mono_set hGi.integrableOn (ae_of_all _ hG₀) (ae_of_all _ hsub))).trans_lt hb'
    exact hbound n p (by simpa only [mem_closedBall_iff_norm, sub_zero] using hp) v
  have hdiag' : dist (c * jPairLimit R r p 0) (c * jPairResidual R r (L n) p 0) < ε / 2 := by
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have h := mul_lt_mul_of_pos_left (hdiag p hp) hc
    rw [dist_eq_norm] at h
    convert h using 1
    field_simp
  rw [← hfull] at hdiag'
  have hrem : dist (∫ v, F n p v) (∫ v in S n p, F n p v) < ε / 2 := by
    rw [dist_eq_norm, ← setIntegral_compl hS (hFi' n p)]
    exact herr
  exact (dist_triangle _ (∫ v, F n p v) _).trans_lt (by linarith only [hdiag', hrem])


end

end PathLaws.Whittaker
