module

public import PathLaws.Whittaker.RankOne
public import PathLaws.Whittaker.SUnitary
public import PathLaws.Whittaker.SFactor
public import PathLaws.Whittaker.SynthesisProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.OCY
open scoped ContDiff ENNReal NNReal Topology

namespace PathLaws.Whittaker

noncomputable section

private theorem contDiff_trace {n : ℕ} : ContDiff ℝ ∞ (trace : (Fin n → ℝ) → ℝ) := by
  unfold trace
  fun_prop

private theorem contDiff_sliceIntegrand (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) =>
      sliceIntegrand N F α q.1.1 q.1.2 q.2) := by
  classical
  have hp : ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) =>
      Complex.exp (Complex.I * ↑(q.1.2 * trace q.2))) := by
    have ht : ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) => trace q.2) :=
      contDiff_trace.comp contDiff_snd
    have htime : ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) =>
        q.1.2 * trace q.2) := (contDiff_snd.comp contDiff_fst).mul ht
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp htime)).cexp
  have hΓ : ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) =>
      gammaProduct α q.1.1 q.2) := by
    unfold gammaProduct
    apply contDiff_prod
    intro i _
    apply contDiff_prod
    intro j _
    let z (q : (TodaState N × ℝ) × TodaState (N + 1)) :=
      (α : ℂ) + Complex.I * ↑(q.1.1 i - q.2 j)
    have hdiff : ContDiff ℝ ∞ (fun q : (TodaState N × ℝ) × TodaState (N + 1) =>
        q.1.1 i - q.2 j) := by fun_prop
    have hz : ContDiff ℝ ∞ z :=
      contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdiff))
    exact contDiffOn_univ.mp
      ((contDiffOn_gamma_positive.restrict_scalars ℝ).comp hz.contDiffOn
        (fun q _ => by simpa [z, Complex.mul_re] using hα))
  exact (hp.mul (hF.2.1.comp contDiff_snd)).mul hΓ

/-- At a positive regulator the slice in Astra (20) is smooth. The parameter
differentiation uses the compact spectral support in `integrable_sliceIntegrand`. -/
private theorem contDiff_sliceTransform (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) {α : ℝ} (hα : 0 < α)
    (hi : ∀ w t, Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1))) :
    ContDiff ℝ ∞ (sliceTransform N F α hi) := by
  let f (p : TodaState N × ℝ) (a : TodaState (N + 1)) := sliceIntegrand N F α p.1 p.2 a
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := contDiff_sliceIntegrand N F hF hα
  rw [contDiff_infty]
  intro n
  change ContDiff ℝ n (fun p => ∫ a, f p a ∂sklyaninMeasure (N + 1))
  refine (jTest_contDiff_nat_integral_of_dominated n _ f hf ?_).2
  intro m _ x
  -- Each parameter derivative is bounded on the product of two compact sets.
  let K := tsupport F
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hF.1).exists_bound_of_continuousOn
    (contDiff_iteratedFDeriv_uncurry f hf m).continuous.continuousOn
  have hK := (sklyanin_measure_properties (N + 1)).2.1 K hF.1
  refine ⟨K.indicator (fun _ => C), (integrableOn_const hK.ne).integrable_indicator
    hF.1.measurableSet, ae_of_all _ fun a y hy => ?_⟩
  by_cases ha : a ∈ K
  · rw [indicator_of_mem ha]
    exact hC (y, a) ⟨Metric.ball_subset_closedBall hy, ha⟩
  · have hzero : (fun p => f p a) = 0 := by
      funext p
      simp [f, sliceIntegrand, image_eq_zero_of_notMem_tsupport ha]
    simp [indicator_of_notMem ha, hzero]

private def coordinateBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨k + 1, 2 * (k + 1), by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩

private def cutoff (N k : ℕ) (p : TodaState N × ℝ) : ℝ :=
  (∏ i, coordinateBump k (p.1 i)) * coordinateBump k p.2

private theorem cutoff_smooth (N k : ℕ) : ContDiff ℝ ∞ (cutoff N k) := by
  exact (contDiff_prod (fun i _ => (coordinateBump k).contDiff.comp
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst))).mul
    ((coordinateBump k).contDiff.comp contDiff_snd)

private theorem cutoff_range (N k : ℕ) (p : TodaState N × ℝ) :
    0 ≤ cutoff N k p ∧ cutoff N k p ≤ 1 := by
  unfold cutoff
  have hprod : 0 ≤ ∏ i, coordinateBump k (p.1 i) :=
    Finset.prod_nonneg fun _ _ => (coordinateBump k).nonneg
  exact ⟨mul_nonneg hprod (coordinateBump k).nonneg,
    (mul_le_of_le_one_right hprod (coordinateBump k).le_one).trans
      (Finset.prod_le_one₀ (fun _ _ => (coordinateBump k).nonneg)
        (fun _ _ => (coordinateBump k).le_one))⟩

private theorem cutoff_compact (N k : ℕ) : HasCompactSupport (cutoff N k) := by
  let R : ℝ := 2 * (k + 1)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro p hp
  have hprod : (∏ i, coordinateBump k (p.1 i)) ≠ 0 :=
    left_ne_zero_of_mul (show cutoff N k p ≠ 0 from hp)
  have ht : coordinateBump k p.2 ≠ 0 := right_ne_zero_of_mul (show cutoff N k p ≠ 0 from hp)
  have coord {x : ℝ} (hx : coordinateBump k x ≠ 0) : ‖x‖ ≤ R := by
    have hm : x ∈ Metric.ball (0 : ℝ) R := by
      change x ∈ Metric.ball 0 (coordinateBump k).rOut
      rw [← (coordinateBump k).support_eq]
      exact hx
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hm : ‖x‖ < R).le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R)).2
    (fun i => coord (fun hi => hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi))), coord ht⟩

private theorem cutoff_eventually_one (N : ℕ) (p : TodaState N × ℝ) :
    ∀ᶠ k : ℕ in atTop, cutoff N k p = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_ge ‖p‖
  filter_upwards [eventually_ge_atTop m] with k hk
  have hR : ‖p‖ ≤ (k : ℝ) + 1 :=
    hm.trans ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
  have hb {x : ℝ} (hx : ‖x‖ ≤ ‖p‖) : coordinateBump k x = 1 :=
    (coordinateBump k).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.trans hR)
  unfold cutoff
  rw [hb (norm_snd_le p), Finset.prod_eq_one, one_mul]
  exact fun i _ => hb ((norm_le_pi_norm p.1 i).trans (norm_fst_le p))

private theorem cutoff_perm (N k : ℕ) (σ : Equiv.Perm (Fin (N + 1))) (p : TodaState N × ℝ) :
    cutoff N k ((fun i => p.1 (σ i)), p.2) = cutoff N k p := by
  unfold cutoff
  simp only [Equiv.prod_comp σ (fun i => coordinateBump k (p.1 i))]

/-- Remove the smooth cutoffs in Astra (20). The input is the product lift's
test representative from `synthesis_product_extension`, together with absolute
integrability of the full row integrand. -/
private theorem synthesis_product_remove_cutoffs (N : ℕ)
    (P : Lp ℂ 2 (spectralProduct N) →L[ℂ] Lp ℂ 2 (volume : Measure (TodaState N × ℝ)))
    (hrep : ∀ (g : TodaState N × ℝ → ℂ), productTest N g →
      ∀ hg₂ : MemLp g 2 (spectralProduct N),
        ∃ hi : ∀ x t, Integrable (fun a => giventalIntegral N x a * g (a, t)) (sklyaninMeasure N),
          (fun p => P (hg₂.toLp g) p) =ᵐ[volume] (fun p =>
            have _h := hi p.1 p.2
            ∫ a, giventalIntegral N p.1 a * g (a, p.2) ∂sklyaninMeasure N))
    (R : TodaState N × ℝ → ℂ) (hR : ContDiff ℝ ∞ R)
    (hRs : ∀ (σ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) (t : ℝ),
      R ((fun i => a (σ i)), t) = R (a, t))
    (hR₂ : MemLp R 2 (spectralProduct N))
    (hi : ∀ x t, Integrable (fun a => giventalIntegral N x a * R (a, t)) (sklyaninMeasure N)) :
    (fun p => P (hR₂.toLp R) p) =ᵐ[volume] (fun p =>
      have _h := hi p.1 p.2
      ∫ a, giventalIntegral N p.1 a * R (a, p.2) ∂sklyaninMeasure N) := by
  let G (k : ℕ) (p : TodaState N × ℝ) := (cutoff N k p : ℂ) * R p
  have hG : ∀ k, productTest N (G k) := by
    intro k
    have hc : HasCompactSupport (fun p => (cutoff N k p : ℂ)) :=
      (cutoff_compact N k).comp_left Complex.ofReal_zero
    exact ⟨hc.mul_right, (Complex.ofRealCLM.contDiff.comp (cutoff_smooth N k)).mul hR,
      fun σ a t => by simp only [G, cutoff_perm N k σ (a,t), hRs]⟩
  have hG₂ (k : ℕ) : MemLp (G k) 2 (spectralProduct N) :=
    hR₂.of_le (hG k).2.1.continuous.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [show ‖G k p‖ = cutoff N k p * ‖R p‖ by
        simp [G, abs_of_nonneg (cutoff_range N k p).1]]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range N k p).2)
  have hGpt (p : TodaState N × ℝ) : ∀ᶠ k in atTop, G k p = R p :=
    (cutoff_eventually_one N p).mono fun k hk => by simp [G, hk]
  -- The squared cutoff error is bounded by the square of the original input.
  have herr (k : ℕ) (p : TodaState N × ℝ) : ‖G k p - R p‖ ≤ ‖R p‖ := by
    rw [show G k p - R p = ((cutoff N k p : ℂ) - 1) * R p by simp [G, sub_mul],
      norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (cutoff_range N k p).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(cutoff_range N k p).1])
  have hlim : Tendsto (fun k => (hG₂ k).toLp (G k)) atTop (𝓝 (hR₂.toLp R)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG₂ R hR₂).2
    have hnorm (k : ℕ) : eLpNorm (G k - R) 2 (spectralProduct N) =
        (∫⁻ p, ‖G k p - R p‖ₑ ^ (2 : ℝ) ∂spectralProduct N) ^ (1 / 2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat, Pi.sub_apply] using
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) ((hG₂ k).sub hR₂).aestronglyMeasurable
    simp_rw [hnorm]
    have hI := tendsto_lintegral_of_dominated_convergence
      (μ := spectralProduct N) (fun p => ‖R p‖ₑ ^ (2 : ℝ))
      (F := fun k p => ‖G k p - R p‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun k => (((hG k).2.1.continuous.sub hR.continuous).enorm.measurable).pow_const _)
      (fun k => ae_of_all _ fun p => ENNReal.rpow_le_rpow
        (enorm_le_iff_norm_le.2 (herr k p)) (by positivity))
      (by
        have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0)
          hR₂.aestronglyMeasurable
        norm_num at he
        simp_rw [ENNReal.rpow_two]
        rw [← he]
        exact ENNReal.pow_ne_top hR₂.eLpNorm_ne_top)
      (ae_of_all _ fun p => tendsto_const_nhds.congr' ((hGpt p).mono fun k hk => by simp [hk]))
    simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hI
  -- Continuity of the lift and a subsequence provide the spatial almost-everywhere limit.
  have hP := P.continuous.continuousAt.tendsto.comp hlim
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae
  have hrepₛ : ∀ᵐ p ∂(volume : Measure (TodaState N × ℝ)), ∀ k,
      P ((hG₂ k).toLp (G k)) p =
        ∫ a, giventalIntegral N p.1 a * G k (a, p.2) ∂sklyaninMeasure N :=
    ae_all_iff.2 fun k => (hrep (G k) (hG k) (hG₂ k)).choose_spec
  filter_upwards [hae, hrepₛ] with p hp hr
  -- For each spatial point the full product integrand is the L¹ majorant.
  have hint := tendsto_integral_of_dominated_convergence
    (μ := sklyaninMeasure N) (fun a => ‖giventalIntegral N p.1 a * R (a, p.2)‖)
    (F := fun k a => giventalIntegral N p.1 a * G k (a, p.2))
    (f := fun a => giventalIntegral N p.1 a * R (a, p.2))
    (fun k => ((hrep (G k) (hG k) (hG₂ k)).choose p.1 p.2).aestronglyMeasurable)
    (hi p.1 p.2).norm (fun k => ae_of_all _ fun a => by
      rw [show giventalIntegral N p.1 a * G k (a, p.2) =
        (cutoff N k (a, p.2) : ℂ) * (giventalIntegral N p.1 a * R (a, p.2)) by
          unfold G; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_range N k (a, p.2)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range N k (a, p.2)).2)
    (ae_of_all _ fun a =>
      tendsto_const_nhds.congr' ((hGpt (a, p.2)).mono fun _ hk => congrArg (_ * ·) hk.symm))
  exact tendsto_nhds_unique hp ((hint.comp hs.tendsto_atTop).congr fun k => (hr (s k)).symm)

private theorem memLp_unit_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m f : X → ℂ} (hm : AEStronglyMeasurable m μ) (h : ∀ x, ‖m x‖ = 1)
    (hf : MemLp f 2 μ) : MemLp (fun x => m x * f x) 2 μ :=
  hf.of_le (hm.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_mul, h, one_mul])

private def unitMultiplier {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℂ) (hm : AEStronglyMeasurable m μ) (h : ∀ x, ‖m x‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun g := (memLp_unit_mul hm h (Lp.memLp g)).toLp (fun x => m x * g x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_unit_mul hm h (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add
        ((memLp_unit_mul hm h (Lp.memLp f)).toLp _) ((memLp_unit_mul hm h (Lp.memLp g)).toLp _),
      (memLp_unit_mul hm h (Lp.memLp f)).coeFn_toLp,
      (memLp_unit_mul hm h (Lp.memLp g)).coeFn_toLp] with x hfg hsum hout hf hg
    rw [hfg, hsum, hout, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_unit_mul hm h (Lp.memLp (c • g))).coeFn_toLp, Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_unit_mul hm h (Lp.memLp g)).toLp _),
      (memLp_unit_mul hm h (Lp.memLp g)).coeFn_toLp] with x hcg hsmul hout hg
    rw [RingHom.id_apply, hcg, hsmul, hout, Pi.smul_apply, Pi.smul_apply, hg]
    simp only [smul_eq_mul]
    ring
  norm_map' g := by
    have hg := memLp_unit_mul hm h (Lp.memLp g)
    change ‖hg.toLp _‖ = ‖g‖
    rw [Lp.norm_toLp _ hg, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hg.aestronglyMeasurable
      (Lp.aestronglyMeasurable g) (ae_of_all _ fun x => by rw [norm_mul, h, one_mul]))

private theorem coe_unitMultiplier {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℂ) (hm : AEStronglyMeasurable m μ) (h : ∀ x, ‖m x‖ = 1)
    (g : Lp ℂ 2 μ) :
    (fun x => unitMultiplier m hm h g x) =ᵐ[μ] fun x => m x * g x :=
  (memLp_unit_mul hm h (Lp.memLp g)).coeFn_toLp

private def phase (N : ℕ) (p : TodaState N × ℝ) : ℂ :=
  Complex.exp (-Complex.I * ↑(p.2 * trace p.1))

private theorem phase_smooth (N : ℕ) : ContDiff ℝ ∞ (phase N) := by
  have ht : ContDiff ℝ ∞ (fun p : TodaState N × ℝ => trace p.1) :=
    contDiff_trace.comp contDiff_fst
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul ht))).cexp

private theorem norm_phase (N : ℕ) (p : TodaState N × ℝ) : ‖phase N p‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_perm (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))) (p : TodaState N × ℝ) :
    phase N ((fun i => p.1 (σ i)), p.2) = phase N p := by
  have ht : trace (fun i => p.1 (σ i)) = trace p.1 := Equiv.sum_comp σ p.1
  simp only [phase, ht]

private def phaseMultiplier (N : ℕ) : Lp ℂ 2 (spectralProduct N) →ₗᵢ[ℂ]
    Lp ℂ 2 (spectralProduct N) :=
  unitMultiplier (phase N) (phase_smooth N).continuous.aestronglyMeasurable (norm_phase N)

private theorem coe_phaseMultiplier (N : ℕ) (g : Lp ℂ 2 (spectralProduct N)) :
    (fun p => phaseMultiplier N g p) =ᵐ[spectralProduct N] fun p => phase N p * g p :=
  coe_unitMultiplier _ _ _ g

private theorem symmetricPhaseMultiplier (N : ℕ) (g : Lp ℂ 2 (spectralProduct N))
    (hg : SymmetricProductLp N g) : SymmetricProductLp N (phaseMultiplier N g) := by
  intro σ
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  let e (p : TodaState N × ℝ) := ((fun i => p.1 (σ i)), p.2)
  have hpres : MeasurePreserving e (spectralProduct N) (spectralProduct N) :=
    ((sklyanin_measure_properties N).2.2.2 σ).prod (MeasurePreserving.id volume)
  filter_upwards [hpres.quasiMeasurePreserving.ae_eq_comp (coe_phaseMultiplier N g),
    coe_phaseMultiplier N g, hg σ] with p hleft hright hs
  change phaseMultiplier N g (e p) = phaseMultiplier N g p
  rw [show phaseMultiplier N g (e p) = phase N (e p) * g (e p) from hleft, hright,
    show phase N (e p) = phase N p from phase_perm N σ p, show g (e p) = g p from hs]

private theorem phase_surj (N : ℕ) (g : Lp ℂ 2 (spectralProduct N))
    (hg : SymmetricProductLp N g) :
    ∃ f, SymmetricProductLp N f ∧ phaseMultiplier N f = g := by
  let m (p : TodaState N × ℝ) := star (phase N p)
  have hm : AEStronglyMeasurable m (spectralProduct N) :=
    (phase_smooth N).continuous.aestronglyMeasurable.star
  have hn (p : TodaState N × ℝ) : ‖m p‖ = 1 := by simp [m, norm_phase]
  let f := unitMultiplier m hm hn g
  have hf := coe_unitMultiplier m hm hn g
  refine ⟨f, ?_, Lp.ext ?_⟩
  · intro σ
    let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
    let e (p : TodaState N × ℝ) := ((fun i => p.1 (σ i)), p.2)
    have he : MeasurePreserving e (spectralProduct N) (spectralProduct N) :=
      ((sklyanin_measure_properties N).2.2.2 σ).prod (MeasurePreserving.id volume)
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hf, hf, hg σ] with p hl hr hs
    change f (e p) = f p
    rw [show f (e p) = m (e p) * g (e p) from hl, hr, show g (e p) = g p from hs]
    exact congrArg (fun z : ℂ => star z * g p) (phase_perm N σ p)
  · filter_upwards [coe_phaseMultiplier N f, hf] with p h₁ h₂
    rw [h₁, h₂, ← mul_assoc, show phase N p * m p = 1 by
      change phase N p * (starRingEnd ℂ) (phase N p) = 1
      rw [Complex.mul_conj', norm_phase]; norm_num, one_mul]

private def splitRow (N : ℕ) : TodaState (N + 1) ≃ᵐ TodaState N × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last (N + 1))).trans
    MeasurableEquiv.prodComm

private theorem splitRow_preserving (N : ℕ) : MeasurePreserving (splitRow N) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (N + 1)))

private theorem joinRow_apply (N : ℕ) (p : TodaState N × ℝ) :
    (splitRow N).symm p = Fin.snoc p.1 p.2 :=
  Fin.insertNth_last' _ _

private def spatialPullback (N : ℕ) :
    Lp ℂ 2 (volume : Measure (TodaState N × ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (TodaState (N + 1))) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (splitRow N) (splitRow_preserving N)) (by
      intro f
      have he := (splitRow_preserving N).symm (splitRow N)
      refine ⟨Lp.compMeasurePreserving (splitRow N).symm he f, ?_⟩
      change Lp.compMeasurePreserving (splitRow N) (splitRow_preserving N)
        (Lp.compMeasurePreserving (splitRow N).symm he f) = f
      rw [← Lp.compMeasurePreserving_comp_apply f he (splitRow_preserving N)]
      simp only [MeasurableEquiv.symm_comp_self, Lp.compMeasurePreserving_id_apply])

private abbrev Positive := {r : ℝ // 0 < r}
private def regulator : Filter Positive := comap Subtype.val (𝓝[>] (0 : ℝ))

private instance : regulator.IsCountablyGenerated :=
  inferInstanceAs (comap Subtype.val (𝓝[>] (0 : ℝ))).IsCountablyGenerated

private instance : NeBot regulator :=
  (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
    (mem_of_superset self_mem_nhdsWithin fun x hx => ⟨⟨x, hx⟩, rfl⟩)

private def regulatorExponent (N : ℕ) (p : TodaState N × ℝ) : ℝ :=
  trace p.1 - (N + 1 : ℝ) * p.2

private theorem regulatorPrefactor (N : ℕ) {B : Set (TodaState N × ℝ)}
    (hB : Bornology.IsBounded B) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ p ∈ B,
      ‖Complex.exp (↑(α * regulatorExponent N p))‖ ≤
        Real.exp (sSup ((fun p => |regulatorExponent N p|) '' B))) ∧
    TendstoUniformlyOn (fun (α : ℝ) p => Complex.exp (↑(α * regulatorExponent N p)))
      (fun _ => 1) (𝓝 0) B := by
  have htrace : Continuous (fun p : TodaState N × ℝ => trace p.1) := by unfold trace; fun_prop
  have hc : Continuous (regulatorExponent N) :=
    htrace.sub (continuous_const.mul continuous_snd)
  constructor
  · -- On bounded spatial sets the absolute trace difference controls the prefactor.
    intro α hα hα₁ p hp
    have hb : BddAbove ((fun p => |regulatorExponent N p|) '' B) :=
      (hB.isCompact_closure.bddAbove_image hc.abs.continuousOn).mono
        (Set.image_mono subset_closure)
    rw [Complex.norm_exp_ofReal, Real.exp_le_exp]
    calc
      α * regulatorExponent N p ≤ α * |regulatorExponent N p| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hα
      _ ≤ |regulatorExponent N p| := mul_le_of_le_one_left (abs_nonneg _) hα₁
      _ ≤ _ := le_csSup hb ⟨p, hp, rfl⟩
  · -- The continuous family converges uniformly on the compact closure of B.
    let E : C(ℝ × (TodaState N × ℝ), ℂ) :=
      ⟨fun q => Complex.exp (↑(q.1 * regulatorExponent N q.2)),
        (Complex.ofRealCLM.continuous.comp (continuous_fst.mul (hc.comp continuous_snd))).cexp⟩
    have hzero : E.curry 0 = ContinuousMap.const _ 1 := by
      ext p
      change Complex.exp (↑((0 : ℝ) * regulatorExponent N p)) = 1
      rw [zero_mul, Complex.ofReal_zero, Complex.exp_zero]
    have hlim := E.curry.continuous.tendsto 0
    rw [hzero] at hlim
    exact ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim)
      (closure B) hB.isCompact_closure).mono subset_closure

/-- Unitary synthesis from the symmetric spectrum onto spatial (L^2), via Astra (21)
and (26), with its absolutely convergent representative on compact spectral tests. -/
theorem synthesis_unitary (N : ℕ) :
    ∃ D : Lp ℂ 2 (sklyaninMeasure N) →L[ℂ] Lp ℂ 2 (volume : Measure (TodaState N)),
      (∀ g, SymmetricLp N g → ‖D g‖ = ‖g‖) ∧
      (∀ f, ∃ g, SymmetricLp N g ∧ D g = f) ∧
      ∀ (g : TodaState N → ℂ), (hg : spectralTest N g) →
        ∀ (hg₂ : MemLp g 2 (sklyaninMeasure N)),
          ∃ hi : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N),
            (fun x => D (hg₂.toLp g) x) =ᵐ[volume] synthesis N g hi := by
  induction N with
  | zero =>
    -- Rank one is the scalar Fourier transform with the Sklyanin normalization.
    obtain ⟨D, hD⟩ := rank_one_synthesis
    refine ⟨D.toLinearIsometry.toContinuousLinearMap, fun g _ => D.norm_map g, ?_, ?_⟩
    · intro f
      refine ⟨D.symm f, ?_, D.apply_symm_apply f⟩
      intro σ
      rw [show σ = 1 from Equiv.ext fun i => (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm]
      exact ae_eq_rfl
    · intro g hg hg₂
      let : IsFiniteMeasureOnCompacts (sklyaninMeasure 0) :=
        ⟨(sklyanin_measure_properties 0).2.1⟩
      have hi (x : TodaState 0) : Integrable
          (fun a => giventalIntegral 0 x a * g a) (sklyaninMeasure 0) :=
        (((givental_kernel_domain 0).1.comp (continuous_const.prodMk continuous_id)).mul
          hg.2.1.continuous).integrable_of_hasCompactSupport hg.1.mul_left
      exact ⟨hi, hD g hg₂ hi⟩
  | succ N ih =>
    obtain ⟨D, hDnorm, hDsurj, hDrep⟩ := ih
    obtain ⟨P, hPnorm, hPsurj, hPrep⟩ := synthesis_product_extension N D hDnorm hDsurj hDrep
    obtain ⟨S, hSnorm, hSsurj, hSrep⟩ := slice_unitary N
    let M := phaseMultiplier N
    let A := P ∘L M.toContinuousLinearMap
    let T := spatialPullback N
    -- Astra (21) composes the slice unitary from (26), the phase, and the product lift.
    refine ⟨T.toLinearIsometry.toContinuousLinearMap ∘L A ∘L S, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨hs, hn⟩ := hSnorm g hg
      change ‖T (P (M (S g)))‖ = ‖g‖
      rw [T.norm_map, hPnorm _ (symmetricPhaseMultiplier N _ hs), M.norm_map, hn]
    · intro f
      obtain ⟨r, hr, hPr⟩ := hPsurj (T.symm f)
      obtain ⟨q, hq, hMq⟩ := phase_surj N r hr
      obtain ⟨g, hg, hSg⟩ := hSsurj q hq
      refine ⟨g, hg, ?_⟩
      change T (P (M (S g))) = f
      rw [hSg, show M q = r from hMq, hPr, T.apply_symm_apply]
    · intro g hg hg₂
      obtain ⟨hiS, hSlim⟩ := hSrep g hg hg₂
      let V (α : Positive) := sliceTransform N g α (hiS α α.property)
      have hV₂ (α : Positive) : MemLp (V α) 2 (spectralProduct N) := by
        obtain ⟨_, _, hu, _⟩ := slice_mixed_norm N g g hg hg α α α.property α.property
        exact hu
      let U (α : Positive) := (hV₂ α).toLp (V α)
      let W := S (hg₂.toLp g)
      -- Strong convergence of the slices is transported by the bounded product operator.
      have hU : Tendsto U regulator (𝓝 W) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' U W]
        refine hSlim.congr' (.of_forall fun α => ?_)
        exact eLpNorm_congr_ae (((hV₂ α).coeFn_toLp).sub ae_eq_rfl).symm
      have hA : Tendsto (fun α => A (U α)) regulator (𝓝 (A W)) :=
        A.continuous.continuousAt.tendsto.comp hU
      have hi (y : TodaState (N + 1)) :
          Integrable (fun a => giventalIntegral (N + 1) y a * g a) (sklyaninMeasure (N + 1)) := by
        let p := splitRow N y
        obtain ⟨_, hy, _⟩ := synthesis_regulated_factor N g hg p.1 p.2 1 zero_lt_one
        rw [← joinRow_apply, (splitRow N).symm_apply_apply] at hy
        exact hy
      refine ⟨hi, ?_⟩
      -- At every positive regulator the kernel-inclusive bound identifies the product lift.
      have hreg (α : Positive) : ∀ᵐ p ∂(volume : Measure (TodaState N × ℝ)),
          synthesis (N + 1) g hi (Fin.snoc p.1 p.2) =
            Complex.exp (↑((α : ℝ) * (trace p.1 - (N + 1 : ℝ) * p.2))) * A (U α) p := by
        let R (p : TodaState N × ℝ) := phase N p * V α p
        have hR : ContDiff ℝ ∞ R :=
          (phase_smooth N).mul (contDiff_sliceTransform N g hg α.property _)
        have hs (σ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) (t : ℝ) :
            R ((fun i => a (σ i)), t) = R (a, t) := by
          refine congrArg₂ (· * ·) (phase_perm N σ (a, t)) ?_
          apply integral_congr_ae (.of_forall fun b => ?_)
          unfold sliceIntegrand gammaProduct
          rw [Equiv.prod_comp σ (fun i => ∏ j, Complex.Gamma ((α : ℝ) +
            Complex.I * ↑(a i - b j)))]
        have hR₂ : MemLp R 2 (spectralProduct N) :=
          memLp_unit_mul (phase_smooth N).continuous.aestronglyMeasurable (norm_phase N) (hV₂ α)
        have hclass : M (U α) = hR₂.toLp R := by
          apply Lp.ext
          filter_upwards [coe_phaseMultiplier N (U α), (hV₂ α).coeFn_toLp, hR₂.coeFn_toLp]
            with p hM hUₚ hRₚ
          exact hM.trans ((congrArg (phase N p * ·) hUₚ).trans hRₚ.symm)
        have hfactor (x : TodaState N) (t : ℝ) :
            Integrable (fun a => giventalIntegral N x a * R (a, t)) (sklyaninMeasure N) ∧
            synthesis (N + 1) g hi (Fin.snoc x t) =
              Complex.exp (↑((α : ℝ) * (trace x - (N + 1 : ℝ) * t))) *
                ∫ a, giventalIntegral N x a * R (a, t) ∂sklyaninMeasure N := by
          obtain ⟨_, _, _, habs, he⟩ := synthesis_regulated_factor N g hg x t α α.property
          exact ⟨habs.congr (.of_forall fun a => mul_assoc _ _ _), he.trans
            (congrArg (_ * ·) (integral_congr_ae (.of_forall fun a => mul_assoc _ _ _)))⟩
        have hcut := synthesis_product_remove_cutoffs N P hPrep R hR hs hR₂
          (fun x t => (hfactor x t).1)
        filter_upwards [hcut] with p hp
        change synthesis (N + 1) g hi (Fin.snoc p.1 p.2) = _ * P (M (U α)) p
        rw [hclass, hp]
        exact (hfactor p.1 p.2).2
      -- Extract a common subsequence, then take the scalar limit at each spatial point.
      obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae'
      have hregₛ := ae_all_iff.2 (fun k => hreg (s k))
      have hval : Tendsto (Subtype.val : Positive → ℝ) regulator (𝓝[>] 0) :=
        tendsto_comap
      have hα : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 0) :=
        (hval.mono_right nhdsWithin_le_nhds).comp hs
      have hproduct : (fun p => A W p) =ᵐ[volume]
          fun p => synthesis (N + 1) g hi (Fin.snoc p.1 p.2) := by
        filter_upwards [hae, hregₛ] with p hp he
        have hlocal := regulatorPrefactor N (B := Metric.closedBall p 1)
          (isCompact_closedBall p 1).isBounded
        have hE := (hlocal.2.tendsto_at (Metric.mem_closedBall_self zero_le_one)).comp hα
        have hlim := hE.mul hp
        rw [one_mul] at hlim
        exact tendsto_nhds_unique (hlim.congr fun k => (he k).symm) tendsto_const_nhds
      -- Transfer the almost-everywhere representative along the volume-preserving row chart.
      have hout := Lp.coeFn_compMeasurePreserving (A W) (splitRow_preserving N)
      filter_upwards [hout, (splitRow_preserving N).quasiMeasurePreserving.ae hproduct]
        with y hy h'y
      change T (A W) y = synthesis (N + 1) g hi y
      rw [show T (A W) y = A W (splitRow N y) from hy]
      exact h'y.trans (congrArg (synthesis (N + 1) g hi)
        ((joinRow_apply N (splitRow N y)).symm.trans ((splitRow N).symm_apply_apply y)))

end

end PathLaws.Whittaker
