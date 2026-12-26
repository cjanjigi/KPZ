module

public import PathLaws.Whittaker.Synthesis
public import PathLaws.Whittaker.KernelSymmetry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open MeasureTheory Filter Set PathLaws.Polymer.OCY
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace PathLaws.Whittaker

noncomputable section

/-- Astra (K) bounds the kernel on the spatial support uniformly in the spectrum.
Finite-volume Cauchy–Schwarz gives the integrable spatial majorant. -/
private theorem compact_forward_majorant (N : ℕ) (f : TodaState N → ℂ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume) :
    ∃ C : ℝ, 0 ≤ C ∧ Integrable (fun x => C * ‖f x‖) volume ∧
      ∀ x a, ‖f x * giventalIntegral N x a‖ ≤ C * ‖f x‖ := by
  have h₀ : Continuous (fun x => (giventalIntegral N x 0).re) :=
    Complex.continuous_re.comp
      ((givental_kernel_domain N).1.comp (continuous_id.prodMk continuous_const))
  let image := (fun x => (giventalIntegral N x 0).re) '' tsupport f
  have hb : BddAbove image := hc.bddAbove_image h₀.continuousOn
  let C := max 0 (sSup image)
  have hC : 0 ≤ C := le_max_left _ _
  -- The indicator of the spatial support acts trivially on f.
  have hf₁ : Integrable f volume := by
    have hi := integrableOn_Lp_of_measure_ne_top (hf.toLp f) (by norm_num)
      hc.measure_lt_top.ne
    have hif : IntegrableOn f (tsupport f) volume := hi.congr hf.coeFn_toLp.restrict
    exact hif.integrable_of_forall_notMem_eq_zero fun _ hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨C, hC, hf₁.norm.const_mul C, fun x a => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hk : ‖giventalIntegral N x a‖ ≤ C :=
      ((givental_kernel_domain N).2 x a).trans
        ((le_csSup hb ⟨x, hx, rfl⟩).trans (le_max_right _ _))
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Dominated convergence with Astra's spatial majorant gives continuity of the
guarded transform and bounds it by the integral of the majorant. -/
private theorem compact_forward_continuous (N : ℕ) (f : TodaState N → ℂ)
    {M : TodaState N → ℝ} (hM : Integrable M volume)
    (hbound : ∀ x a, ‖f x * giventalIntegral N x a‖ ≤ M x)
    (hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume) :
    Continuous (whittakerTransform N f hF) ∧
      ∀ a, ‖whittakerTransform N f hF a‖ ≤ ∫ x, M x := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro a
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact .of_forall fun b => (hF b).aestronglyMeasurable
    · exact .of_forall fun b => ae_of_all _ fun x => hbound x b
    · exact hM
    · exact ae_of_all _ fun x =>
        (continuous_const.mul ((givental_kernel_domain N).1.comp
          (continuous_const.prodMk continuous_id))).continuousAt.tendsto
  · intro a
    exact norm_integral_le_of_norm_le hM (ae_of_all _ fun x => hbound x a)

/-- Absolute Fubini in the adjoint pairing of Astra §9, with the spatial
majorant from (K) times the norm of the compact spectral test. -/
private theorem compact_forward_pairing (N : ℕ) (f g : TodaState N → ℂ)
    (hf : MemLp f 2 volume) (hg : spectralTest N g)
    {M : TodaState N → ℝ} (hM : Integrable M volume)
    (hbound : ∀ x a, ‖f x * giventalIntegral N x a‖ ≤ M x)
    (hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume)
    (hi : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N))
    (v : Lp ℂ 2 (volume : Measure (TodaState N)))
    (hv : (fun x => v x) =ᵐ[volume] synthesis N g hi) :
    Integrable (fun a => whittakerTransform N f hF (-a) * star (g a)) (sklyaninMeasure N) ∧
      ⟪v, hf.toLp f⟫_ℂ =
        ∫ a, whittakerTransform N f hF (-a) * star (g a) ∂sklyaninMeasure N := by
  let μ := sklyaninMeasure N
  let : SigmaFinite μ := (sklyanin_measure_properties N).1
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  have hg₁ : Integrable g μ := hg.2.1.continuous.integrable_of_hasCompactSupport hg.1
  let B (x a : TodaState N) := (f x * giventalIntegral N x (-a)) * star (g a)
  have hB : Integrable (Function.uncurry B) (volume.prod μ) := by
    -- The support of g is already included in its integrable norm.
    apply (hM.mul_prod hg₁.norm).mono'
    · have hψ : Continuous (fun p : TodaState N × TodaState N =>
          giventalIntegral N p.1 (-p.2)) :=
        (givental_kernel_domain N).1.comp (continuous_fst.prodMk continuous_snd.neg)
      exact ((hf.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable).mul
        (hg.2.1.continuous.star.comp continuous_snd).aestronglyMeasurable)
    · exact ae_of_all _ fun p => by
        change ‖B p.1 p.2‖ ≤ M p.1 * ‖g p.2‖
        dsimp only [B]
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hbound p.1 (-p.2)) (norm_nonneg _)
  -- Conjugation of the synthesis kernel reflects the spectral coordinate.
  have hleft (x : TodaState N) :
      f x * star (synthesis N g hi x) = ∫ a, B x a ∂μ := by
    change f x * (starRingEnd ℂ) (∫ a, giventalIntegral N x a * g a ∂μ) =
      ∫ a, B x a ∂μ
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      dsimp only [B]
      rw [givental_neg, map_mul, mul_assoc]
      rfl
  have hright (a : TodaState N) :
      (∫ x, B x a) = whittakerTransform N f hF (-a) * star (g a) := by
    exact integral_mul_const _ _
  refine ⟨hB.integral_prod_right.congr (ae_of_all _ hright), ?_⟩
  calc
    ⟪v, hf.toLp f⟫_ℂ = ∫ x, (∫ a, B x a ∂μ) ∂volume := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hv] with x hx hvx
      simp only [RCLike.inner_apply, hx, hvx]
      exact hleft x
    _ = ∫ a, (∫ x, B x a ∂volume) ∂μ := integral_integral_swap hB
    _ = ∫ a, whittakerTransform N f hF (-a) * star (g a) ∂μ := by
      exact integral_congr_ae (ae_of_all _ hright)

private def symmetricSpectrum (N : ℕ) : Submodule ℂ (Lp ℂ 2 (sklyaninMeasure N)) :=
  ⨅ σ : Equiv.Perm (Fin (N + 1)), LinearMap.ker
    (Lp.compMeasurePreservingₗ ℂ _ ((sklyanin_measure_properties N).2.2.2 σ) - LinearMap.id)

private theorem mem_symmetricSpectrum {N : ℕ} {u : Lp ℂ 2 (sklyaninMeasure N)} :
    u ∈ symmetricSpectrum N ↔ SymmetricLp N u := by
  simp only [symmetricSpectrum, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h σ
    have he := Lp.coeFn_compMeasurePreserving u ((sklyanin_measure_properties N).2.2.2 σ)
    have hfix : Lp.compMeasurePreserving _ ((sklyanin_measure_properties N).2.2.2 σ) u = u :=
      h σ
    rw [hfix] at he
    exact he.symm
  · intro h σ
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving u
      ((sklyanin_measure_properties N).2.2.2 σ)).trans (h σ))

private theorem spectralTest_toLp_symmetric {N : ℕ} {g : TodaState N → ℂ}
    (hg : spectralTest N g) (hg₂ : MemLp g 2 (sklyaninMeasure N)) :
    SymmetricLp N (hg₂.toLp g) := by
  intro σ
  have hσ := (sklyanin_measure_properties N).2.2.2 σ
  filter_upwards [hσ.quasiMeasurePreserving.ae_eq_comp hg₂.coeFn_toLp, hg₂.coeFn_toLp]
    with a ha ha'
  exact ha.trans ((hg.2.2 σ a).trans ha'.symm)

/-- A product of one-dimensional bumps gives a symmetric spectral cutoff
equal to one on the entire closed ball of radius n. -/
private theorem spectral_cutoff (N n : ℕ) :
    ∃ χ : TodaState N → ℂ, spectralTest N χ ∧
      (∀ a, star (χ a) = χ a) ∧ (∀ a, ‖χ a‖ ≤ 1) ∧
      ∀ a, ‖a‖ ≤ n → χ a = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let χ (a : TodaState N) : ℂ := ∏ i, (b (a i) : ℂ)
  refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : TodaState N) b.rOut).of_isClosed_subset
      (isClosed_tsupport χ)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg b.rOut_pos.le]
    intro i
    by_contra! h
    exact ha (Finset.prod_eq_zero (Finset.mem_univ i) (by
      have hi : b.rOut ≤ dist (a i) 0 := by simpa only [dist_zero_right] using h.le
      rw [b.zero_of_le_dist hi, Complex.ofReal_zero]))
  · exact contDiff_prod fun i _ =>
      Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_apply ℝ ℝ i))
  · intro σ a
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  · intro a
    change starRingEnd ℂ (χ a) = χ a
    simp [χ]
  · intro a
    dsimp only [χ]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact b.le_one
  · intro a ha
    apply Finset.prod_eq_one
    intro i _
    have hi : ‖a i‖ ≤ (n : ℝ) := (norm_le_pi_norm a i).trans ha
    have hib : a i ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖a i‖ ≤ (n : ℝ) + 1
      exact hi.trans (le_add_of_nonneg_right zero_le_one)
    rw [b.one_of_mem_closedBall hib, Complex.ofReal_one]

/-- Symmetric test density identifies a locally square-integrable representative
via bounded symmetric cutoffs on an exhaustion of the spectral space. -/
private theorem spectral_eq_of_test_pairings (N : ℕ) {H : TodaState N → ℂ}
    (hH : Continuous H) {R : ℝ} (hR : ∀ a, ‖H a‖ ≤ R)
    (hHs : ∀ (σ : Equiv.Perm (Fin (N + 1))) a, H (fun i => a (σ i)) = H a)
    (u : Lp ℂ 2 (sklyaninMeasure N)) (hu : SymmetricLp N u)
    (hpair : ∀ g, spectralTest N g → ∀ hg₂ : MemLp g 2 (sklyaninMeasure N),
      Integrable (fun a => H a * star (g a)) (sklyaninMeasure N) ∧
        ⟪hg₂.toLp g, u⟫_ℂ = ∫ a, H a * star (g a) ∂sklyaninMeasure N) :
    H =ᵐ[sklyaninMeasure N] ⇑u := by
  let μ := sklyaninMeasure N
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  have hloc (n : ℕ) : ∀ᵐ a ∂μ, ‖a‖ ≤ (n : ℝ) → H a = u a := by
    obtain ⟨χ, hχ, hχstar, hχle, hχone⟩ := spectral_cutoff N n
    let w (a : TodaState N) := (H a - u a) * χ a
    have hχ₂ : MemLp χ 2 μ := hχ.2.1.continuous.memLp_of_hasCompactSupport hχ.1
    have hw : MemLp w 2 μ := by
      have hm := hχ.2.1.continuous.aestronglyMeasurable (μ := μ)
      have hHχ : MemLp (H * χ) 2 μ :=
        hχ₂.of_le_mul (c := R) (hH.aestronglyMeasurable.mul hm) (ae_of_all _ fun a => by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_mul_of_nonneg_right (hR a) (norm_nonneg _))
      have huχ : MemLp (⇑u * χ) 2 μ :=
        (Lp.memLp u).of_le ((Lp.aestronglyMeasurable u).mul hm) (ae_of_all _ fun a => by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hχle a))
      convert hHχ.sub huχ using 1
      ext a
      exact sub_mul _ _ _
    have hws (σ : Equiv.Perm (Fin (N + 1))) :
        (fun a => w (fun i => a (σ i))) =ᵐ[μ] w := by
      filter_upwards [hu σ] with a ha
      change u (fun i => a (σ i)) = u a at ha
      simp only [w, hHs σ, hχ.2.2 σ, ha]
    -- A cutoff can be absorbed into a test, so the localized difference is orthogonal.
    have horth (g : TodaState N → ℂ) (hg : spectralTest N g) (hg₂ : MemLp g 2 μ) :
        ⟪hg₂.toLp g, hw.toLp w⟫_ℂ = 0 := by
      let t (a : TodaState N) := χ a * g a
      have ht : spectralTest N t := ⟨hχ.1.mul_right, hχ.2.1.mul hg.2.1,
        fun σ a => by simp only [t, hχ.2.2 σ, hg.2.2 σ]⟩
      have ht₂ : MemLp t 2 μ := ht.2.1.continuous.memLp_of_hasCompactSupport ht.1
      obtain ⟨hHt, hp⟩ := hpair t ht ht₂
      have he : ⟪ht₂.toLp t, u⟫_ℂ = ∫ a, u a * star (t a) ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ht₂.coeFn_toLp] with a ha
        simp only [RCLike.inner_apply, ha]
        rfl
      have hut : Integrable (fun a => u a * star (t a)) μ := by
        apply (L2.integrable_inner (𝕜 := ℂ) (ht₂.toLp t) u).congr
        filter_upwards [ht₂.coeFn_toLp] with a ha
        simp only [RCLike.inner_apply, ha]
        rfl
      rw [L2.inner_def]
      calc
        _ = ∫ a, (H a * star (t a) - u a * star (t a)) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg₂.coeFn_toLp, hw.coeFn_toLp] with a ha hwa
          simp only [RCLike.inner_apply, ha, hwa]
          change ((H a - u a) * χ a) * star (g a) = _
          simp only [t, star_mul, hχstar]
          ring
        _ = 0 := by rw [integral_sub hHt hut, ← hp, ← he, sub_self]
    -- The installed density theorem approximates the localized difference in L².
    obtain ⟨g, hg, hlim⟩ := (symmetric_test_density N).1 w hw hws
    let hg₂ (k : ℕ) : MemLp (g k) 2 μ :=
      (hg k).2.1.continuous.memLp_of_hasCompactSupport (hg k).1
    have hlim₂ : Tendsto (fun k => (hg₂ k).toLp (g k)) atTop (𝓝 (hw.toLp w)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hlim.congr' (.of_forall fun k => ?_)
      exact eLpNorm_congr_ae (((hg₂ k).coeFn_toLp.sub hw.coeFn_toLp).symm)
    have hcont : Continuous (fun z : Lp ℂ 2 μ => ⟪z, hw.toLp w⟫_ℂ) :=
      continuous_id.inner continuous_const
    have hlimInner := hcont.continuousAt.tendsto.comp hlim₂
    have hwzero : hw.toLp w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      exact tendsto_nhds_unique (hlimInner.congr' (.of_forall fun k => horth (g k) (hg k) (hg₂ k)))
        tendsto_const_nhds
    filter_upwards [hw.coeFn_toLp, Lp.coeFn_zero ℂ (2 : ℝ≥0∞) μ] with a ha hz har
    rw [hwzero, hz] at ha
    exact sub_eq_zero.mp (by simpa only [w, hχone a har, mul_one, Pi.zero_apply] using ha.symm)
  filter_upwards [ae_all_iff.mpr hloc] with a ha
  obtain ⟨n, hn⟩ := exists_nat_ge ‖a‖
  exact ha n hn

/-- The compact-input norm identity in the installed Givental and Sklyanin normalization,
Kozlowski's forward isometry and Astra §9. -/
theorem whittaker_plancherel_compact (N : ℕ) (f : TodaState N → ℂ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume) :
    ∃ hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume,
      let F := whittakerTransform N f hF
      MemLp F 2 (sklyaninMeasure N) ∧
        eLpNorm F 2 (sklyaninMeasure N) = eLpNorm f 2 volume := by
  let μ := sklyaninMeasure N
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  obtain ⟨_, _, hM, hbound⟩ := compact_forward_majorant N f hc hf
  -- Astra (K) gives the guard for the positive-phase formula at every spectral row.
  have hF (a : TodaState N) : Integrable (fun x => f x * giventalIntegral N x a) volume :=
    hM.mono' (hf.aestronglyMeasurable.mul
      ((givental_kernel_domain N).1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun x => hbound x a)
  refine ⟨hF, ?_⟩
  let F := whittakerTransform N f hF
  let H (a : TodaState N) := F (-a)
  obtain ⟨hFc, hFb⟩ := compact_forward_continuous N f hM hbound hF
  -- Kernel permutation symmetry passes through the absolutely convergent integral.
  have hHs (σ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) :
      H (fun i => a (σ i)) = H a := by
    change (∫ x, f x * giventalIntegral N x (fun i => (-a) (σ i))) =
      ∫ x, f x * giventalIntegral N x (-a)
    simp only [givental_spectral_perm]
  -- Invert synthesis on its symmetric domain. Its isometry identifies this
  -- preimage with the adjoint through the inner products on spectral tests.
  obtain ⟨D, hDnorm, hDsurj, hDrep⟩ := synthesis_unitary N
  obtain ⟨u, hu, hDu⟩ := hDsurj (hf.toLp f)
  let I : symmetricSpectrum N →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (TodaState N)) :=
    ⟨D.toLinearMap.comp (symmetricSpectrum N).subtype,
      fun g => hDnorm g (mem_symmetricSpectrum.mp g.property)⟩
  have hHu : H =ᵐ[μ] ⇑u := by
    apply spectral_eq_of_test_pairings N (hFc.comp continuous_neg) (fun a => hFb (-a)) hHs u hu
    intro g hg hg₂
    obtain ⟨hi, hrep⟩ := hDrep g hg hg₂
    obtain ⟨hgi, hp⟩ := compact_forward_pairing N f g hf hg hM hbound hF hi _ hrep
    refine ⟨hgi, ?_⟩
    let gt : symmetricSpectrum N :=
      ⟨hg₂.toLp g, mem_symmetricSpectrum.mpr (spectralTest_toLp_symmetric hg hg₂)⟩
    let ut : symmetricSpectrum N := ⟨u, mem_symmetricSpectrum.mpr hu⟩
    have hinner := I.inner_map_map gt ut
    change ⟪D (hg₂.toLp g), D u⟫_ℂ = ⟪hg₂.toLp g, u⟫_ℂ at hinner
    rw [hDu] at hinner
    exact hinner.symm.trans hp
  -- Spectral negation preserves Sklyanin measure, so reflection preserves the
  -- seminorm of the adjoint representative and gives the positive-phase result.
  have hH₂ : MemLp H 2 μ := (Lp.memLp u).ae_eq hHu.symm
  have href := (sklyanin_measure_properties N).2.2.1
  have heq : H ∘ (fun a : TodaState N => -a) = F := by
    funext a
    exact congrArg F (neg_neg a)
  have hF₂ : MemLp F 2 μ := heq ▸ hH₂.comp_measurePreserving href
  refine ⟨hF₂, ?_⟩
  change eLpNorm F 2 μ = eLpNorm f 2 volume
  calc
    eLpNorm F 2 μ = eLpNorm H 2 μ :=
      heq ▸ eLpNorm_comp_measurePreserving hH₂.aestronglyMeasurable href
    _ = eLpNorm u 2 μ := eLpNorm_congr_ae hHu
    _ = eLpNorm f 2 volume := by
      have hn : ‖u‖ = ‖hf.toLp f‖ := (hDnorm u hu).symm.trans (congrArg norm hDu)
      rw [← Lp.enorm_def, ← Lp.enorm_toLp hf, ← ofReal_norm, ← ofReal_norm, hn]

end
end PathLaws.Whittaker
