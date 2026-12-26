module

public import PathLaws.Whittaker.ForwardCompact
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Set PathLaws.Polymer.OCY
open scoped ENNReal InnerProductSpace Topology

namespace PathLaws.Whittaker

noncomputable section

private abbrev SpatialLp (N : ℕ) := Lp ℂ 2 (volume : Measure (TodaState N))
private abbrev SpectralLp (N : ℕ) := Lp ℂ 2 (sklyaninMeasure N)

private def symmetricSpace (N : ℕ) : Submodule ℂ (SpectralLp N) :=
  ⨅ σ : Equiv.Perm (Fin (N + 1)), LinearMap.ker
    (Lp.compMeasurePreservingₗ ℂ _ ((sklyanin_measure_properties N).2.2.2 σ) - LinearMap.id)

private theorem mem_symmetricSpace {N : ℕ} {g : SpectralLp N} :
    g ∈ symmetricSpace N ↔ SymmetricLp N g := by
  simp only [symmetricSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h σ
    have he := Lp.coeFn_compMeasurePreserving g ((sklyanin_measure_properties N).2.2.2 σ)
    have hfix : Lp.compMeasurePreserving _ ((sklyanin_measure_properties N).2.2.2 σ) g = g :=
      h σ
    rw [hfix] at he
    exact he.symm
  · intro h σ
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving g
      ((sklyanin_measure_properties N).2.2.2 σ)).trans (h σ))

private theorem toLp_symmetric {N : ℕ} {g : TodaState N → ℂ}
    (hg : MemLp g 2 (sklyaninMeasure N))
    (hs : ∀ (σ : Equiv.Perm (Fin (N + 1))) a, g (fun i => a (σ i)) = g a) :
    SymmetricLp N (hg.toLp g) := by
  intro σ
  have hσ := (sklyanin_measure_properties N).2.2.2 σ
  filter_upwards [hσ.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp, hg.coeFn_toLp]
    with a ha ha'
  exact ha.trans ((hs σ a).trans ha'.symm)

private def spectralReflection (N : ℕ) : SpectralLp N →ₗᵢ[ℂ] SpectralLp N :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun a : TodaState N => -a)
    (sklyanin_measure_properties N).2.2.1

private theorem coe_spectralReflection (N : ℕ) (g : SpectralLp N) :
    ⇑(spectralReflection N g) =ᵐ[sklyaninMeasure N] fun a => g (-a) :=
  Lp.coeFn_compMeasurePreserving g (sklyanin_measure_properties N).2.2.1

private theorem spectralReflection_involutive (N : ℕ) :
    Function.Involutive (spectralReflection N) := by
  intro g
  have hneg := (sklyanin_measure_properties N).2.2.1
  apply Lp.ext
  filter_upwards [coe_spectralReflection N (spectralReflection N g),
    hneg.quasiMeasurePreserving.ae_eq_comp (coe_spectralReflection N g)] with a h₁ h₂
  exact h₁.trans (h₂.trans (congrArg g (neg_neg a)))

private theorem spectralReflection_symmetric {N : ℕ} {g : SpectralLp N}
    (hg : SymmetricLp N g) : SymmetricLp N (spectralReflection N g) := by
  intro σ
  have h := coe_spectralReflection N g
  filter_upwards [((sklyanin_measure_properties N).2.2.2 σ).quasiMeasurePreserving.ae_eq_comp h,
    (sklyanin_measure_properties N).2.2.1.quasiMeasurePreserving.ae_eq_comp (hg σ), h]
    with a h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- Astra (K) gives an integrable spatial majorant for the absolute Fubini
pairing in Astra §9. -/
private theorem spatial_majorant (N : ℕ) (f : TodaState N → ℂ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume) :
    ∃ M : TodaState N → ℝ, Integrable M volume ∧
      ∀ x a, ‖f x * giventalIntegral N x a‖ ≤ M x := by
  have h₀ : Continuous (fun x => (giventalIntegral N x 0).re) :=
    Complex.continuous_re.comp
      ((givental_kernel_domain N).1.comp (continuous_id.prodMk continuous_const))
  let image := (fun x => (giventalIntegral N x 0).re) '' tsupport f
  have hb : BddAbove image := hc.bddAbove_image h₀.continuousOn
  let C := max 0 (sSup image)
  -- Finite-volume Cauchy–Schwarz gives integrability on the spatial support.
  have hf₁ : Integrable f volume := by
    have hi := integrableOn_Lp_of_measure_ne_top (hf.toLp f) (by norm_num)
      hc.measure_lt_top.ne
    have hif : IntegrableOn f (tsupport f) volume := hi.congr hf.coeFn_toLp.restrict
    exact hif.integrable_of_forall_notMem_eq_zero fun _ hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨fun x => C * ‖f x‖, hf₁.norm.const_mul C, fun x a => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hk : ‖giventalIntegral N x a‖ ≤ C :=
      ((givental_kernel_domain N).2 x a).trans
        ((le_csSup hb ⟨x, hx, rfl⟩).trans (le_max_right _ _))
    change ‖f x * giventalIntegral N x a‖ ≤ C * ‖f x‖
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero, mul_zero, le_refl]

/-- The compact pairing in Astra §9, with the spatial majorant from (K) times
the norm of the compact spectral test. -/
private theorem compact_pairing (N : ℕ) (f g : TodaState N → ℂ)
    (hf : MemLp f 2 volume) (hg : spectralTest N g)
    {M : TodaState N → ℝ} (hM : Integrable M volume)
    (hbound : ∀ x a, ‖f x * giventalIntegral N x a‖ ≤ M x)
    (hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume)
    (hi : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N))
    (v : SpatialLp N) (hv : ⇑v =ᵐ[volume] synthesis N g hi) :
    Integrable (fun a => whittakerTransform N f hF (-a) * star (g a)) (sklyaninMeasure N) ∧
      ⟪v, hf.toLp f⟫_ℂ =
        ∫ a, whittakerTransform N f hF (-a) * star (g a) ∂sklyaninMeasure N := by
  let μ := sklyaninMeasure N
  let : SigmaFinite μ := (sklyanin_measure_properties N).1
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  have hg₁ : Integrable g μ := hg.2.1.continuous.integrable_of_hasCompactSupport hg.1
  let B (x a : TodaState N) := (f x * giventalIntegral N x (-a)) * star (g a)
  have hB : Integrable (Function.uncurry B) (volume.prod μ) := by
    apply (hM.mul_prod hg₁.norm).mono'
    · have hψ : Continuous (fun p : TodaState N × TodaState N =>
          giventalIntegral N p.1 (-p.2)) :=
        (givental_kernel_domain N).1.comp (continuous_fst.prodMk continuous_snd.neg)
      exact (hf.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable).mul
        (hg.2.1.continuous.star.comp continuous_snd).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        change ‖B p.1 p.2‖ ≤ M p.1 * ‖g p.2‖
        dsimp only [B]
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hbound p.1 (-p.2)) (norm_nonneg _)
  -- Conjugating synthesis reflects its spectral argument.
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
      (∫ x, B x a) = whittakerTransform N f hF (-a) * star (g a) :=
    integral_mul_const _ _
  refine ⟨hB.integral_prod_right.congr (ae_of_all _ hright), ?_⟩
  calc
    ⟪v, hf.toLp f⟫_ℂ = ∫ x, (∫ a, B x a ∂μ) ∂volume := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hv] with x hx hvx
      simp only [RCLike.inner_apply, hx, hvx]
      exact hleft x
    _ = ∫ a, (∫ x, B x a ∂volume) ∂μ := integral_integral_swap hB
    _ = ∫ a, whittakerTransform N f hF (-a) * star (g a) ∂μ :=
      integral_congr_ae (ae_of_all _ hright)

/-- Astra §9 identifies the inverse synthesis with the reflected compact
forward integral. The compact Plancherel theorem supplies its square integrability. -/
private theorem compact_inverse_representative (N : ℕ) (f : TodaState N → ℂ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume)
    (D : SpectralLp N →L[ℂ] SpatialLp N) (I : symmetricSpace N ≃ₗᵢ[ℂ] SpatialLp N)
    (hI : ∀ g : symmetricSpace N, I g = D g)
    (hDrep : ∀ (g : TodaState N → ℂ), spectralTest N g →
      ∀ hg₂ : MemLp g 2 (sklyaninMeasure N),
        ∃ hi : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N),
          ⇑(D (hg₂.toLp g)) =ᵐ[volume] synthesis N g hi) :
    ∃ hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume,
      (fun a => (I.symm (hf.toLp f) : SpectralLp N) a) =ᵐ[sklyaninMeasure N]
        fun a => whittakerTransform N f hF (-a) := by
  let μ := sklyaninMeasure N
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  obtain ⟨hF, hF₂, _⟩ := whittaker_plancherel_compact N f hc hf
  obtain ⟨M, hM, hbound⟩ := spatial_majorant N f hc hf
  let H (a : TodaState N) := whittakerTransform N f hF (-a)
  have hH : MemLp H 2 μ := hF₂.comp_measurePreserving (sklyanin_measure_properties N).2.2.1
  let u := I.symm (hf.toLp f)
  have hHs : SymmetricLp N (hH.toLp H) := by
    apply toLp_symmetric hH
    intro σ a
    change (∫ x, f x * giventalIntegral N x (fun i => (-a) (σ i))) =
      ∫ x, f x * giventalIntegral N x (-a)
    simp only [givental_spectral_perm]
  let w : symmetricSpace N := ⟨hH.toLp H, mem_symmetricSpace.mpr hHs⟩
  -- The two symmetric classes have identical pairings against every spectral test.
  have hpair (g : TodaState N → ℂ) (hg : spectralTest N g)
      (hg₂ : MemLp g 2 μ) :
      ⟪hg₂.toLp g, (u : SpectralLp N)⟫_ℂ = ⟪hg₂.toLp g, (w : SpectralLp N)⟫_ℂ := by
    obtain ⟨hi, hrep⟩ := hDrep g hg hg₂
    let gt : symmetricSpace N := ⟨hg₂.toLp g, mem_symmetricSpace.mpr
      (toLp_symmetric hg₂ hg.2.2)⟩
    have hinner := I.inner_map_map gt u
    rw [hI gt, I.apply_symm_apply] at hinner
    calc
      _ = ⟪D (hg₂.toLp g), hf.toLp f⟫_ℂ := hinner.symm
      _ = ∫ a, H a * star (g a) ∂μ :=
        (compact_pairing N f g hf hg hM hbound hF hi _ hrep).2
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg₂.coeFn_toLp, hH.coeFn_toLp] with a ha hb
        change H a * star (g a) = ⟪hg₂.toLp g a, hH.toLp H a⟫_ℂ
        rw [ha, hb]
        rfl
  -- Approximate the difference by symmetric tests and pass to its self-pairing.
  let d : symmetricSpace N := u - w
  obtain ⟨g, hg, hlim⟩ := (symmetric_test_density N).1 (⇑(d : SpectralLp N))
    (Lp.memLp _) (mem_symmetricSpace.mp d.property)
  let hg₂ (k : ℕ) : MemLp (g k) 2 μ :=
    (hg k).2.1.continuous.memLp_of_hasCompactSupport (hg k).1
  have hgLim : Tendsto (fun k => (hg₂ k).toLp (g k)) atTop (𝓝 (d : SpectralLp N)) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg₂ (⇑(d : SpectralLp N))
      (Lp.memLp (d : SpectralLp N))).mpr hlim
    simpa only [Lp.toLp_coeFn] using h
  have hzero : (d : SpectralLp N) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    apply tendsto_nhds_unique
      (hgLim.inner (tendsto_const_nhds (x := (d : SpectralLp N))))
    apply tendsto_const_nhds.congr'
    exact .of_forall fun k => by
      change 0 = ⟪(hg₂ k).toLp (g k), (u : SpectralLp N) - (w : SpectralLp N)⟫_ℂ
      rw [inner_sub_right, hpair (g k) (hg k) (hg₂ k), sub_self]
  have he : (u : SpectralLp N) = (w : SpectralLp N) := sub_eq_zero.mp hzero
  exact ⟨hF, he ▸ hH.coeFn_toLp⟩

private def spatialBox (N n : ℕ) : Set (TodaState N) :=
  Metric.closedBall 0 (n : ℝ)

private theorem eventually_mem_spatialBox {N : ℕ} (x : TodaState N) :
    ∀ᶠ n in atTop, x ∈ spatialBox N n := by
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hm.trans (Nat.cast_le.mpr hn))

private theorem compact_truncation {N n : ℕ} (f : TodaState N → ℂ) :
    HasCompactSupport ((spatialBox N n).indicator f) := by
  apply (isCompact_closedBall (0 : TodaState N) (n : ℝ)).of_isClosed_subset
    (isClosed_tsupport _)
  exact closure_minimal Set.support_indicator_subset Metric.isClosed_closedBall

/-- The spatial compact-box approximation in the extension of Kozlowski's
forward isometry. The squared difference is dominated by the squared input norm. -/
private theorem truncation_tendsto {N : ℕ} (f : TodaState N → ℂ) (hf : MemLp f 2 volume) :
    Tendsto
      (fun n : ℕ => (hf.indicator (Metric.isClosed_closedBall (x := (0 : TodaState N))
        (ε := (n : ℝ))).measurableSet).toLp ((spatialBox N n).indicator f))
      atTop (𝓝 (hf.toLp f)) := by
  let fn (n : ℕ) := (spatialBox N n).indicator f
  have hfn (n : ℕ) : MemLp (fn n) 2 volume :=
    hf.indicator Metric.isClosed_closedBall.measurableSet
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hfn f hf).mpr
  let sq (g : TodaState N → ℂ) (x : TodaState N) : ℝ≥0∞ := ‖g x‖ₑ ^ (2 : ℝ)
  have hmeas (n : ℕ) := ((hfn n).sub hf).aestronglyMeasurable
  have hSq : Tendsto (fun n => ∫⁻ x, sq (fn n - f) x) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure (TodaState N)))]
    apply tendsto_lintegral_of_dominated_convergence' (sq f)
    · intro n
      exact (hmeas n).enorm.pow_const _
    · intro n
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ spatialBox N n
        · simp [sq, fn, indicator_of_mem hx]
        · simp [sq, fn, indicator_of_notMem hx]
    · have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        two_ne_zero ENNReal.ofNat_ne_top hf.eLpNorm_lt_top
      simpa only [sq, ENNReal.toReal_ofNat] using hfin.ne
    · exact ae_of_all _ fun x =>
        tendsto_const_nhds.congr' ((eventually_mem_spatialBox x).mono fun n hn => by
          simp [sq, fn, indicator_of_mem hn])
  have hroot := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
    show ∀ n, eLpNorm (fn n - f) 2 volume = (∫⁻ x, sq (fn n - f) x) ^ (2 : ℝ)⁻¹ from
      fun n => by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hmeas n)]
        norm_num [eLpNorm', sq]] using hroot

/-- The unique forward isometry with the guarded integral representative and symmetric
range, Kozlowski's forward isometry and Astra §9. -/
theorem existsUnique_whittaker_plancherel (N : ℕ) :
    ∃! U : Lp ℂ 2 (volume : Measure (TodaState N)) →ₗᵢ[ℂ] Lp ℂ 2 (sklyaninMeasure N),
      (∀ (f : TodaState N → ℂ) (hf : MemLp f 2 volume)
          (hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume),
        (fun a => U (hf.toLp f) a) =ᵐ[sklyaninMeasure N] whittakerTransform N f hF) ∧
      (∀ g : Lp ℂ 2 (sklyaninMeasure N),
        g ∈ Set.range U ↔
          ∀ σ : Equiv.Perm (Fin (N + 1)),
            (fun a : TodaState N => g (fun i => a (σ i))) =ᵐ[sklyaninMeasure N] (fun a => g a)) := by
  -- Invert unitary synthesis on the symmetric space, then reflect the spectrum.
  obtain ⟨D, hDnorm, hDsurj, hDrep⟩ := synthesis_unitary N
  let J : symmetricSpace N →ₗᵢ[ℂ] SpatialLp N :=
    ⟨D.toLinearMap.comp (symmetricSpace N).subtype,
      fun g => hDnorm g (mem_symmetricSpace.mp g.property)⟩
  let I := LinearIsometryEquiv.ofSurjective J (fun f => by
    obtain ⟨g, hg, hgf⟩ := hDsurj f
    exact ⟨⟨g, mem_symmetricSpace.mpr hg⟩, hgf⟩)
  let U := (spectralReflection N).comp ((symmetricSpace N).subtypeₗᵢ.comp I.symm.toLinearIsometry)
  have hcompact (f : TodaState N → ℂ) (hc : HasCompactSupport f) (hf : MemLp f 2 volume) :
      ∃ hF : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume,
        ⇑(U (hf.toLp f)) =ᵐ[sklyaninMeasure N] whittakerTransform N f hF := by
    obtain ⟨hF, hrep⟩ := compact_inverse_representative N f hc hf D I (fun _ => rfl) hDrep
    refine ⟨hF, ?_⟩
    have hneg := (sklyanin_measure_properties N).2.2.1
    filter_upwards [coe_spectralReflection N (I.symm (hf.toLp f) : SpectralLp N),
      hneg.quasiMeasurePreserving.ae_eq_comp hrep] with a h₁ h₂
    exact h₁.trans (h₂.trans (congrArg (whittakerTransform N f hF) (neg_neg a)))
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · intro f hf hF
    -- Spatial truncations converge in L². Continuity gives convergence of their images.
    let fn (n : ℕ) := (spatialBox N n).indicator f
    have hfn (n : ℕ) : MemLp (fn n) 2 volume :=
      hf.indicator Metric.isClosed_closedBall.measurableSet
    have hlim : Tendsto (fun n => U ((hfn n).toLp (fn n))) atTop (𝓝 (U (hf.toLp f))) :=
      U.continuous.continuousAt.tendsto.comp (truncation_tendsto f hf)
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hlim
    have hm := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hLp
    obtain ⟨s, hs, hsub⟩ := hm.exists_seq_tendsto_ae
    choose hi hrep using fun n => hcompact (fn n) (compact_truncation f) (hfn n)
    -- The guard dominates each truncated spatial integrand at any fixed spectrum.
    have hpoint (a : TodaState N) :
        Tendsto (fun n => whittakerTransform N (fn n) (hi n) a) atTop
          (𝓝 (whittakerTransform N f hF a)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖f x * giventalIntegral N x a‖)
      · exact fun n => (hi n a).aestronglyMeasurable
      · exact (hF a).norm
      · intro n
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ spatialBox N n
          · simp only [fn, indicator_of_mem hx, le_refl]
          · simp only [fn, indicator_of_notMem hx, zero_mul, norm_zero, norm_nonneg]
      · exact ae_of_all _ fun x =>
          tendsto_const_nhds.congr' ((eventually_mem_spatialBox x).mono fun n hn => by
            exact congrArg (· * giventalIntegral N x a) (indicator_of_mem hn f).symm)
    -- The selected subsequence has the pointwise integral limit and the L² limit a.e.
    filter_upwards [hsub, ae_all_iff.mpr hrep] with a ha hr
    exact tendsto_nhds_unique (ha.congr' (.of_forall fun k => hr (s k)))
      ((hpoint a).comp hs.tendsto_atTop)
  · intro g
    change g ∈ Set.range U ↔ SymmetricLp N g
    constructor
    · rintro ⟨f, rfl⟩
      exact spectralReflection_symmetric (mem_symmetricSpace.mp (I.symm f).property)
    · intro hg
      let w : symmetricSpace N := ⟨spectralReflection N g,
        mem_symmetricSpace.mpr (spectralReflection_symmetric hg)⟩
      refine ⟨I w, ?_⟩
      change spectralReflection N (I.symm (I w) : SpectralLp N) = g
      rw [I.symm_apply_apply]
      exact spectralReflection_involutive N g
  · intro V hV
    -- Continuity extends agreement on compact truncations to every spatial class.
    ext1 z
    let f : TodaState N → ℂ := z
    have hf : MemLp f 2 volume := Lp.memLp z
    let fn (n : ℕ) := (spatialBox N n).indicator f
    have hfn (n : ℕ) : MemLp (fn n) 2 volume :=
      hf.indicator Metric.isClosed_closedBall.measurableSet
    have hlim := truncation_tendsto f hf
    have heq (n : ℕ) : V ((hfn n).toLp (fn n)) = U ((hfn n).toLp (fn n)) := by
      obtain ⟨hi, hr⟩ := hcompact (fn n) (compact_truncation f) (hfn n)
      exact Lp.ext ((hV.1 (fn n) (hfn n) hi).trans hr.symm)
    have he := tendsto_nhds_unique (l := atTop)
      ((V.continuous.continuousAt.tendsto.comp hlim).congr' (.of_forall heq))
      (U.continuous.continuousAt.tendsto.comp hlim)
    rw [Lp.toLp_coeFn] at he
    exact he

end
end PathLaws.Whittaker
