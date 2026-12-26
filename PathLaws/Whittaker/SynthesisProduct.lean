module

public import PathLaws.Whittaker.Defs
import PathLaws.Whittaker.Kernel
import PathLaws.Whittaker.Measure
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! The product extension of Whittaker synthesis in Astra (20)–(21). -/

@[expose] public section

open MeasureTheory Filter Set PathLaws.Polymer.OCY
open scoped ENNReal NNReal Topology

namespace PathLaws.Whittaker

noncomputable section

private theorem norm_toLp_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf, ?_⟩
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg ‖f x‖)
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := (2 : ℝ≥0))
    (by norm_num) hf.aestronglyMeasurable
  norm_cast at h
  simp only [ENNReal.rpow_two] at h
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact congrArg ENNReal.toReal h

private theorem norm_Lp_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (f : Lp F 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa only [Lp.toLp_coeFn] using norm_toLp_sq (Lp.memLp f)

section Product
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private abbrev RowLp (μ : Measure X) := Lp ℂ 2 μ
private abbrev SliceLp (μ : Measure X) := Lp (RowLp μ) 2 (volume : Measure ℝ)
private abbrev JointLp (μ : Measure X) := Lp ℂ 2 (μ.prod (volume : Measure ℝ))

private def represents_slices (μ : Measure X) (f : X × ℝ → ℂ) (F : ℝ → RowLp μ) : Prop :=
  ∀ᵐ t ∂(volume : Measure ℝ), (fun x => f (x, t)) =ᵐ[μ] ⇑(F t)

private theorem ae_slices_of_ae {f g : X × ℝ → ℂ} (h : f =ᵐ[μ.prod volume] g) :
    ∀ᵐ t ∂(volume : Measure ℝ), (fun x => f (x, t)) =ᵐ[μ] fun x => g (x, t) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private theorem ae_of_ae_slices {f g : X × ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ t ∂(volume : Measure ℝ), (fun x => f (x, t)) =ᵐ[μ] fun x => g (x, t)) :
    f =ᵐ[μ.prod volume] g := by
  have he : MeasurableSet {p | f p = g p} := measurableSet_eq_fun hf hg
  exact (Measure.ae_prod_iff_ae_ae he).2 ((Measure.ae_ae_comm he).2 h)

private theorem integral_slice_sq {f : X × ℝ → ℂ} {F : ℝ → RowLp μ}
    (hs : represents_slices μ f F) (hF : MemLp F 2 volume)
    (hf : AEStronglyMeasurable f (μ.prod volume)) :
    Integrable (fun p => ‖f p‖ ^ 2) (μ.prod volume) ∧
      Integrable (fun t => ‖F t‖ ^ 2) volume ∧
      (∫ p, ‖f p‖ ^ 2 ∂μ.prod volume) = ∫ t, ‖F t‖ ^ 2 := by
  have hslice :
      ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun x => ‖f (x, t)‖ ^ 2) μ ∧
        (∫ x, ‖f (x, t)‖ ^ 2 ∂μ) = ‖F t‖ ^ 2 := by
    filter_upwards [hs] with t ht
    have hnorm := ht.fun_comp (fun z : ℂ => ‖z‖ ^ 2)
    obtain ⟨hint, he⟩ := norm_Lp_sq (F t)
    exact ⟨hint.congr hnorm.symm, (integral_congr_ae hnorm).trans he.symm⟩
  have hinner : (fun t => ∫ x, ‖‖f (x, t)‖ ^ 2‖ ∂μ) =ᵐ[volume] fun t => ‖F t‖ ^ 2 := by
    filter_upwards [hslice] with t ht
    simp_rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact ht.2
  -- Fubini applies to the square norm because both integrability conditions hold.
  have hFint := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hi : Integrable (fun p => ‖f p‖ ^ 2) (μ.prod volume) :=
    (integrable_prod_iff' (hf.norm.aemeasurable.pow_const 2).aestronglyMeasurable).2
      ⟨hslice.mono fun _ ht => ht.1, hFint.congr hinner.symm⟩
  exact ⟨hi, hFint,
    (integral_prod_symm _ hi).trans (integral_congr_ae (hslice.mono fun _ ht => ht.2))⟩

private theorem represents_slices_norm {f : JointLp μ} {F : SliceLp μ}
    (h : represents_slices μ f F) : ‖f‖ = ‖F‖ := by
  have hs := (integral_slice_sq h (Lp.memLp F) (Lp.aestronglyMeasurable f)).2.2
  rw [← (norm_Lp_sq f).2, ← (norm_Lp_sq F).2] at hs
  exact (pow_left_inj₀ (norm_nonneg f) (norm_nonneg F) two_ne_zero).1 hs

private theorem represents_slices_unique {f g : JointLp μ} {F : SliceLp μ}
    (hf : represents_slices μ f F) (hg : represents_slices μ g F) : f = g := by
  apply Lp.ext
  apply ae_of_ae_slices (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  filter_upwards [hf, hg] with t ht ht'
  exact ht.trans ht'.symm

private theorem represents_slices_add {f g : JointLp μ} {F G : SliceLp μ}
    (hf : represents_slices μ f F) (hg : represents_slices μ g G) :
    represents_slices μ (⇑(f + g)) (⇑(F + G)) := by
  filter_upwards [hf, hg, ae_slices_of_ae (Lp.coeFn_add f g), Lp.coeFn_add F G]
    with t ht ht' hfg hFG
  filter_upwards [ht, ht', hfg, Lp.coeFn_add (F t) (G t)] with x hx hx' hfx hFx
  rw [show (F + G) t = F t + G t from hFG]
  exact hfx.trans (congrArg₂ (· + ·) hx hx') |>.trans hFx.symm

private theorem represents_slices_smul (c : ℂ) {f : JointLp μ} {F : SliceLp μ}
    (hf : represents_slices μ f F) : represents_slices μ (⇑(c • f)) (⇑(c • F)) := by
  filter_upwards [hf, ae_slices_of_ae (Lp.coeFn_smul c f), Lp.coeFn_smul c F]
    with t ht hcf hcF
  filter_upwards [ht, hcf, Lp.coeFn_smul c (F t)] with x hx hfx hFx
  rw [show (c • F) t = c • F t from hcF]
  exact hfx.trans (congrArg (c • ·) hx) |>.trans hFx.symm

private theorem simple_has_joint (F : Lp.simpleFunc (RowLp μ) 2 (volume : Measure ℝ)) :
    ∃ f : JointLp μ, represents_slices μ f (⇑(F : SliceLp μ)) := by
  let s := Lp.simpleFunc.toSimpleFunc F
  let u (p : X × ℝ) := s p.2 p.1
  -- Each value of the simple function supplies one row of a finite sum of tensors.
  have hu : Measurable u := (s.comp Prod.snd measurable_snd).measurable_bind
    (fun v p => v p.1) (fun v => (Lp.stronglyMeasurable v).measurable.comp measurable_fst)
  have hs : represents_slices μ u (⇑(F : SliceLp μ)) := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun F] with t ht
    exact ae_of_all _ fun x => congrArg (fun v : RowLp μ => v x) ht
  have hu₂ : MemLp u 2 (μ.prod volume) := (memLp_two_iff_integrable_sq_norm
    hu.aestronglyMeasurable).2 (integral_slice_sq hs (Lp.memLp (F : SliceLp μ))
      hu.aestronglyMeasurable).1
  refine ⟨hu₂.toLp u, ?_⟩
  filter_upwards [ae_slices_of_ae (MemLp.coeFn_toLp hu₂), hs] with t ht hst
  exact ht.trans hst

private theorem represents_slices_limit {f : ℕ → JointLp μ} {F : ℕ → SliceLp μ}
    {g : JointLp μ} {G : SliceLp μ}
    (hf : Tendsto f atTop (𝓝 g)) (hF : Tendsto F atTop (𝓝 G))
    (h : ∀ n, represents_slices μ (⇑(f n)) (⇑(F n))) : represents_slices μ g G := by
  -- Match a subsequence converging pointwise in the product with one converging
  -- in the row L² norm at almost every time.
  obtain ⟨i, hi, hig⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨j, hj, hjG⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hF.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hfg : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂μ,
      Tendsto (fun n => f (i (j n)) (x, t)) atTop (𝓝 (g (x, t))) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hig.mono fun _ hp => hp.comp hj.tendsto_atTop))
  filter_upwards [hfg, hjG, ae_all_iff.2 (fun n => h (i (j n)))] with t ht htG hrow
  -- Within each such row, identify the two almost-everywhere limits.
  obtain ⟨k, hk, hkG⟩ := (tendstoInMeasure_of_tendsto_Lp htG).exists_seq_tendsto_ae
  filter_upwards [ht, hkG, ae_all_iff.2 hrow] with x hx hxG he
  exact tendsto_nhds_unique (hx.comp hk.tendsto_atTop)
    (hxG.congr fun n => (he (k n)).symm)

private theorem exists_uncurryLp :
    ∃ U : SliceLp μ →ₗᵢ[ℂ] JointLp μ, ∀ F, represents_slices μ (⇑(U F)) ⇑F := by
  classical
  let := Lp.simpleFunc.module (𝕜 := ℂ) (E := RowLp μ) (p := 2) (μ := (volume : Measure ℝ))
  choose u hu using fun F : Lp.simpleFunc (RowLp μ) 2 (volume : Measure ℝ) =>
    simple_has_joint F
  let A : Lp.simpleFunc (RowLp μ) 2 (volume : Measure ℝ) →ₗ[ℂ] JointLp μ :=
    { toFun := u
      map_add' := fun F G => represents_slices_unique (hu (F + G))
        (represents_slices_add (hu F) (hu G))
      map_smul' := fun c F => represents_slices_unique (hu (c • F))
        (represents_slices_smul c (hu F)) }
  let e : Lp.simpleFunc (RowLp μ) 2 (volume : Measure ℝ) →ₗ[ℂ] SliceLp μ :=
    (Lp.simpleFunc.coeToLp ℝ (RowLp μ) ℂ).toLinearMap
  have hd : DenseRange e := Lp.simpleFunc.denseRange (by norm_num)
  have hn (F : Lp.simpleFunc (RowLp μ) 2 (volume : Measure ℝ)) : ‖A F‖ = ‖e F‖ :=
    represents_slices_norm (hu F)
  -- Extend the tensor isometry and carry its slice identity through completion.
  let U := A.extendOfIsometry hd hn
  have hclosed : IsSeqClosed {F : SliceLp μ | represents_slices μ (⇑(U F)) ⇑F} := by
    intro s F hs hlim
    exact represents_slices_limit (U.continuous.tendsto F |>.comp hlim) hlim hs
  refine ⟨U, hd.induction ?_ hclosed.isClosed⟩
  rintro F ⟨s, rfl⟩
  have he : U (e s) = u s := A.extendOfIsometry_eq hd hn s
  rw [he]
  exact hu s

end Product

section Compact
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem compact_row_support {g : X × ℝ → ℂ} (hg : HasCompactSupport g) (t : ℝ) :
    HasCompactSupport (fun x => g (x, t)) :=
  HasCompactSupport.intro (hg.isCompact.image continuous_fst) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x,t), h, rfl⟩

private theorem compact_norm_bound {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.isCompact.bddAbove_image hg.norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport g
  · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_right _ _

private theorem compact_rows_memLp {g : X × ℝ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) (t : ℝ) : MemLp (fun x => g (x,t)) 2 μ :=
  (hg.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
    (compact_row_support hc t)

private theorem continuous_compact_rows {g : X × ℝ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Continuous (fun t => (compact_rows_memLp (μ := μ) hg hc t).toLp (fun x => g (x,t))) := by
  let R (t : ℝ) := (compact_rows_memLp (μ := μ) hg hc t).toLp (fun x => g (x,t))
  let K := Prod.fst '' tsupport g
  have hK : IsCompact K := hc.isCompact.image continuous_fst
  obtain ⟨M, -, hM⟩ := compact_norm_bound hg hc
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto R (𝓝 t) (𝓝 (R t))
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist (s : ℝ) : dist (R s) (R t) =
      Real.sqrt (∫ x, ‖g (x,s) - g (x,t)‖ ^ 2 ∂μ) := by
    have hm := (compact_rows_memLp (μ := μ) hg hc s).sub
      (compact_rows_memLp (μ := μ) hg hc t)
    have hn := (norm_toLp_sq hm).2
    simp only [Pi.sub_apply] at hn
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← hn, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  simp_rw [hdist]
  have hdom : Integrable (K.indicator fun _ => (M + M) ^ 2) μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hlim : Tendsto (fun s => ∫ x, ‖g (x,s) - g (x,t)‖ ^ 2 ∂μ) (𝓝 t) (𝓝 0) := by
    have hc₁ (s : ℝ) : Continuous (fun x => ‖g (x,s) - g (x,t)‖ ^ 2) := by fun_prop
    have hc₂ (x : X) : Continuous (fun s => ‖g (x,s) - g (x,t)‖ ^ 2) := by fun_prop
    rw [← integral_zero (α := X) (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun s => (hc₁ s).aestronglyMeasurable) (.of_forall fun s => ae_of_all _ fun x => ?_)
      hdom (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hM (x,s)) (hM (x,t)))) 2
      · have hzero (r : ℝ) : g (x,r) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x,r), h, rfl⟩
        simp only [hzero, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
          indicator_of_notMem hx, le_rfl]
    · simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hc₂ x).tendsto t
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim

private theorem compact_rows_outer_memLp {g : X × ℝ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    MemLp (fun t => (compact_rows_memLp (μ := μ) hg hc t).toLp (fun x => g (x,t))) 2 volume := by
  apply (continuous_compact_rows hg hc).memLp_of_hasCompactSupport
  refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun t ht => ?_
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (compact_rows_memLp (μ := μ) hg hc t),
    Lp.coeFn_zero ℂ 2 μ] with x hx hx₀
  exact hx.trans ((image_eq_zero_of_notMem_tsupport fun h => ht ⟨(x,t), h, rfl⟩).trans hx₀.symm)

end Compact

private theorem exists_curryLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ] :
    ∃ C : JointLp μ ≃ₗᵢ[ℂ] SliceLp μ, ∀ f : JointLp μ, represents_slices μ ⇑f (⇑(C f)) := by
  obtain ⟨U, hU⟩ := exists_uncurryLp (μ := μ)
  have hclosed : IsClosed (range U) := U.isometry.antilipschitzWith.isClosed_range U.isometry.uniformContinuous
  have hd : Dense {f : JointLp μ | ∃ g : X × ℝ → ℂ,
      f =ᵐ[μ.prod volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g} :=
    Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)
  have hsub : {f : JointLp μ | ∃ g : X × ℝ → ℂ,
      f =ᵐ[μ.prod volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g} ⊆ range U := by
    -- Compact smooth functions have continuous, compactly supported L² slices.
    -- Their density and the closed range of the isometry give every joint class.
    rintro f ⟨g, he, hc, hg⟩
    let R (t : ℝ) := (compact_rows_memLp (μ := μ) hg.continuous hc t).toLp (fun x => g (x,t))
    have hR : MemLp R 2 volume := compact_rows_outer_memLp hg.continuous hc
    refine ⟨hR.toLp R, represents_slices_unique (hU _) ?_⟩
    filter_upwards [ae_slices_of_ae he, MemLp.coeFn_toLp hR] with t ht hRt
    rw [hRt]
    exact ht.trans (MemLp.coeFn_toLp (compact_rows_memLp (μ := μ) hg.continuous hc t)).symm
  have hsurj (f : JointLp μ) : ∃ F, U F = f :=
    closure_minimal hsub hclosed (hd f)
  let C := (LinearIsometryEquiv.ofSurjective U hsurj).symm
  refine ⟨C, fun f => ?_⟩
  have he : U (C f) = f := (LinearIsometryEquiv.ofSurjective U hsurj).apply_symm_apply f
  simpa only [he] using hU (C f)

private def spectralPermute {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (a : TodaState N) :
    TodaState N := fun i => a (σ i)

private def symmetricSpace (N : ℕ) : Submodule ℂ (RowLp (sklyaninMeasure N)) :=
  ⨅ σ, LinearMap.ker (Lp.compMeasurePreservingₗ ℂ (spectralPermute σ)
    ((sklyanin_measure_properties N).2.2.2 σ) - LinearMap.id)

private theorem mem_symmetricSpace {N : ℕ} {g : RowLp (sklyaninMeasure N)} :
    g ∈ symmetricSpace N ↔ SymmetricLp N g := by
  simp only [symmetricSpace, SymmetricLp, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h σ
    have he := Lp.coeFn_compMeasurePreserving g ((sklyanin_measure_properties N).2.2.2 σ)
    rw [← show Lp.compMeasurePreservingₗ ℂ (spectralPermute σ) _ g =
      Lp.compMeasurePreserving _ ((sklyanin_measure_properties N).2.2.2 σ) g from rfl, h σ] at he
    exact he.symm
  · intro h σ
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving g
      ((sklyanin_measure_properties N).2.2.2 σ)).trans (h σ))

private theorem symmetric_slices_iff {N : ℕ} [SigmaFinite (sklyaninMeasure N)]
    {g : JointLp (sklyaninMeasure N)} {G : SliceLp (sklyaninMeasure N)}
    (hs : represents_slices (sklyaninMeasure N) g G) :
    SymmetricProductLp N g ↔ ∀ᵐ t ∂(volume : Measure ℝ), SymmetricLp N (G t) := by
  let hμ := sklyanin_measure_properties N
  constructor
  · intro hg
    have hp : ∀ σ, ∀ᵐ t ∂(volume : Measure ℝ),
        (fun a => g (spectralPermute σ a, t)) =ᵐ[sklyaninMeasure N] fun a => g (a,t) :=
      fun σ => ae_slices_of_ae (hg σ)
    filter_upwards [hs, ae_all_iff.2 hp] with t ht hp'
    intro σ
    exact ((hμ.2.2.2 σ).quasiMeasurePreserving.ae_eq_comp ht).symm.trans
      ((hp' σ).trans ht)
  · intro hG σ
    have hm : Measurable (fun p : TodaState N × ℝ => (spectralPermute σ p.1, p.2)) :=
      ((hμ.2.2.2 σ).measurable.comp measurable_fst).prodMk measurable_snd
    apply ae_of_ae_slices ((Lp.stronglyMeasurable g).measurable.comp hm)
      (Lp.stronglyMeasurable g).measurable
    filter_upwards [hs, hG] with t ht hGt
    exact ((hμ.2.2.2 σ).quasiMeasurePreserving.ae_eq_comp ht).trans
      ((hGt σ).trans ht.symm)

private theorem integrable_product_test_slice {N : ℕ} {g : TodaState N × ℝ → ℂ}
    (hg : productTest N g) (x : TodaState N) (t : ℝ) :
    Integrable (fun a => giventalIntegral N x a * g (a,t)) (sklyaninMeasure N) := by
  -- Use one compact spectral support for every time slice in Astra (20).
  let K := Prod.fst '' tsupport g
  have hK : IsCompact K := hg.1.isCompact.image continuous_fst
  have hKμ := (sklyanin_measure_properties N).2.1 K hK
  have hkernel : Continuous (fun a => giventalIntegral N x a) :=
    (givental_kernel_domain N).1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hkernel.norm.continuousOn
  obtain ⟨G, -, hG⟩ := compact_norm_bound hg.2.1.continuous hg.1
  -- The integrable majorant max(M,0) G · 1_K is independent of the time slice.
  have hmaj : Integrable (K.indicator fun _ => max M 0 * G) (sklyaninMeasure N) :=
    (integrableOn_const hKμ.ne).integrable_indicator hK.measurableSet
  have hc : Continuous (fun a => giventalIntegral N x a * g (a,t)) :=
    hkernel.mul (hg.2.1.continuous.comp (continuous_id.prodMk continuous_const))
  refine hmaj.mono' hc.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ K
  · rw [indicator_of_mem ha, norm_mul]
    exact mul_le_mul ((hM ⟨a, ha, rfl⟩).trans (le_max_left _ _)) (hG (a,t))
      (norm_nonneg _) (le_max_right _ _)
  · have hz : g (a,t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ha ⟨(a,t), h, rfl⟩
    rw [hz, mul_zero, norm_zero, indicator_of_notMem ha]

/-- The product lift of lower-rank synthesis in Astra (20)–(21). The operator input is the
lower-rank unitary with its guarded representative on spectral tests. -/
theorem synthesis_product_extension (N : ℕ)
    (D : Lp ℂ 2 (sklyaninMeasure N) →L[ℂ] Lp ℂ 2 (volume : Measure (TodaState N)))
    (hD : ∀ g, SymmetricLp N g → ‖D g‖ = ‖g‖)
    (hsurj : ∀ f, ∃ g, SymmetricLp N g ∧ D g = f)
    (hrep : ∀ (g : TodaState N → ℂ), (hg : spectralTest N g) →
      ∀ (hg₂ : MemLp g 2 (sklyaninMeasure N)),
      ∃ hi : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N),
        (fun x => D (hg₂.toLp g) x) =ᵐ[volume] synthesis N g hi) :
    ∃ P : Lp ℂ 2 (spectralProduct N) →L[ℂ] Lp ℂ 2 (volume : Measure (TodaState N × ℝ)),
      (∀ g, SymmetricProductLp N g → ‖P g‖ = ‖g‖) ∧
      (∀ f, ∃ g, SymmetricProductLp N g ∧ P g = f) ∧
      ∀ (g : TodaState N × ℝ → ℂ), (hg : productTest N g) →
        ∀ (hg₂ : MemLp g 2 (spectralProduct N)),
        ∃ hi : ∀ x t, Integrable (fun a => giventalIntegral N x a * g (a,t)) (sklyaninMeasure N),
        (fun p => P (hg₂.toLp g) p) =ᵐ[volume] (fun p =>
          have _h := hi p.1 p.2
          ∫ a, giventalIntegral N p.1 a * g (a,p.2) ∂sklyaninMeasure N) := by
  let μ := sklyaninMeasure N
  let ν : Measure (TodaState N) := volume
  let τ : Measure ℝ := volume
  let : SigmaFinite μ := (sklyanin_measure_properties N).1
  let : IsFiniteMeasureOnCompacts μ := ⟨(sklyanin_measure_properties N).2.1⟩
  obtain ⟨Cμ, hCμ⟩ := exists_curryLp μ
  obtain ⟨Cν, hCν⟩ := exists_curryLp ν
  -- The tensor lift acts on the completed space of L²-valued time slices.
  let P := Cν.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((D.compLpL 2 τ).comp Cμ.toContinuousLinearEquiv.toContinuousLinearMap)
  have hP (g : JointLp μ) : Cν (P g) = D.compLpL 2 τ (Cμ g) := Cν.apply_symm_apply _
  refine ⟨P, ?_, ?_, ?_⟩
  · intro g hg
    have hsym := (symmetric_slices_iff (hCμ g)).1 hg
    have hnorm : (fun t => ‖D.compLpL 2 τ (Cμ g) t‖ ^ 2) =ᵐ[τ] fun t => ‖Cμ g t‖ ^ 2 := by
      filter_upwards [hsym, D.coeFn_compLpL (Cμ g)] with t ht he
      rw [show D.compLpL 2 τ (Cμ g) t = D (Cμ g t) from he, hD _ ht]
    have hs : ‖P g‖ ^ 2 = ‖g‖ ^ 2 := calc
      _ = ‖Cν (P g)‖ ^ 2 := congrArg (· ^ 2) (Cν.norm_map (P g)).symm
      _ = ‖D.compLpL 2 τ (Cμ g)‖ ^ 2 :=
        congrArg (fun F : SliceLp ν => ‖F‖ ^ 2) (hP g)
      _ = ‖Cμ g‖ ^ 2 := (norm_Lp_sq _).2.trans ((integral_congr_ae hnorm).trans
        (norm_Lp_sq _).2.symm)
      _ = _ := congrArg (· ^ 2) (Cμ.norm_map g)
    exact (pow_left_inj₀ (norm_nonneg (P g)) (norm_nonneg g) two_ne_zero).1 hs
  · -- Lift the inverse on the symmetric row space to recover every spatial class.
    let T : symmetricSpace N →ₗᵢ[ℂ] RowLp ν :=
      ⟨D.toLinearMap.comp (symmetricSpace N).subtype,
        fun g => hD g (mem_symmetricSpace.1 g.property)⟩
    have hT : Function.Surjective T := by
      intro f
      obtain ⟨g, hg, he⟩ := hsurj f
      exact ⟨⟨g, mem_symmetricSpace.2 hg⟩, he⟩
    let I := (LinearIsometryEquiv.ofSurjective T hT).symm
    let B : RowLp ν →L[ℂ] RowLp μ :=
      (symmetricSpace N).subtypeL.comp I.toContinuousLinearEquiv.toContinuousLinearMap
    have hB (f : RowLp ν) : SymmetricLp N (B f) ∧ D (B f) = f :=
      ⟨mem_symmetricSpace.1 (I f).property,
        (LinearIsometryEquiv.ofSurjective T hT).apply_symm_apply f⟩
    intro f
    let F := B.compLpL 2 τ (Cν f)
    let g := Cμ.symm F
    have hCg : Cμ g = F := Cμ.apply_symm_apply _
    have hF : ∀ᵐ t ∂τ, F t = B (Cν f t) := B.coeFn_compLpL (Cν f)
    refine ⟨g, (symmetric_slices_iff (hCμ g)).2 ?_, Cν.injective ?_⟩
    · rw [hCg]
      exact hF.mono fun t ht => ht.symm ▸ (hB (Cν f t)).1
    · change Cν (P g) = Cν (f : JointLp ν)
      rw [hP g, hCg]
      apply Lp.ext
      filter_upwards [hF, D.coeFn_compLpL F] with t ht he
      exact he.trans ((congrArg D ht).trans (hB (Cν f t)).2)
  · intro g hg hg₂
    have hi := integrable_product_test_slice hg
    refine ⟨hi, ?_⟩
    let r (p : TodaState N × ℝ) :=
      have _h := hi p.1 p.2
      ∫ a, giventalIntegral N p.1 a * g (a,p.2) ∂μ
    -- Joint measurability lets Fubini identify the representative in both variables.
    have hc : Continuous (fun q : (TodaState N × ℝ) × TodaState N =>
        giventalIntegral N q.1.1 q.2 * g (q.2,q.1.2)) :=
      ((givental_kernel_domain N).1.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
        (hg.2.1.continuous.comp (continuous_snd.prodMk continuous_fst.snd))
    have hr : Measurable r := (hc.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    apply ae_of_ae_slices (Lp.stronglyMeasurable (P (hg₂.toLp g))).measurable hr
    have hout := hCν (P (hg₂.toLp g))
    rw [hP] at hout
    have hin := hCμ (hg₂.toLp g)
    -- For each slice the guarded lower-rank formula applies. The two curried
    -- classes supply simultaneous almost-everywhere equalities for those slices.
    filter_upwards [hout, hin, ae_slices_of_ae (MemLp.coeFn_toLp hg₂),
      D.coeFn_compLpL (Cμ (hg₂.toLp g))] with t ht ho he hDₜ
    have htTest : spectralTest N (fun a => g (a,t)) :=
      ⟨compact_row_support hg.1 t, hg.2.1.comp (contDiff_id.prodMk contDiff_const),
        fun σ a => hg.2.2 σ a t⟩
    have ht₂ := compact_rows_memLp (μ := μ) hg.2.1.continuous hg.1 t
    have hclass : Cμ (hg₂.toLp g) t = ht₂.toLp (fun a => g (a,t)) :=
      Lp.ext (ho.symm.trans (he.trans (MemLp.coeFn_toLp ht₂).symm))
    obtain ⟨hguard, hformula⟩ := hrep _ htTest ht₂
    have hslice (x : TodaState N) : synthesis N (fun a => g (a,t)) hguard x = r (x,t) := rfl
    exact ht.trans ((hDₜ.trans (congrArg D hclass)).symm ▸
      (hformula.trans (ae_of_all _ hslice)))

end
end PathLaws.Whittaker
