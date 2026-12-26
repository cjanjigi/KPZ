module

public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerBoundaryMeasure
public import GreensCDRP.Polymer.OneSidedConditioningAux
public import PathLaws.Measure.FiniteEvaluationExt
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofsAux

@[expose] public section

/-! Consistency of finite backward polymer windows (`sem-pol.a`). -/

open MeasureTheory
open scoped ENNReal

namespace KPZErgodicity

private theorem exp_cocycle_add {a b c : ℝ} (hadd : a + b = c) :
    Real.exp c = Real.exp a * Real.exp b := by
  -- Additivity of the cocycle gives the multiplicative factors of the profile.
  rw [← Real.exp_add, hadd]

private theorem boundary_recovery_of_signed
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    {r s w : ℝ} (hrs : r < s)
    (hrec : Integrable (signedRecoveryIntegrand z b r 0 r s w hrs) ∧
      Real.exp (b ((r, 0), (s, w))) = ∫ x, signedRecoveryIntegrand z b r 0 r s w hrs x)
    (hadd : b ((r, 0), (s, 0)) + b ((s, 0), (s, w)) = b ((r, 0), (s, w))) :
    Integrable (signedRecoveryIntegrand z b r 0 r s w hrs) ∧
      (∫ x, signedRecoveryIntegrand z b r 0 r s w hrs x) =
        Real.exp (b ((r, 0), (s, 0))) * Real.exp (b ((s, 0), (s, w))) := by
  -- Split the recovered value into the positive anchor and the profile at s.
  exact ⟨hrec.1, hrec.2.symm.trans (exp_cocycle_add hadd)⟩

/-- Recovery and cocycle additivity identify the evolved boundary profile, with
its integrability, on the simultaneous event of
`original_busemann_properties_provider` (`sem-pol.a`). -/
theorem backwardPolymer_boundary_recovery
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (lam : ℝ) (sig : BusemannSign) (r s w : ℝ) (hrs : r < s),
        Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,s,w),hrs⟩ *
          Real.exp (B ω lam sig ((r,0),(r,x)))) ∧
        (∫ x, GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,s,w),hrs⟩ *
          Real.exp (B ω lam sig ((r,0),(r,x)))) =
        Real.exp (B ω lam sig ((r,0),(s,0))) *
          Real.exp (B ω lam sig ((s,0),(s,w))) := by
  -- Recovery applies simultaneously to every start, endpoint, slope and sign.
  obtain ⟨E, hEm, hEone, hE⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  refine ⟨E, hEm, hEone, ?_⟩
  intro ω hω lam sig r s w hrs
  have hrec := (hE ω hω).2.2.2.2 r s r 0 w lam sig hrs
  have hadd := (hE ω hω).2.2.1 lam sig r 0 s 0 s w
  -- Additivity splits the recovered profile into its positive anchor and shape.
  exact boundary_recovery_of_signed (Z ω) (B ω lam sig) hrs ⟨hrec.1, hrec.2.2⟩ hadd

/-- Endpoint-inclusive sorted evaluation laws determine a finite window law.
This is the Lean derivation of sorted-grid extensionality in the closed-window
compatibility step of `sem-pol.a`, using
`PathLaws.eq_of_finset_eval_map_eq_on_dense` and
`GreensCDRP.exists_sorted_path_grid`. -/
theorem window_law_eq_of_sorted_grids {s t : ℝ} (hst : s < t)
    (μ ν : Measure (GreensCDRP.Path s t)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hgrid : ∀ (k : ℕ) (τ : Fin (k + 2) → Set.Icc s t), StrictMono τ →
      (τ 0).1 = s → (τ (Fin.last (k + 1))).1 = t →
      μ.map (fun X i => X (τ i)) = ν.map (fun X i => X (τ i))) : μ = ν := by
  classical
  -- Every finite set of evaluation times lies in an endpoint-inclusive sorted grid.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense μ ν Set.univ dense_univ
  intro F
  let times : F → Set.Icc s t := fun i => i.1.1
  obtain ⟨k, τ, hτ, hs, ht, hcover⟩ :=
    GreensCDRP.exists_sorted_path_grid s t hst (Finset.univ.image times)
  have hex (i : F) : ∃ j, τ j = times i :=
    hcover _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose j hj using hex
  have hproj : Measurable (fun q : Fin (k + 2) → ℝ => fun i : F => q (j i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have heval : Measurable (fun X : GreensCDRP.Path s t => fun i => X (τ i)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  -- Project the common grid law onto the selected finite set.
  have heq := congrArg (fun m => m.map (fun q : Fin (k + 2) → ℝ =>
    fun i : F => q (j i))) (hgrid k τ hτ (congrArg Subtype.val hs)
      (congrArg Subtype.val ht))
  rw [Measure.map_map hproj heval, Measure.map_map hproj heval] at heq
  simpa only [Function.comp_def, hj, times] using heq

/-- Peel the first coordinate from the endpoint-inclusive product measure in
`GreensCDRP.m2mFiniteDimLaw`. Tonelli's theorem gives this coordinate
integration as a Lean derivation of the closed-window compatibility step in
`sem-pol.a`; the tail retains its terminal measure. -/
theorem lintegral_prepend_coordinate {n : ℕ} (μ : Measure ℝ)
    (ν : Fin n → Measure ℝ) [SigmaFinite μ] [∀ i, SigmaFinite (ν i)]
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q ∂Measure.pi (Fin.cons μ ν)) =
      ∫⁻ q, ∫⁻ x, f (Fin.cons x q) ∂μ ∂Measure.pi ν := by
  let ρ : Fin (n + 1) → Measure ℝ := Fin.cons μ ν
  have hρ : ∀ i, SigmaFinite (ρ i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inferInstance : SigmaFinite μ)
    · exact (inferInstance : SigmaFinite (ν j))
  have hcons : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst (fun j => ?_) i
    simpa only [Fin.cons_succ, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd
  -- The coordinate equivalence preserves the entire product measure.
  change (∫⁻ q, f q ∂Measure.pi ρ) = _
  rw [((measurePreserving_piFinSuccAbove ρ 0).symm).lintegral_map_equiv f]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero', Fin.zero_succAbove]
  change (∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) ∂μ.prod (Measure.pi ν)) = _
  -- Tonelli places the initial boundary integral inside the retained grid.
  exact lintegral_prod_symm _ (hf.comp hcons).aemeasurable

open GreensCDRP

private theorem superposition_eq_of_recovery
    (z : NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    {a d : ℝ} (h : a < d) (v : ℝ)
    (hpos : ∀ x, 0 < greenFunction z 1 a x d v h)
    {value : ℝ}
    (hrec : Integrable (signedRecoveryIntegrand z (b lam sig) a 0 a d v h) ∧
      (∫ x, signedRecoveryIntegrand z (b lam sig) a 0 a d v h x) = value) :
    superposition z 1 a d v h (backwardPolymerBoundaryMeasure b lam sig a) =
      ENNReal.ofReal value := by
  have hB : Measurable (fun x : ℝ => b lam sig ((a, 0), (a, x))) :=
    (b lam sig).continuous.measurable.comp (by fun_prop)
  have hG : Measurable (fun x => greenFunction z 1 a x d v h) :=
    measurable_segment_green z 1 a d h id (fun _ => v)
    measurable_id measurable_const
  -- Write the superposition against the boundary density and use real recovery.
  change (∫⁻ x, ENNReal.ofReal (greenFunction z 1 a x d v h)
    ∂volume.withDensity (fun x => ENNReal.ofReal (Real.exp (b lam sig ((a, 0), (a, x)))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hB.exp.ennreal_ofReal hG.ennreal_ofReal,
    ← hrec.2, ofReal_integral_eq_lintegral_ofReal hrec.1]
  · apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp (b lam sig ((a, 0), (a, x)))) *
        ENNReal.ofReal (greenFunction z 1 a x d v h) =
      ENNReal.ofReal (greenFunction z 1 a x d v h * Real.exp (b lam sig ((a, 0), (a, x))))
    rw [ENNReal.ofReal_mul (hpos x).le, mul_comm]
  · exact ae_of_all _ fun x => mul_nonneg (hpos x).le (Real.exp_pos _).le

private def prependWindowGrid {r s t : ℝ} {n : ℕ} (hrs : r < s) (hst : s < t)
    (τ : Fin n → Set.Icc s t) : Fin (n + 1) → Set.Icc r t :=
  Fin.cons ⟨r, le_rfl, (hrs.trans hst).le⟩
    (fun i => ⟨(τ i).1, hrs.le.trans (τ i).2.1, (τ i).2.2⟩)

private theorem strictMono_prependWindowGrid {r s t : ℝ} {n : ℕ} (hrs : r < s) (hst : s < t)
    {τ : Fin n → Set.Icc s t} (hτ : StrictMono τ) :
    StrictMono (prependWindowGrid hrs hst τ) := by
  -- The new start precedes all old times, whose order is preserved by inclusion.
  apply Fin.strictMono_cons.mpr
  exact ⟨fun i => hrs.trans_le (τ i).2.1, fun _ _ hij => hτ hij⟩

private theorem m2m_grid_base_cons {k : ℕ} (μ ζ : Measure ℝ) :
    (fun i : Fin (k + 2) =>
      Fin.cases μ (fun j : Fin (k + 1) => Fin.lastCases ζ (fun _ : Fin k => volume) j) i) =
      Fin.cons μ (Fin.lastCases ζ (fun _ : Fin k => volume)) := by
  -- The initial measure occupies coordinate zero.
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, Fin.cons_zero]
  · simp only [Fin.cases_succ, Fin.cons_succ]

private theorem m2m_grid_base_tail {k : ℕ} (ζ : Measure ℝ) :
    (fun i : Fin (k + 2) => Fin.lastCases ζ (fun _ : Fin (k + 1) => volume) i) =
      Fin.cons volume (fun i => Fin.lastCases ζ (fun _ : Fin k => volume) i) := by
  -- The tail starts with Lebesgue measure and still ends with the terminal measure.
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.lastCases_last, Fin.cons_last, Fin.lastCases_last]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.lastCases_castSucc, Fin.castSucc_zero, Fin.cons_zero]
    · rw [Fin.lastCases_castSucc, Fin.castSucc_succ, Fin.cons_succ, Fin.lastCases_castSucc]

private theorem m2mFiniteDimLaw_map_tail
    (z : NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    {r s t : ℝ} (hrs : r < s) (hst : s < t) (y : ℝ)
    (hpos : ∀ (a x d v : ℝ) (h : a < d), 0 < greenFunction z 1 a x d v h)
    (hrec : ∀ (a d v : ℝ) (h : a < d),
      Integrable (signedRecoveryIntegrand z (b lam sig) a 0 a d v h) ∧
      Real.exp (b lam sig ((a, 0), (d, v))) =
        ∫ x, signedRecoveryIntegrand z (b lam sig) a 0 a d v h x)
    (hadd : ∀ d v : ℝ, b lam sig ((r, 0), (s, 0)) + b lam sig ((s, 0), (d, v)) =
      b lam sig ((r, 0), (d, v)))
    {k : ℕ} (τ : Fin (k + 2) → Set.Icc s t) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t) :
    let μr := backwardPolymerBoundaryMeasure b lam sig r
    let μs := backwardPolymerBoundaryMeasure b lam sig s
    let ζ := Measure.dirac y
    let σ := prependWindowGrid hrs hst τ
    ∀ (hPairR : (μr, ζ) ∈ icmm 4) (hPairS : (μs, ζ) ∈ icmm 4)
      (hσ : StrictMono σ) (hr : (σ 0).1 = r) (htR : (σ (Fin.last (k + 2))).1 = t)
      (hpR : 0 < measureToMeasurePartitionFunction z 1 r t (hrs.trans hst) μr ζ)
      (hfR : measureToMeasurePartitionFunction z 1 r t (hrs.trans hst) μr ζ < ∞)
      (hFieldR : ∀ x w : ℝ, 0 < z (⟨(r, x, t, w), (hrs.trans hst).le⟩, 1))
      (hStepR : ∀ (q : Fin (k + 3) → ℝ) (i : Fin (k + 2)),
        0 < z (⟨((σ i.castSucc).1, q i.castSucc, (σ i.succ).1, q i.succ),
          (hσ Fin.castSucc_lt_succ).le⟩, 1))
      (hpS : 0 < measureToMeasurePartitionFunction z 1 s t hst μs ζ)
      (hfS : measureToMeasurePartitionFunction z 1 s t hst μs ζ < ∞)
      (hFieldS : ∀ x w : ℝ, 0 < z (⟨(s, x, t, w), hst.le⟩, 1))
      (hStepS : ∀ (q : Fin (k + 2) → ℝ) (i : Fin (k + 1)),
        0 < z (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, 1)),
      (m2mFiniteDimLaw z 1 r t (hrs.trans hst) μr ζ hPairR σ hσ hr htR
        hpR hfR hFieldR hStepR).map (fun q => Fin.tail q) =
      m2mFiniteDimLaw z 1 s t hst μs ζ hPairS τ hτ hs ht hpS hfS hFieldS hStepS := by
  classical
  intro μr μs ζ σ hPairR hPairS hσ hr htR hpR hfR hFieldR hStepR hpS hfS hFieldS hStepS
  let Dr := measureToMeasurePartitionFunction z 1 r t (hrs.trans hst) μr ζ
  let Ds := measureToMeasurePartitionFunction z 1 s t hst μs ζ
  let C := ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (s, 0))))
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (b lam sig ((s, 0), (s, x))))
  have hF : Measurable F :=
    ((b lam sig).continuous.measurable.comp
      (show Measurable (fun x : ℝ => ((s, 0), (s, x))) by fun_prop)).exp.ennreal_ofReal
  have hforward (a : ℝ) (h : a < t) :
      superposition z 1 a t y h (backwardPolymerBoundaryMeasure b lam sig a) =
        ENNReal.ofReal (Real.exp (b lam sig ((a, 0), (t, y)))) :=
    superposition_eq_of_recovery z b lam sig h y (fun x => hpos a x t y h)
      ⟨(hrec a t y h).1, (hrec a t y h).2.symm⟩
  -- Apply recovery at the terminal pin. Both partition functions integrate against δ_y.
  have hden : Dr = C * Ds := by
    change (∫⁻ w, superposition z 1 r t w (hrs.trans hst) μr ∂Measure.dirac y) =
      C * (∫⁻ w, superposition z 1 s t w hst μs ∂Measure.dirac y)
    rw [lintegral_dirac, lintegral_dirac, hforward, hforward,
      exp_cocycle_add (hadd t y), ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- At the start of the retained grid, use the recovered boundary profile.
  have hfirst (w : ℝ) : superposition z 1 r s w hrs μr = C * F w := by
    have hboundary := boundary_recovery_of_signed z (b lam sig) hrs (hrec r s w hrs) (hadd s w)
    rw [superposition_eq_of_recovery z b lam sig hrs w (fun x => hpos r x s w hrs) hboundary,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  let Gr : (Fin (k + 3) → ℝ) → ℝ := fun q => ∏ i : Fin (k + 2),
    greenFunction z 1 (σ i.castSucc).1 (q i.castSucc) (σ i.succ).1 (q i.succ)
      (hσ Fin.castSucc_lt_succ)
  let Gs : (Fin (k + 2) → ℝ) → ℝ := fun q => ∏ i : Fin (k + 1),
    greenFunction z 1 (τ i.castSucc).1 (q i.castSucc) (τ i.succ).1 (q i.succ)
      (hτ Fin.castSucc_lt_succ)
  have hGr : Measurable Gr := Finset.measurable_prod _ fun _ _ =>
    measurable_segment_green z 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
  have hGs : Measurable Gs := Finset.measurable_prod _ fun _ _ =>
    measurable_segment_green z 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
  have htail : Measurable (fun q : Fin (k + 3) → ℝ => Fin.tail q) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hsplit (x : ℝ) (q : Fin (k + 2) → ℝ) :
      Gr (Fin.cons x q) = greenFunction z 1 r x s (q 0) hrs * Gs q := by
    -- The first Green link ends at s, and every subsequent link lies in the short grid.
    dsimp only [Gr]
    rw [Fin.prod_univ_succ]
    apply congrArg₂ (· * ·)
    · exact segment_green_congr z 1 rfl rfl hs rfl
    · apply Finset.prod_congr rfl
      intro i _
      apply segment_green_congr z 1
      · simp only [Fin.castSucc_succ, σ, prependWindowGrid, Fin.cons_succ]
      · simp only [Fin.castSucc_succ, Fin.cons_succ]
      · rfl
      · rfl
  have : SigmaFinite μr := sigmaFinite_of_mem_icm_union_zero (Or.inl hPairR.1)
  have : SigmaFinite μs := sigmaFinite_of_mem_icm_union_zero (Or.inl hPairS.1)
  let ν : Fin (k + 1) → Measure ℝ := Fin.lastCases ζ (fun _ : Fin k => volume)
  let ρ : Fin (k + 2) → Measure ℝ := Fin.cons volume ν
  have hν : ∀ i, SigmaFinite (ν i) := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only [ν]
      rw [Fin.lastCases_last]
      exact (inferInstance : SigmaFinite (Measure.dirac y))
    · dsimp only [ν]
      rw [Fin.lastCases_castSucc]
      infer_instance
  have hρ : ∀ i, SigmaFinite (ρ i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inferInstance : SigmaFinite (volume : Measure ℝ))
    · exact hν _
  -- Pull a measurable set of short-grid coordinates back through the tail map.
  ext S hS
  rw [Measure.map_apply htail hS]
  change (Measure.pi _).withDensity (fun q => ENNReal.ofReal (Gr q) / Dr)
      ((fun q => Fin.tail q) ⁻¹' S) =
    (Measure.pi _).withDensity (fun q => ENNReal.ofReal (Gs q) / Ds) S
  rw [m2m_grid_base_cons, m2m_grid_base_cons, m2m_grid_base_tail,
    withDensity_apply _ (htail hS), withDensity_apply _ hS,
    ← lintegral_indicator (htail hS), ← lintegral_indicator hS]
  rw [lintegral_prepend_coordinate μr ρ _ ((hGr.ennreal_ofReal.div_const Dr).indicator (htail hS))]
  have hcollapse (q : Fin (k + 2) → ℝ) :
      (∫⁻ x, ((fun p : Fin (k + 3) → ℝ => Fin.tail p) ⁻¹' S).indicator
        (fun p => ENNReal.ofReal (Gr p) / Dr) (Fin.cons x q) ∂μr) =
      F (q 0) * S.indicator (fun p => ENNReal.ofReal (Gs p) / Ds) q := by
    by_cases hq : q ∈ S
    · have hmem (x : ℝ) : (Fin.cons x q : Fin (k + 3) → ℝ) ∈ (fun p => Fin.tail p) ⁻¹' S := by
        simpa only [Set.mem_preimage, Fin.tail_cons] using hq
      simp only [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem _), hsplit,
        ENNReal.ofReal_mul (hpos r _ s _ hrs).le]
      -- Integrate the first Green factor and recover the new boundary profile.
      simp_rw [div_eq_mul_inv, mul_assoc]
      have hlink : Measurable (fun x => greenFunction z 1 r x s (q 0) hrs) :=
        measurable_segment_green z 1 r s hrs id (fun _ => q 0) measurable_id measurable_const
      rw [lintegral_mul_const _ hlink.ennreal_ofReal]
      change superposition z 1 r s (q 0) hrs μr * (ENNReal.ofReal (Gs q) * Dr⁻¹) =
        F (q 0) * (ENNReal.ofReal (Gs q) * Ds⁻¹)
      rw [hfirst, hden]
      -- Cancel the same positive finite anchor from the numerator and denominator.
      calc
        _ = (C * (F (q 0) * ENNReal.ofReal (Gs q))) / (C * Ds) := by
          simp only [div_eq_mul_inv, mul_assoc]
        _ = _ := by
          rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top, div_eq_mul_inv, mul_assoc]
    · have hmem (x : ℝ) : (Fin.cons x q : Fin (k + 3) → ℝ) ∉ (fun p => Fin.tail p) ⁻¹' S := by
        simpa only [Set.mem_preimage, Fin.tail_cons] using hq
      simp only [Set.indicator_of_notMem hq, Set.indicator_of_notMem (hmem _),
        lintegral_zero, mul_zero]
  simp_rw [hcollapse]
  -- Insert the recovered density at the first remaining coordinate. The same ν,
  -- including its terminal Dirac coordinate, appears on both sides.
  have htest := (hGs.ennreal_ofReal.div_const Ds).indicator hS
  have hweighted : Measurable (fun q : Fin (k + 2) → ℝ =>
      F (q 0) * S.indicator (fun p => ENNReal.ofReal (Gs p) / Ds) q) :=
    (hF.comp (measurable_pi_apply 0)).mul htest
  rw [lintegral_prepend_coordinate μs ν _ htest,
    lintegral_prepend_coordinate volume ν _ hweighted]
  apply lintegral_congr
  intro q
  have hcons : Measurable (fun x : ℝ => (Fin.cons x q : Fin (k + 2) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact measurable_id
    · simpa only [Fin.cons_succ] using (measurable_const (a := q j))
  exact (lintegral_withDensity_eq_lintegral_mul volume hF (htest.comp hcons)).symm

/-- The Busemann ICM–Dirac polymers on nested finite windows agree on the shorter
window on one completed full-measure event, simultaneously in all parameters
(`sem-pol.a`). In the closed-window compatibility step, cancellation of the
shared factor in the two finite-dimensional densities follows the displayed
transition-ratio comparison. Recovery and cocycle additivity from
`original_busemann_properties_provider`, and endpoint-inclusive laws from
`icm_dirac_polymer_finite_dim_law_ae_provider`, are companion-provider inputs. -/
theorem backwardPolymer_window_consistency
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : SpaceTimeNoise HermiteSobolev.HDual) (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : NormalizedGreenField HermiteSobolev.HDual) (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (lam : ℝ) (sig : BusemannSign) (r s t y : ℝ) (hrs : r ≤ s) (hst : s < t),
        backwardPolymerBoundaryMeasure (B ω) lam sig r ∈ icm →
        backwardPolymerBoundaryMeasure (B ω) lam sig s ∈ icm →
        ∀ (Mr : PathLaw r t) (Ms : PathLaw s t),
          is_icm_dirac_polymer (Z ω) r t (hrs.trans_lt hst)
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y Mr →
          is_icm_dirac_polymer (Z ω) s t hst (backwardPolymerBoundaryMeasure (B ω) lam sig s) y Ms →
          Mr.toMeasure.map (restrictPath hrs (le_refl t)) = Ms.toMeasure := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨E, hEm, hEone, hE⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  have hbase := (isRnField_ae_positive _ P.1 W hW Z hZ).and
    ((icm_dirac_polymer_finite_dim_law_ae_provider P.1 W hW Z hZ).and
      (existsUnique_icm_dirac_polymer_ae_provider P.1 W hW Z hZ))
  -- Pass the simultaneous finite-polymer event to the completion and intersect
  -- with the simultaneous recovery and additivity event.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂Pc, ω ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hgood := hEae.and hbase
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro ω hω lam sig r s t y hrs hst hμr hμs Mr Ms hMr hMs
  have hωgood := not_not.mp (fun hbad => hω (hNsub hbad))
  obtain ⟨hωE, hZpos, hgrid, hunique⟩ := hωgood
  rcases hrs.lt_or_eq with hlt | heq
  · have hpos (a x d v : ℝ) (h : a < d) :
        0 < greenFunction (Z ω) 1 a x d v h :=
      segment_green_pos _ _ _ _ _ _ h (hZpos a x d v 1 h.le)
    have hrec (a d v : ℝ) (h : a < d) := by
      have hrecover := (hE ω hωE).2.2.2.2 a d a 0 v lam sig h
      exact And.intro hrecover.1 hrecover.2.2
    have hadd := (hE ω hωE).2.2.1 lam sig r 0 s 0
    have hrestrict : Measurable (restrictPath hrs (le_refl t)) :=
      measurable_restrictPath hrs (le_refl t)
    let : IsProbabilityMeasure (Mr.toMeasure.map (restrictPath hrs (le_refl t))) :=
      (Measure.isProbabilityMeasure_map_iff hrestrict.aemeasurable).mpr inferInstance
    -- Compare the sorted-grid laws of the restriction and of the shorter polymer.
    apply window_law_eq_of_sorted_grids hst
    intro k τ hτ hs ht
    let σ := prependWindowGrid hlt hst τ
    have hσ := strictMono_prependWindowGrid hlt hst hτ
    have hr : (σ 0).1 = r := rfl
    have htR : (σ (Fin.last (k + 2))).1 = t := by
      simpa only [σ, prependWindowGrid, Fin.cons_last] using ht
    obtain ⟨hPairR, hpR, hfR, hFieldR, hStepR, hMrGrid⟩ :=
      hgrid r t (hlt.trans hst) ⟨_, hμr⟩ y Mr hMr (k + 1) σ hσ hr htR
    obtain ⟨hPairS, hpS, hfS, hFieldS, hStepS, hMsGrid⟩ :=
      hgrid s t hst ⟨_, hμs⟩ y Ms hMs k τ hτ hs ht
    have hEvalR : Measurable (fun X : GreensCDRP.Path r t => fun i => X (σ i)) :=
      Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hEvalS : Measurable (fun X : GreensCDRP.Path s t => fun i => X (τ i)) :=
      Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hTail : Measurable (fun q : Fin (k + 3) → ℝ => Fin.tail q) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    -- Restricting before evaluation drops precisely the prepended coordinate.
    have hcomp : (fun (X : GreensCDRP.Path s t) i => X (τ i)) ∘ restrictPath hrs (le_refl t) =
        (fun q => Fin.tail q) ∘ (fun (X : GreensCDRP.Path r t) i => X (σ i)) := by
      funext X i
      rfl
    rw [Measure.map_map hEvalS hrestrict, hcomp, ← Measure.map_map hTail hEvalR,
      hMrGrid, hMsGrid]
    exact m2mFiniteDimLaw_map_tail (Z ω) (B ω) lam sig hlt hst y hpos hrec hadd
      τ hτ hs ht hPairR hPairS hσ hr htR hpR hfR hFieldR hStepR hpS hfS hFieldS hStepS
  · subst s
    -- Restriction to the same interval is the identity, and uniqueness identifies the laws.
    have hself : restrictPath hrs (le_refl t) = (id : GreensCDRP.Path r t → GreensCDRP.Path r t) := by
      funext X
      ext v
      rfl
    rw [hself, Measure.map_id]
    exact congrArg ProbabilityMeasure.toMeasure ((hunique r t hst ⟨_, hμr⟩ y).unique hMr hMs)

end KPZErgodicity
