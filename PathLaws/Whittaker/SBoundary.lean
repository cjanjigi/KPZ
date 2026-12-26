module

public import PathLaws.Whittaker.SBoundaryAux
public import PathLaws.Whittaker.SMixed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

@[expose] public section

open Filter MeasureTheory Set PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped InnerProductSpace ContDiff ENNReal Topology

namespace PathLaws.Whittaker
noncomputable section
private abbrev Input (N : ℕ) := TodaState (N + 1)
private abbrev LaplaceRow (N : ℕ) := Fin (N + 1) × Fin (N + 2) → ℝ
private theorem sklyaninLocallyFinite (N : ℕ) : IsLocallyFiniteMeasure (sklyaninMeasure N) :=
  ⟨fun a => ⟨Metric.closedBall a 1, Metric.closedBall_mem_nhds a zero_lt_one,
    (sklyanin_measure_properties N).2.1 _ (isCompact_closedBall a 1)⟩⟩
private def sliceDensity (N : ℕ) (a : Input N) : ℝ :=
  rho a / ((N + 2).factorial * (2 * Real.pi) ^ (N + 2))
private theorem sliceDensity_smooth (N : ℕ) : ContDiff ℝ ∞ (sliceDensity N) := by
  unfold sliceDensity rho
  fun_prop
private theorem integral_sliceDensity (N : ℕ) (f : Input N → ℂ)
    (hf : Integrable f (sklyaninMeasure (N + 1))) :
    Integrable (fun a => (sliceDensity N a : ℂ) * f a) ∧
      (∫ a, f a ∂sklyaninMeasure (N + 1)) = ∫ a, (sliceDensity N a : ℂ) * f a := by
  have hμ : sklyaninMeasure (N + 1) =
      volume.withDensity (fun a => ENNReal.ofReal (sliceDensity N a)) := by
    unfold sklyaninMeasure
    simp only [sklyanin_density_pair, Complex.ofReal_re, sliceDensity]
  have hm : Measurable (fun a => ENNReal.ofReal (sliceDensity N a)) :=
    ENNReal.measurable_ofReal.comp (sliceDensity_smooth N).continuous.measurable
  have hp (a : Input N) : 0 ≤ sliceDensity N a :=
    div_nonneg (rho_nonneg_slice a) (by positivity)
  rw [hμ, integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨by simpa only [ENNReal.toReal_ofReal (hp _), Complex.real_smul] using hf,
    by simp only [ENNReal.toReal_ofReal (hp _), Complex.real_smul]⟩
private def sliceAmplitude (N : ℕ) (F : Input N → ℂ)
    (w : TodaState N) (t α : ℝ) (a : Input N) : ℂ :=
  (sliceDensity N a : ℂ) * Complex.exp (Complex.I * ↑(t * trace a)) *
    F a * gammaProduct (α + 1) w a
private theorem sliceAmplitude_support {N : ℕ} (F : Input N → ℂ)
    (w : TodaState N) (t α : ℝ) :
    tsupport (sliceAmplitude N F w t α) ⊆ tsupport F := by
  unfold sliceAmplitude
  exact Subset.trans tsupport_mul_subset_left tsupport_mul_subset_right
private theorem sliceAmplitude_joint {N : ℕ} {F : Input N → ℂ}
    (hF : ContDiff ℝ ∞ F) (w : TodaState N) (t : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (sliceAmplitude N F w t))
      (Ioi (-1 : ℝ) ×ˢ univ) := by
  unfold sliceAmplitude Function.uncurry
  refine (((Complex.ofRealCLM.contDiff.comp ((sliceDensity_smooth N).comp contDiff_snd)).contDiffOn.mul
    ?_).mul (hF.comp contDiff_snd).contDiffOn).mul ?_
  · unfold trace
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun q : ℝ × Input N =>
      Complex.exp (Complex.I * Complex.ofRealCLM (t * ∑ i, q.2 i)))
    fun_prop
  · unfold gammaProduct
    apply contDiffOn_prod fun i _ => contDiffOn_prod fun j _ => ?_
    intro q hq
    let z (q : ℝ × Input N) : ℂ :=
      Complex.ofRealCLM (q.1 + 1) + Complex.I * Complex.ofRealCLM (w i - q.2 j)
    have hz : ContDiff ℝ ∞ z := by unfold z; fun_prop
    have hq' : -1 < q.1 := hq.1
    have hre : 0 < (z q).re := by
      simpa [z, Complex.mul_re] using (show 0 < q.1 + 1 by linarith only [hq'])
    have hΓ := (contDiffOn_gamma_positive _ hre).contDiffAt
      (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
    exact ((hΓ.restrict_scalars ℝ).comp q hz.contDiffAt).contDiffWithinAt
private theorem sliceAmplitude_smooth {N : ℕ} {F : Input N → ℂ}
    (hF : ContDiff ℝ ∞ F) (w : TodaState N) (t α : ℝ) (hα : -1 < α) :
    ContDiff ℝ ∞ (sliceAmplitude N F w t α) := by
  apply contDiffOn_univ.mp
  let e (a : Input N) := (α, a)
  have he : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  exact (sliceAmplitude_joint hF w t).comp (f := e)
    he.contDiffOn (fun _ _ => ⟨hα, mem_univ _⟩)
private abbrev sliceOrthant (N : ℕ) : Measure (LaplaceRow N) :=
  Measure.pi (fun _ => volume.restrict (Ioi 0))
private def sliceFrequency (N : ℕ) (u : LaplaceRow N) : Input N →L[ℝ] ℝ :=
  ∑ i : Fin (N + 1) × Fin (N + 2), u i • ContinuousLinearMap.proj i.2
private theorem sliceFrequency_apply (N : ℕ) (u : LaplaceRow N) (a : Input N) :
    sliceFrequency N u a = ∑ i : Fin (N + 1) × Fin (N + 2), u i * a i.2 := by
  simp [sliceFrequency]
private def sliceLaplacePhase (N : ℕ) (α : ℝ) (w : TodaState N) (u : LaplaceRow N) : ℂ :=
  ∏ i : Fin (N + 1) × Fin (N + 2),
    Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1)) * u i)
private theorem slice_laplace_split (N : ℕ) (α : ℝ) (w : TodaState N)
    (a : Input N) (u : LaplaceRow N) :
    (∏ i : Fin (N + 1) × Fin (N + 2),
      Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1 - a i.2)) * u i)) =
      sliceLaplacePhase N α w u * Complex.exp (Complex.I * sliceFrequency N u a) := by
  rw [sliceLaplacePhase, sliceFrequency_apply, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private def sliceFrequencyFactor (N : ℕ) (u : LaplaceRow N) : ℂ :=
  1 + Complex.I * ↑(∑ i, u i)

-- The common shift differentiates the phase at the sum of all Laplace coordinates.
private theorem integrable_sliceFrequencyFactor (N : ℕ) :
    Integrable (fun u : LaplaceRow N =>
      ‖sliceFrequencyFactor N u‖⁻¹ ^ (volume : Measure (LaplaceRow N)).integrablePower)
      (sliceOrthant N) := by
  let k := (volume : Measure (LaplaceRow N)).integrablePower
  unfold sliceOrthant
  rw [← Measure.restrict_pi_pi (μ := fun _ => volume)]
  refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul (2 ^ k)).restrict.mono'
    (by apply Measurable.aestronglyMeasurable; unfold sliceFrequencyFactor; fun_prop) ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with u hu
  have hpos i : 0 ≤ u i := (hu i (mem_univ i)).le
  let c : ℝ := ‖sliceFrequencyFactor N u‖
  have hc₁ : 1 ≤ c := by
    simpa [c, sliceFrequencyFactor, Complex.mul_re] using
      Complex.abs_re_le_norm (sliceFrequencyFactor N u)
  have hc₂ : ∑ i, u i ≤ c := by
    simpa [c, sliceFrequencyFactor, Complex.mul_im,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hpos i)] using
      Complex.abs_im_le_norm (sliceFrequencyFactor N u)
  have hs : ‖u‖ ≤ ∑ i, u i :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hpos i)).mpr fun i => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hpos i)] using
        Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  have h : c⁻¹ ≤ 2 * (1 + ‖u‖)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (zero_lt_one.trans_le hc₁) (by positivity)]
    linarith only [hc₁, hc₂, hs]
  change ‖c⁻¹ ^ k‖ ≤ 2 ^ k * (1 + ‖u‖) ^ (-(k : ℝ))
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h k
private def sliceBoundaryIntegrand (N : ℕ) (F : Input N → ℂ)
    (w : TodaState N) (t α : ℝ) (r : Input N × LaplaceRow N) : ℂ :=
  sliceLaplacePhase N α w r.2 *
    (jTestDifferentiatedAmplitude (fun _ => 1)
      (volume : Measure (LaplaceRow N)).integrablePower (sliceAmplitude N F w t α) r.1 *
      Complex.exp (Complex.I * sliceFrequency N r.2 r.1)) /
      sliceFrequencyFactor N r.2 ^ (volume : Measure (LaplaceRow N)).integrablePower
private theorem sliceBoundaryIntegrand_eq {N : ℕ} {F : Input N → ℂ}
    (hF : spectralTest (N + 1) F) (w : TodaState N) (t α : ℝ) (hα : 0 < α)
    (hB : Integrable (sliceBoundaryIntegrand N F w t α) (volume.prod (sliceOrthant N))) :
    sliceTransform N F α (integrable_sliceIntegrand N F hF α hα) (w, t) =
      ∫ r, sliceBoundaryIntegrand N F w t α r ∂volume.prod (sliceOrthant N) := by
  let A := sliceAmplitude N F w t α
  let L (a : Input N) (u : LaplaceRow N) :=
    ∏ i : Fin (N + 1) × Fin (N + 2),
      Complex.exp (-((α : ℂ) + Complex.I * ↑(w i.1 - a i.2)) * u i)
  have hA := sliceAmplitude_smooth hF.2.1 w t α (by linarith only [hα])
  have hS := hF.1.of_isClosed_subset (isClosed_tsupport _) (sliceAmplitude_support F w t α)
  have hiA := hA.continuous.integrable_of_hasCompactSupport (μ := volume) hS
  have hiU : Integrable (fun u : LaplaceRow N => ∏ i, Real.exp (-α * u i)) (sliceOrthant N) :=
    Integrable.fintype_prod fun _ => integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  have hC : Continuous (fun r : Input N × LaplaceRow N => A r.1 * L r.1 r.2) := by
    apply (hA.continuous.comp continuous_fst).mul
    unfold L
    fun_prop
  have hi : Integrable (fun r : Input N × LaplaceRow N => A r.1 * L r.1 r.2)
      (volume.prod (sliceOrthant N)) := by
    refine (hiA.norm.mul_prod hiU).mono' hC.aestronglyMeasurable (.of_forall fun r => ?_)
    simp [A, L, norm_prod, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im]
  -- Recurrence and the product Laplace integral give the original spectral integrand.
  have hrec (a : Input N) :
      (sliceDensity N a : ℂ) * sliceIntegrand N F α w t a =
        ∫ u, A a * L a u ∂sliceOrthant N := by
    have h := (gammaProduct_eq_shift_mul_laplace hα w a).2
    rw [integral_const_mul]
    simp only [A, sliceAmplitude, sliceIntegrand]
    change gammaProduct α w a = gammaProduct (α + 1) w a * (∫ u, L a u ∂sliceOrthant N) at h
    rw [h]
    ring
  rw [sliceTransform, (integral_sliceDensity N _ (integrable_sliceIntegrand N F hF α hα w t)).2]
  simp_rw [hrec]
  rw [integral_integral_swap hi, integral_prod_symm _ hB]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [L, slice_laplace_split, mul_left_comm (A _), integral_const_mul]
  -- Integrate by parts along the all-ones spectral direction.
  have hparts := (integral_fourierPhase_eq_div A hA hS volume (sliceFrequency N u)
    (fun _ => 1) (volume : Measure (LaplaceRow N)).integrablePower).2.2
  have hfreq : sliceFrequency N u (fun _ => 1) = ∑ i, u i := by
    simp [sliceFrequency_apply]
  rw [hparts, hfreq, ← mul_div_assoc]
  simp only [sliceBoundaryIntegrand, sliceFrequencyFactor, integral_div, integral_const_mul]
  rfl
private theorem sliceBoundaryIntegrand_continuousOn {N : ℕ} {F : Input N → ℂ}
    (hF : ContDiff ℝ ∞ F) (w : TodaState N) (t : ℝ) :
    ContinuousOn (Function.uncurry (sliceBoundaryIntegrand N F w t))
      (Ioi (-1 : ℝ) ×ˢ univ) := by
  let k := (volume : Measure (LaplaceRow N)).integrablePower
  let D := fun α => jTestDifferentiatedAmplitude (fun _ => 1) k (sliceAmplitude N F w t α)
  have hD := (jTestDifferentiatedAmplitude_contDiffOn isOpen_Ioi
    (sliceAmplitude_joint hF w t) (fun _ => 1) k).continuousOn
  have hD' : ContinuousOn (fun q : ℝ × (Input N × LaplaceRow N) => D q.1 q.2.1)
      (Ioi (-1 : ℝ) ×ˢ univ) :=
    hD.comp (f := fun q : ℝ × (Input N × LaplaceRow N) => (q.1, q.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hP : Continuous (fun q : ℝ × (Input N × LaplaceRow N) =>
      sliceLaplacePhase N q.1 w q.2.2) := by unfold sliceLaplacePhase; fun_prop
  have hQ : Continuous (fun q : ℝ × (Input N × LaplaceRow N) =>
      Complex.exp (Complex.I * sliceFrequency N q.2.2 q.2.1)) := by
    simp only [sliceFrequency_apply]
    fun_prop
  have hR : Continuous (fun q : ℝ × (Input N × LaplaceRow N) =>
      sliceFrequencyFactor N q.2.2 ^ k) := by unfold sliceFrequencyFactor; fun_prop
  exact (hP.continuousOn.mul (hD'.mul hQ.continuousOn)).div hR.continuousOn
    (fun q _ => pow_ne_zero k (fun h => by
      have he := congrArg Complex.re h
      simp [sliceFrequencyFactor, Complex.mul_re] at he))

/-- The pointwise boundary of the regularized slice in Astra (S), including coincident
coordinates of the lower spectral row. -/
private theorem sliceTransform_pointwise_boundary (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (hF : spectralTest (N + 1) F) (w : TodaState N) (t : ℝ) :
    ∃ S : ℂ, Tendsto (fun α : {r : ℝ // 0 < r} =>
      sliceTransform N F α (integrable_sliceIntegrand N F hF α α.property) (w, t))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 S) := by
  let k := (volume : Measure (LaplaceRow N)).integrablePower
  let μ := (volume : Measure (Input N)).prod (sliceOrthant N)
  let B := sliceBoundaryIntegrand N F w t
  let A := sliceAmplitude N F w t
  let D := fun α => jTestDifferentiatedAmplitude (fun _ => 1) k (A α)
  have hD := (jTestDifferentiatedAmplitude_contDiffOn isOpen_Ioi
    (sliceAmplitude_joint hF.2.1 w t) (fun _ => 1) k).continuousOn
  have hB := sliceBoundaryIntegrand_continuousOn hF.2.1 w t
  -- Compact support and a compact regulator interval give one bound on the differentiated amplitude.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hF.1).exists_bound_of_continuousOn
    (hD.mono fun q hq => ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hq.1.1, mem_univ _⟩)
  let g (r : Input N × LaplaceRow N) :=
    (tsupport F).indicator (fun _ => C) r.1 * ‖sliceFrequencyFactor N r.2‖⁻¹ ^ k
  have hg : Integrable g μ :=
    ((integrable_indicator_iff (isClosed_tsupport F).measurableSet).mpr
      (integrableOn_const hF.1.measure_ne_top)).mul_prod (integrable_sliceFrequencyFactor N)
  have hmeas (α : ℝ) (hα : -1 < α) : AEStronglyMeasurable (B α) μ :=
    (continuousOn_univ.mp (hB.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hα, mem_univ _⟩))).aestronglyMeasurable
  have hbound (α : ℝ) (hα : α ∈ Icc 0 1) : ∀ᵐ r ∂μ, ‖B α r‖ ≤ g r := by
    have hS := (jTestDifferentiatedAmplitude_smooth_support (fun _ => 1) k
      (sliceAmplitude_smooth hF.2.1 w t α (by linarith only [hα.1]))).2.trans
      (sliceAmplitude_support F w t α)
    have horth : ∀ᵐ u ∂sliceOrthant N, ∀ i, 0 ≤ u i := by
      unfold sliceOrthant
      rw [← Measure.restrict_pi_pi (μ := fun _ => volume)]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with u hu
      exact fun i => (hu i (mem_univ i)).le
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Input N)))).ae horth] with r hu
    have hP : ‖sliceLaplacePhase N α w r.2‖ ≤ 1 := by
      rw [sliceLaplacePhase, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      simpa [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im] using
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.1 (hu i))))
    have hQ : ‖Complex.exp (Complex.I * sliceFrequency N r.2 r.1)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    simp only [B, sliceBoundaryIntegrand, div_eq_mul_inv, norm_mul, norm_inv, hQ, mul_one, norm_pow,
      inv_pow, g]
    by_cases hr : r.1 ∈ tsupport F
    · rw [indicator_of_mem hr]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (hC (α, r.1) ⟨hα, hr⟩)) (by positivity)
    · rw [indicator_of_notMem hr, image_eq_zero_of_notMem_tsupport (fun hf => hr (hS hf))]
      simp
  let l : Filter {r : ℝ // 0 < r} := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hval : Tendsto (Subtype.val : {r : ℝ // 0 < r} → ℝ) l (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hα : ∀ᶠ α : {r : ℝ // 0 < r} in l, (α : ℝ) ∈ Icc 0 1 := by
    filter_upwards [hval.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with α h
    exact ⟨α.property.le, h.le⟩
  -- The same integrable majorant applies at zero, so dominated convergence gives the representative.
  refine ⟨∫ r, B 0 r ∂μ, ?_⟩
  have hlim : Tendsto (fun α : {r : ℝ // 0 < r} => ∫ r, B α r ∂μ) l
      (𝓝 (∫ r, B 0 r ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg (.of_forall fun r => ?_)
    · exact .of_forall fun α => hmeas α (by linarith only [α.property])
    · exact hα.mono fun α h => hbound α h
    · have hcont : ContinuousAt (fun α : ℝ => B α r) 0 :=
        (hB.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ h => ⟨h, mem_univ _⟩) (s := Ioi (-1 : ℝ)) 0 (by norm_num : (-1 : ℝ) < 0)).continuousAt
            (Ioi_mem_nhds (by norm_num))
      exact hcont.tendsto.comp hval
  apply hlim.congr'
  filter_upwards [hα] with α h
  exact (sliceBoundaryIntegrand_eq hF w t α α.property
    (hg.mono' (hmeas α (by linarith only [α.property])) (hbound α h))).symm
private def traceDifferenceRow (N : ℕ) (a : Input N) (d : TodaState N) : Input N :=
  a + Fin.snoc d (-trace d)
private theorem traceDifferenceRow_eq (N : ℕ) (a : Input N) (d : TodaState N) :
    traceDifferenceRow N a d = equalTraceRow N a (d + fun j => a j.castSucc) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [traceDifferenceRow, equalTraceRow, Pi.add_apply, Fin.snoc_last, trace]
    rw [Fin.sum_univ_castSucc (f := a), Finset.sum_add_distrib]
    ring
  · simp [traceDifferenceRow, equalTraceRow, add_comm (a j.castSucc)]
private theorem slicePair_shifted_continuous {N : ℕ} {r : Input N → ℝ}
    (hr : Continuous r) {F G : Input N → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun q : (ℝ × TodaState N) × Input N =>
      slicePairAmplitude r F G (max q.1.1 (-1 / 2)) q.2 (traceDifferenceRow N q.2 q.1.2)) := by
  have hb : Continuous (fun q : (ℝ × TodaState N) × Input N =>
      traceDifferenceRow N q.2 q.1.2) := by
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [traceDifferenceRow, Pi.add_apply, Fin.snoc_last, Fin.snoc_castSucc, trace] <;> fun_prop
  exact (continuous_slicePairAmplitude hr hF hG).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk hb))
private def shiftedSlicePair {N : ℕ} (r : Input N → ℝ) (F : Input N → ℂ)
    (q : ℝ × TodaState N) (a : Input N) : ℂ :=
  slicePairAmplitude r F F (max q.1 (-1 / 2)) a (traceDifferenceRow N a q.2)
private def slicePairKernel (N : ℕ) (F : Input N → ℂ) (ε : ℝ) (p : Input N × TodaState N) : ℂ :=
      let b := equalTraceRow N p.1 p.2
      F p.1 * star (F b) * ↑(rho p.1 * rho b) * gammaProduct ε b p.1 /
        Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)
private def slicePairTraceKernel (N : ℕ) (ε : ℝ) (d : TodaState N) : ℂ :=
    ∏ j : Fin (N + 2), ((ε : ℂ) + Complex.I * ↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j))⁻¹
private theorem integrable_shiftedSlicePair {N : ℕ} {r : Input N → ℝ}
    (hrS : Continuous r) {F : Input N → ℂ} (hF : spectralTest (N + 1) F)
    (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun p : Input N × TodaState N => shiftedSlicePair r F (ε, p.2) p.1 * slicePairTraceKernel N ε p.2)
      ((volume : Measure (Input N)).prod volume) := by
    let A := shiftedSlicePair r F
    let D := slicePairTraceKernel N
    have hA : Continuous (Function.uncurry A) :=
      slicePair_shifted_continuous hrS hF.2.1.continuous hF.2.1.continuous
    let down (p : Input N × Input N) : Input N × TodaState N :=
      (p.1, fun j => p.2 j.castSucc - p.1 j.castSucc)
    have hd : Continuous down := by unfold down; fun_prop
    have hs : HasCompactSupport (fun p : Input N × TodaState N => A (ε, p.2) p.1 * D ε p.2) := by
      refine ((hF.1.prod hF.1).image hd).of_isClosed_subset (isClosed_tsupport _) ?_
      apply closure_minimal _ ((hF.1.prod hF.1).image hd).isClosed
      intro p hp
      refine ⟨(p.1, traceDifferenceRow N p.1 p.2), ⟨?_, ?_⟩, ?_⟩
      · by_contra h; exact hp (by simp [A, shiftedSlicePair, slicePairAmplitude, image_eq_zero_of_notMem_tsupport h])
      · by_contra h; exact hp (by simp [A, shiftedSlicePair, slicePairAmplitude, image_eq_zero_of_notMem_tsupport h])
      · ext j <;> simp [down, traceDifferenceRow]
    have hc : Continuous (fun p : Input N × TodaState N => A (ε, p.2) p.1) :=
      hA.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    exact (hc.mul ((continuous_trace_cauchy_kernel N ε hε).comp continuous_snd)).integrable_of_hasCompactSupport hs
private theorem integral_slicePair_shift {N : ℕ} {r : Input N → ℝ} (hrS : Continuous r)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) {F : Input N → ℂ}
    (hF : spectralTest (N + 1) F) (ε : ℝ) (hε : 0 < ε)
    (hiQ : Integrable (slicePairKernel N F ε)) :
    let A := shiftedSlicePair r F
    let D := slicePairTraceKernel N
    Integrable (fun d => (∫ a, A (ε, d) a) * D ε d) ∧
      (∫ p, slicePairKernel N F ε p) = ((N + 2).factorial : ℂ) *
        ((∫ d, (∫ a, A (ε, d) a) * D ε d) / Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)) := by
    intro A D
    have hi := integrable_shiftedSlicePair hrS hF ε hε
    refine ⟨by simpa only [integral_mul_const] using hi.integral_prod_right, ?_⟩
    have hclamp : max ε (-1 / 2) = ε := max_eq_left (by linarith only [hε])
    rw [Measure.volume_eq_prod, integral_prod _ (by simpa only [← Measure.volume_eq_prod] using hiQ)]
    simp_rw [slicePairKernel, integral_div, (slicePair_cauchy_section hrS hr F F hF ε hε _).2.2]
    have hshift (a : Input N) :
        (∫ u : TodaState N, slicePairAmplitude r F F ε a (equalTraceRow N a u) *
          ∏ j, ((ε : ℂ) + Complex.I * ↑(equalTraceRow N a u j - a j))⁻¹) =
        ∫ d, A (ε, d) a * D ε d := by
      rw [← integral_add_right_eq_self _ (fun j : Fin (N + 1) => a j.castSucc)]
      apply integral_congr_ae (.of_forall fun d => ?_)
      simp only [← traceDifferenceRow_eq, A, shiftedSlicePair, hclamp, D, slicePairTraceKernel]
      simp only [traceDifferenceRow, Pi.add_apply, add_sub_cancel_left]
    simp_rw [hshift]
    rw [integral_const_mul, mul_div_assoc]
    rw [integral_integral_swap hi]
    simp_rw [integral_mul_const]

-- Astra (19): integrate the outer row before taking the equal-trace limit.
private theorem slicePair_mixed_boundary (N : ℕ) (F : Input N → ℂ)
    (hF : spectralTest (N + 1) F) :
    let Q := slicePairKernel N F
    let c : ℝ := (2 * Real.pi) / ((N + 2).factorial * (2 * Real.pi) ^ (N + 2)) ^ 2
    (∀ ε > 0, Integrable (Q ε)) ∧ Integrable (fun a => F a * star (F a)) (sklyaninMeasure (N + 1)) ∧
    Tendsto (fun ε : ℝ => (c : ℂ) * ∫ p, Q ε p) (𝓝[>] 0)
      (𝓝 (∫ a, F a * star (F a) ∂sklyaninMeasure (N + 1))) := by
  obtain ⟨r, hrS, _, hr, hdiag⟩ := sklyanin_smooth_factor (N + 2)
  let K := tsupport F
  let A := shiftedSlicePair r F
  let B (q : ℝ × TodaState N) := ∫ a in K, A q a
  have hA : Continuous (Function.uncurry A) :=
    slicePair_shifted_continuous hrS.continuous hF.2.1.continuous hF.2.1.continuous
  have hB : Continuous B := continuous_parametric_integral_of_continuous hA hF.1
  have hzero (q : ℝ × TodaState N) (a : Input N) (ha : a ∉ K) : A q a = 0 := by
    simp [A, shiftedSlicePair, slicePairAmplitude, image_eq_zero_of_notMem_tsupport ha]
  have hBfull (q : ℝ × TodaState N) : B q = ∫ a, A q a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero q)
  have hC0 := continuous_slicePairAmplitude hrS.continuous hF.2.1.continuous hF.2.1.continuous
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ K)) := isCompact_Icc.prod (hF.1.prod hF.1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hC0.continuousOn
  have hlim := (cauchy_equal_trace_boundary_family N B hB.continuousAt
    (fun ε _ => hB.comp (continuous_const.prodMk continuous_id)) (by
      refine ⟨max C 0 * volume.real K, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with ε hp hq
      intro d
      have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hF.1.measure_lt_top⟩
      refine (norm_integral_le_of_norm_le_const (μ := volume.restrict K)
        (C := max C 0) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem hF.1.measurableSet] with a ha
        by_cases hb : traceDifferenceRow N a d ∈ K
        · exact (hC (ε, a, traceDifferenceRow N a d) ⟨⟨hp.le, hq.le⟩, ha, hb⟩).trans (le_max_left _ _)
        · simp [A, shiftedSlicePair, slicePairAmplitude, image_eq_zero_of_notMem_tsupport hb]
      · simp [measureReal_def])).2
  let Q := slicePairKernel N F
  let c : ℝ := (2 * Real.pi) / ((N + 2).factorial * (2 * Real.pi) ^ (N + 2)) ^ 2
  have hiQ (ε : ℝ) (hε : 0 < ε) : Integrable (Q ε) := by
    obtain ⟨_, _, _, _, _, hi, _⟩ := slice_mixed_norm N F F hF hF (ε / 2) (ε / 2)
      (by positivity) (by positivity)
    rwa [show ε / 2 + ε / 2 = ε by ring] at hi
  have hrewrite (ε : ℝ) (hε : 0 < ε) :
      (∫ p, Q ε p) = ((N + 2).factorial : ℂ) *
        ((∫ d, B (ε, d) * slicePairTraceKernel N ε d) / Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)) := by
    simp_rw [hBfull]
    exact (integral_slicePair_shift hrS.continuous (fun b => (hr b).2) hF ε hε (hiQ ε hε)).2
  have hB0 : B (0, 0) = ∫ a, (rho a : ℂ) * (F a * star (F a)) := by
    rw [hBfull]
    apply integral_congr_ae
    refine .of_forall fun a => ?_
    have hzero' : traceDifferenceRow N a 0 = a := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [traceDifferenceRow, trace]
    simp only [A, shiftedSlicePair, hzero', max_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 0), slicePairAmplitude,
      zero_add, ← pow_two]
    have hd : (↑(vandermonde a * r a) : ℂ) ^ 2 * gammaProduct 1 a a = ↑(rho a) := by
      unfold gammaProduct
      rw [Finset.prod_comm]
      simpa only [Complex.ofReal_one, mul_pow, Complex.ofReal_pow, Complex.ofReal_mul] using hdiag a
    rw [mul_assoc, Complex.ofReal_pow, hd]
    ring
  have hiF : Integrable (fun a => F a * star (F a)) (sklyaninMeasure (N + 1)) := by
    have := sklyaninLocallyFinite (N + 1)
    exact (hF.2.1.continuous.mul hF.2.1.continuous.star).integrable_of_hasCompactSupport hF.1.mul_right
  have hconst : (c : ℂ) * ((N + 2).factorial : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ (N + 1) =
      ((↑((N + 2).factorial * (2 * Real.pi) ^ (N + 2) : ℝ)) : ℂ)⁻¹ := by
    have hπ : (↑(2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfac : ((N + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N + 2)
    unfold c
    push_cast
    rw [pow_succ _ (N + 1)]
    field_simp
  have hv := hlim.const_mul ((c : ℂ) * ((N + 2).factorial : ℂ))
  refine ⟨hiQ, hiF, ?_⟩
  change Tendsto (fun ε : ℝ => (c : ℂ) * ∫ p, Q ε p) _ _
  rw [(integral_sliceDensity N _ hiF).2]
  simp only [← mul_assoc, hconst] at hv
  have hnorm : (∫ a, (sliceDensity N a : ℂ) * (F a * star (F a))) =
      ((↑((N + 2).factorial * (2 * Real.pi) ^ (N + 2) : ℝ)) : ℂ)⁻¹ * B (0, 0) := by
    rw [hB0, ← integral_const_mul]
    apply integral_congr_ae (.of_forall fun a => ?_)
    simp only [sliceDensity, Complex.ofReal_div]
    ring
  rw [hnorm]
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact hv.congr' (hpos.mono fun ε hε => by
    simpa only [slicePairTraceKernel, mul_assoc] using congrArg ((c : ℂ) * ·) (hrewrite ε hε).symm)

/-- The mixed-inner-product argument in Astra (S). A joint limit of the
pairings yields a strong limit with the specified norm. -/
private theorem tendsto_of_slice_pairing {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {l : Filter ι} [NeBot l] (U : ι → E) (g : F)
    (h : Tendsto (fun p : ι × ι => ⟪U p.2, U p.1⟫_ℂ) (l ×ˢ l) (𝓝 ⟪g, g⟫_ℂ)) :
    ∃ u : E, Tendsto U l (𝓝 u) ∧ ‖u‖ = ‖g‖ := by
  have hself := h.comp (tendsto_id.prodMk tendsto_id)
  have hre := Complex.continuous_re.tendsto ⟪g, g⟫_ℂ
  have he (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hg : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
  have hs : Tendsto (fun i => ‖U i‖ ^ 2) l (𝓝 (‖g‖ ^ 2)) := by
    simpa only [Function.comp_def, id_eq, he, hg] using hre.comp hself
  have hp := ((hs.comp tendsto_snd).sub ((hre.comp h).const_mul 2)).add (hs.comp tendsto_fst)
  have hz : ‖g‖ ^ 2 - 2 * (⟪g, g⟫_ℂ).re + ‖g‖ ^ 2 = 0 := by
    rw [hg]
    ring
  rw [hz] at hp
  have hsq (x y : E) : ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 = ‖x - y‖ ^ 2 :=
    (norm_sub_sq (𝕜 := ℂ) x y).symm
  have hd : Tendsto (fun p : ι × ι => dist (U p.2) (U p.1)) (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_def, dist_eq_norm, Real.sqrt_zero,
      hsq, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hp
  have hc : Cauchy (l.map U) := by
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    simpa only [mem_ofPred_eq, dist_comm] using hd.eventually (gt_mem_nhds hε)
  obtain ⟨u, hu⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hn := tendsto_nhds_unique (((continuous_norm.pow 2).tendsto u).comp hu) hs
  exact ⟨u, hu, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn⟩

/-- Strong and pointwise boundary of the spectral slice on smooth compact symmetric tests,
Astra (S). The same representative satisfies the boundary, symmetry, and norm claims.
The approved replacement for Kozlowski §3, from definition operateur integral S through
ecriture des deux representations pour la norme de F, uses Astra (19) and (18). -/
theorem slice_boundary (N : ℕ) (F : TodaState (N + 1) → ℂ) (hF : spectralTest (N + 1) F) :
    ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w t,
        Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
      (S : TodaState N × ℝ → ℂ),
      (∀ α hα, MemLp (sliceTransform N F α (hi α hα)) 2 (spectralProduct N)) ∧
      MemLp S 2 (spectralProduct N) ∧
      Tendsto (fun α : {r : ℝ // 0 < r} =>
        eLpNorm (sliceTransform N F α (hi α α.property) - S) 2 (spectralProduct N))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
      (∀ p, Tendsto (fun α : {r : ℝ // 0 < r} =>
        sliceTransform N F α (hi α α.property) p)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (S p))) ∧
      (∀ (σ : Equiv.Perm (Fin (N + 1))) w t, S ((fun i => w (σ i)), t) = S (w, t)) ∧
      eLpNorm S 2 (spectralProduct N) = eLpNorm F 2 (sklyaninMeasure (N + 1)) := by
  classical
  let hi := integrable_sliceIntegrand N F hF
  let R := {r : ℝ // 0 < r}
  let l : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have : NeBot l := comap_neBot_iff_frequently.2 (hpos.frequently.mono
    fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  have : IsCountablyGenerated l := inferInstanceAs (IsCountablyGenerated (comap _ (𝓝[>] (0 : ℝ))))
  let μ := spectralProduct N
  let V (α : R) := sliceTransform N F α (hi α α.property)
  have hV (α : ℝ) (hα : 0 < α) : MemLp (sliceTransform N F α (hi α hα)) 2 μ := by
    obtain ⟨_, _, h, _⟩ := slice_mixed_norm N F F hF hF α α hα hα
    exact h
  let U (α : R) := (hV α α.property).toLp (V α)
  have hU (α : R) : (U α : TodaState N × ℝ → ℂ) =ᵐ[μ] V α := (hV α α.property).coeFn_toLp
  have := sklyaninLocallyFinite (N + 1)
  have hFL : MemLp F 2 (sklyaninMeasure (N + 1)) :=
    hF.2.1.continuous.memLp_of_hasCompactSupport hF.1
  let g := hFL.toLp F
  -- The two positive heights enter the equal-trace formula through their sum.
  have hs : Tendsto (fun p : R × R => (p.1 : ℝ) + (p.2 : ℝ)) (l ×ˢ l) (𝓝[>] 0) := by
    have hv : Tendsto (Subtype.val : R → ℝ) l (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun p => add_pos p.1.property p.2.property⟩
    simpa only [zero_add, Function.comp_def] using (hv.comp tendsto_fst).add (hv.comp tendsto_snd)
  have hinner : Tendsto (fun p : R × R => ⟪U p.2, U p.1⟫_ℂ) (l ×ˢ l) (𝓝 ⟪g, g⟫_ℂ) := by
    have hg : ⟪g, g⟫_ℂ = ∫ a, F a * star (F a) ∂sklyaninMeasure (N + 1) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hFL.coeFn_toLp] with a ha
      simp only [g, RCLike.inner_apply, ha]
      rfl
    rw [hg]
    refine ((slicePair_mixed_boundary N F hF).2.2.comp hs).congr' (.of_forall fun p => ?_)
    obtain ⟨_, _, _, _, _, _, hp⟩ := slice_mixed_norm N F F hF hF p.1 p.2 p.1.property p.2.property
    refine hp.symm.trans ?_
    change (∫ a, V p.1 a * star (V p.2 a) ∂μ) = ⟪U p.2, U p.1⟫_ℂ
    rw [L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hU p.1, hU p.2] with a h₁ h₂
      simp only [RCLike.inner_apply, h₁, h₂]
      rfl)
  obtain ⟨u, hu, hn⟩ := tendsto_of_slice_pairing U g hinner
  have hstrong : Tendsto (fun α => eLpNorm (V α - ⇑u) 2 μ) l (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _ |>.mp hu).congr' (.of_forall fun α => ?_)
    exact eLpNorm_congr_ae ((hU α).sub ae_eq_rfl)
  -- A subsequence of the strong limit identifies the pointwise representative almost everywhere.
  choose S hS using fun p : TodaState N × ℝ => sliceTransform_pointwise_boundary N F hF p.1 p.2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hstrong).exists_seq_tendsto_ae'
  have heq : S =ᵐ[μ] u := hae.mono fun p hp =>
    tendsto_nhds_unique ((hS p).comp hns) hp
  refine ⟨hi, S, hV, (Lp.memLp u).ae_eq heq.symm, ?_, hS, ?_, ?_⟩
  · exact hstrong.congr' (.of_forall fun α => eLpNorm_congr_ae (ae_eq_rfl.sub heq.symm))
  · intro σ w t
    have hperm (α : R) : V α ((fun j => w (σ j)), t) = V α (w, t) := by
      apply integral_congr_ae (.of_forall fun a => ?_)
      unfold sliceIntegrand gammaProduct
      rw [Equiv.prod_comp σ (fun i => ∏ j, Complex.Gamma ((α : ℂ) + Complex.I * ↑(w i - a j)))]
    exact tendsto_nhds_unique ((hS _).congr hperm) (hS _)
  · rw [eLpNorm_congr_ae heq, ← Lp.enorm_def, ← Lp.enorm_toLp hFL]
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal hn

end
end PathLaws.Whittaker
