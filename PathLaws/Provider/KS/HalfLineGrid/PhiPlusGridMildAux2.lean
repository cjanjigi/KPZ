module

public import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridMildAux
import GaussianAnalysis.Exponential.CylindricalSobolevAux
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Convergence.SuperpositionReadouts
import GreensCDRP.Mild.SuperpositionBG
import GreensCDRP.MildSolutions.InitialConditionConsequences
import GreensCDRP.Noise.RestartCompatible
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Topology.CICM.Measure
import GreensCDRP.Walsh.Defs
import GreensCDRP.Walsh.IntegralExistsUnique
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private noncomputable def positiveCutApprox (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun y => min 1 (max ((n : ℝ) + 1)⁻¹ (((n : ℝ) + 1) * y)),
    continuous_const.min (continuous_const.max (continuous_const.mul continuous_id))⟩

private theorem positiveCutApprox_pos (n : ℕ) (y : ℝ) : 0 < positiveCutApprox n y :=
  lt_min one_pos ((by positivity : 0 < ((n : ℝ) + 1)⁻¹).trans_le (le_max_left _ _))

private theorem positiveCutApprox_le_one (n : ℕ) (y : ℝ) : positiveCutApprox n y ≤ 1 :=
  min_le_left _ _

private theorem positiveCutApprox_tendsto (y : ℝ) :
    Tendsto (fun n => positiveCutApprox n y) atTop (𝓝 ((Ioi 0).indicator (fun _ => (1 : ℝ)) y)) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  by_cases hy : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
    apply tendsto_const_nhds.congr'
    filter_upwards [htop.eventually_ge_atTop y⁻¹] with n hn
    exact (min_eq_left ((inv_mul_cancel₀ hy.ne').ge.trans
      ((mul_le_mul_of_nonneg_right hn hy.le).trans (le_max_right _ _)))).symm
  · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
    have hinv := tendsto_inv_atTop_zero.comp htop
    have hh : Continuous (fun x : ℝ => min 1 x) := continuous_const.min continuous_id
    have hlim : Tendsto (fun n : ℕ => min 1 ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hmin : Tendsto (fun n : ℕ => min 1 ((n : ℝ) + 1)⁻¹) atTop (𝓝 (min 1 (0 : ℝ))) :=
        (hh.tendsto 0).comp hinv
      simpa only [min_eq_right zero_le_one] using hmin
    apply hlim.congr
    intro n
    exact congrArg (min 1) (max_eq_left ((mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ (n : ℝ) + 1) (le_of_not_gt hy)).trans (by positivity))).symm

private theorem positiveCutApprox_integral {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ y, positiveCutApprox n y * f y) atTop (𝓝 (∫ y in Ioi 0, f y)) := by
  rw [← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
    (fun n => (positiveCutApprox n).continuous.measurable.aestronglyMeasurable.mul hf.1)
    hf.norm (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (positiveCutApprox_pos n y).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (positiveCutApprox_le_one n y)
  · have h := (positiveCutApprox_tendsto y).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f y) atTop (𝓝 (f y)))
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem hy, one_mul] using h
    · simpa only [indicator_of_notMem hy, zero_mul] using h
private theorem tendsto_Lp_two_of_dominated {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (u : ℕ → Lp ℝ 2 μ) (f : A → ℝ) (b : Lp ℝ 2 μ)
    (hbound : ∀ᵐ p ∂μ, ∀ n, ‖u n p‖ ≤ ‖b p‖)
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => u n p) atTop (𝓝 (f p))) :
    ∃ hf : MemLp f 2 μ, Tendsto u atTop (𝓝 (hf.toLp f)) := by
  have hle : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖b p‖ := (hbound.and hlim).mono fun p ⟨hb, hl⟩ =>
    le_of_tendsto hl.norm (Eventually.of_forall hb)
  have hf : MemLp f 2 μ := (Lp.memLp b).mono
    (aestronglyMeasurable_of_tendsto_ae _ (fun n => (Lp.aestronglyMeasurable (u n))) hlim) hle
  refine ⟨hf, (Lp.tendsto_Lp_iff_tendsto_eLpNorm u f hf).2 ?_⟩
  apply GaussianAnalysis.GaussianSobolev.tendsto_eLpNorm_two_of_dominated
    (fun n p => u n p - f p) (fun p => 2 * ‖b p‖)
  · intro n
    exact (Lp.aestronglyMeasurable (u n)).sub hf.aestronglyMeasurable
  · exact (Lp.memLp b).norm.const_mul 2
  · intro n
    filter_upwards [hbound, hle] with p hb hfp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖b p‖)]
    linarith [norm_sub_le (u n p) (f p), hb n]
  · filter_upwards [hlim] with p hp
    simpa only [sub_self] using hp.sub_const (f p)
private theorem mildWalsh_of_dominated_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r : ℝ}
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (G : (t : ℝ) → r ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W r G)
    (u : ℕ → ℝ → ℝ → Ω → ℝ) (V U : ℝ → ℝ → Ω → ℝ)
    (j : ℕ → ℝ → ℝ → Ω → ℝ) (jV jU : ℝ → ℝ → Ω → ℝ)
    (hu : ∀ n, IsMildSolution P W r G 1 (j n) (u n))
    (hV : IsMildSolution P W r G 1 jV V)
    (hlim : ∀ᵐ ω ∂P, ∀ (s : ℝ), r < s → ∀ y,
      Tendsto (fun n => u n s y ω) atTop (𝓝 (U s y ω)))
    (hbound : ∀ᵐ ω ∂P, ∀ (s : ℝ), r < s → ∀ y n, ‖u n s y ω‖ ≤ ‖V s y ω‖)
    (hjlim : ∀ᵐ ω ∂P, ∀ (s : ℝ), r < s → ∀ y,
      Tendsto (fun n => j n s y ω) atTop (𝓝 (jU s y ω))) :
    ∃ J : walshDomain P r G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W r G J ∧
      ∀ (t : ℝ), r < t → ∀ x, ∃ X : walshDomain P r G,
        ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
          (fun p => (Ioo r t).indicator (fun _ => (1 : ℝ)) p.2.1 *
            heat (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
        U t x =ᵐ[P] fun ω => jU t x ω + (J X : Ω → ℝ) ω := by
  obtain ⟨J, hJ, hunique⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW r G hG
  obtain ⟨_, _, JV, _, hVsol⟩ := hV
  refine ⟨J, hJ, fun t ht x => ?_⟩
  choose Ju hJu hsol using fun n => (hu n).2.2
  have hsame (n : ℕ) : Ju n = J := hunique _ (hJu n)
  choose Xu hXu hval using fun n => hsol n t ht x
  obtain ⟨XV, hXV, _⟩ := hVsol t ht x
  let μ := P.prod (volume : Measure (ℝ × ℝ))
  let K (p : Ω × (ℝ × ℝ)) := (Ioo r t).indicator (fun _ => (1 : ℝ)) p.2.1 *
    heat (t - p.2.1) (x - p.2.2)
  let f (p : Ω × (ℝ × ℝ)) := K p * U p.2.1 p.2.2 p.1
  have hXuall : ∀ᵐ p ∂μ, ∀ n, (Xu n : Lp ℝ 2 μ) p = K p * u n p.2.1 p.2.2 p.1 :=
    ae_all_iff.2 hXu
  have hle : ∀ᵐ p ∂μ, ∀ n, ‖(Xu n : Lp ℝ 2 μ) p‖ ≤ ‖(XV : Lp ℝ 2 μ) p‖ := by
    filter_upwards [hXV, hXuall, Measure.quasiMeasurePreserving_fst.ae hbound] with p h1 h2 hp n
    rw [h2 n, h1]
    change ‖K p * u n p.2.1 p.2.2 p.1‖ ≤ ‖K p * V p.2.1 p.2.2 p.1‖
    rw [norm_mul (K p) (u n p.2.1 p.2.2 p.1), norm_mul (K p) (V p.2.1 p.2.2 p.1)]
    by_cases hs : p.2.1 ∈ Ioo r t
    · exact mul_le_mul_of_nonneg_left (hp p.2.1 hs.1 p.2.2 n) (norm_nonneg (K p))
    · simp only [K, indicator_of_notMem hs, zero_mul, norm_zero, le_refl]
  have hf : ∀ᵐ p ∂μ, Tendsto (fun n => (Xu n : Lp ℝ 2 μ) p) atTop (𝓝 (f p)) := by
    filter_upwards [hXuall, Measure.quasiMeasurePreserving_fst.ae hlim] with p he hp
    simp_rw [he]
    by_cases hs : p.2.1 ∈ Ioo r t
    · exact (hp _ hs.1 _).const_mul (K p)
    · simpa only [K, f, indicator_of_notMem hs, zero_mul] using tendsto_const_nhds
  obtain ⟨hfLp, hlimX⟩ := tendsto_Lp_two_of_dominated μ (fun n => Xu n) f XV hle hf
  have hmem : hfLp.toLp f ∈ walshDomain P r G :=
    (isClosed_walshDomain P r G).mem_of_tendsto hlimX (Eventually.of_forall fun n => (Xu n).2)
  let X : walshDomain P r G := ⟨hfLp.toLp f, hmem⟩
  refine ⟨X, hfLp.coeFn_toLp, ?_⟩
  have hlimJ := J.continuous.tendsto X |>.comp (tendsto_subtype_rng.2 hlimX)
  have hlimD : ∀ᵐ ω ∂P, Tendsto (fun n => (J (Xu n) : Ω → ℝ) ω) atTop
      (𝓝 (U t x ω - jU t x ω)) := by
    have hvals : ∀ᵐ ω ∂P, ∀ n, u n t x ω = j n t x ω + (J (Xu n) : Ω → ℝ) ω := by
      refine ae_all_iff.2 fun n => ?_
      filter_upwards [hval n] with ω hw
      simpa only [hsame n, one_mul] using hw
    filter_upwards [hvals, hlim, hjlim] with ω hw hu' hj'
    exact ((hu' _ ht _).sub (hj' _ ht _)).congr fun n => by rw [hw n, add_sub_cancel_left]
  have hident := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hlimJ)
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (J (Xu n))) hlimD)
  filter_upwards [hident] with ω hw
  linarith only [hw]
private theorem green_superposition_readout (z : NormalizedGreenFunction) (r t x : ℝ)
    (ht : r < t) (f : C(ℝ, ℝ)) (hf : ∀ y, 0 ≤ f y)
    (hz : ∀ y, 0 ≤ greenFunction z 1 r y t x ht) :
    let S := superposition z 1 r t x ht (volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (S < ⊤ → Integrable (fun y => greenFunction z 1 r y t x ht * f y)) ∧
      S.toReal = ∫ y, greenFunction z 1 r y t x ht * f y := by
  have hc : Continuous fun y : ℝ => z (⟨(r, y, t, x), ht.le⟩, 1) :=
    z.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_const)
  have hm := (measurable_heat.comp (f := fun y : ℝ => (t - r, x - y)) (by fun_prop)).mul hc.measurable
  change Measurable (fun y => greenFunction z 1 r y t x ht) at hm
  have he :
      superposition z 1 r t x ht (volume.withDensity (fun y => ENNReal.ofReal (f y))) =
        ∫⁻ y, ENNReal.ofReal (greenFunction z 1 r y t x ht * f y) := by
    unfold superposition
    refine (lintegral_withDensity_eq_lintegral_mul _ f.continuous.measurable.ennreal_ofReal
      hm.ennreal_ofReal).trans (lintegral_congr fun y => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf y), mul_comm]
  have hnonneg := ae_of_all (volume : Measure ℝ) fun y => mul_nonneg (hz y) (hf y)
  have hasm : AEStronglyMeasurable (fun y => greenFunction z 1 r y t x ht * f y) volume :=
    (hm.mul f.continuous.measurable).aestronglyMeasurable
  dsimp only
  rw [he]
  exact ⟨fun h => (lintegral_ofReal_ne_top_iff_integrable hasm hnonneg).1 h.ne,
    (integral_eq_lintegral_of_nonneg_ae hnonneg hasm).symm⟩

/-- The positive-cutoff restart in the proof of `eq:phiepsmild` with KS-E41.
Approximate the cutoff in `GreensCDRP.superposition_isMildSolution_of_bgCond_of_pos`
and pass to the limit under the Walsh isometry. -/
theorem isMildSolution_positiveCut {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (r : ℝ) (hr : 0 ≤ r)
    (F : Ω → C(ℝ, ℝ)) (hF : Measurable[noiseFiltration P W 0 r hr] F)
    (hpos : ∀ᵐ ω ∂P, ∀ y, 0 < F ω y)
    (hicm : ∀ᵐ ω ∂P,
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (F ω y)) ∈ icm)
    (hBG : ∃ a : ℝ, 0 < a ∧
      (⨆ y : ℝ, ENNReal.ofReal (Real.exp (-(a * |y|))) *
        ∫⁻ ω, ‖F ω y‖ₑ ^ (2 : ℝ) ∂P) < ⊤) :
    (∀ᵐ ω ∂P, ∀ (t : Ioi r) (x : ℝ),
      IntegrableOn (fun y => heat ((t : ℝ) - r) (x - y) * F ω y) (Ioi 0)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution P W r (fun t ht => noiseFiltration P W 0 t (hr.trans ht)) 1
        (fun t x ω => ∫ y in Ioi 0, heat (t - r) (x - y) * F ω y) U ∧
      ∀ᵐ ω ∂P, ∀ (t : Ioi r) (x : ℝ),
        IntegrableOn (fun y => greenFunction (Z ω) 1 r y t x t.2 * F ω y) (Ioi 0) ∧
        U t x ω = ∫ y in Ioi 0, greenFunction (Z ω) 1 r y t x t.2 * F ω y := by
  classical
  let G (t : ℝ) (ht : r ≤ t) := noiseFiltration P W 0 t (hr.trans ht)
  have hG := isNoiseCompatible_noiseFiltration_restart Ω P W hW 0 r hr
  have hZpos := isRnField_ae_positive Ω P W hW Z hZ
  let data (n : ℕ) (ω : Ω) := F ω * positiveCutApprox n
  have hdm (n : ℕ) : Measurable[G r le_rfl] (data n) := hF.mul measurable_const
  have hdp (n : ℕ) : ∀ᵐ ω ∂P, ∀ y, 0 < data n ω y :=
    hpos.mono fun ω hω y => mul_pos (hω y) (positiveCutApprox_pos n y)
  have hdle : ∀ᵐ ω ∂P, ∀ n y, data n ω y ≤ F ω y :=
    hpos.mono fun ω hω n y => mul_le_of_le_one_right (hω y).le (positiveCutApprox_le_one n y)
  have hdicm (n : ℕ) : ∀ᵐ ω ∂P,
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (data n ω y)) ∈ icm := by
    filter_upwards [hicm, hdp n, hdle] with ω hω hp hl
    refine ⟨?_, fun a ha => ?_⟩
    · intro hz
      have he := (withDensity_eq_zero_iff (data n ω).continuous.measurable.ennreal_ofReal.aemeasurable).1 hz
      obtain ⟨y, hy⟩ := he.exists
      exact (ENNReal.ofReal_pos.2 (hp y)).ne' hy
    · exact lt_of_le_of_lt (lintegral_mono' (withDensity_mono (ae_of_all _
        fun y => ENNReal.ofReal_le_ofReal (hl n y))) le_rfl) (hω.2 a ha)
  have hdbg (n : ℕ) : ∃ a : ℝ, 0 < a ∧
      (⨆ y : ℝ, ENNReal.ofReal (Real.exp (-(a * |y|))) *
        ∫⁻ ω, ‖data n ω y‖ₑ ^ (2 : ℝ) ∂P) < ⊤ := by
    obtain ⟨a, ha, hb⟩ := hBG
    refine ⟨a, ha, lt_of_le_of_lt (iSup_mono fun y => mul_le_mul_right ?_ _) hb⟩
    apply lintegral_mono_ae
    filter_upwards [hdp n, hpos, hdle] with ω hp hf hle
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_pos (hp y), abs_of_pos (hf y)]
    exact ENNReal.ofReal_le_ofReal (hle n y)
  -- Compare all continuous approximants to the uncut superposition.
  let S (f : Ω → C(ℝ, ℝ)) (t x : ℝ) (ω : Ω) :=
    if ht : r < t then
      (superposition (Z ω) 1 r t x ht (volume.withDensity (fun y => ENNReal.ofReal (f ω y)))).toReal
    else 0
  have hS f t (ht : r < t) x ω : S f t x ω =
      (superposition (Z ω) 1 r t x ht (volume.withDensity (fun y => ENNReal.ofReal (f ω y)))).toReal :=
    dite_eq_left ht
  obtain ⟨hheat, hsol⟩ := superposition_isMildSolution_of_bgCond_of_pos P W hW Z hZ hZpos
    r 1 G hG F hF (hpos.mono fun _ hp y => (hp y).le) hicm hBG
  let u n := S (data n)
  let j (n : ℕ) (t x : ℝ) (ω : Ω) := ∫ y, heat (t - r) (x - y) * data n ω y
  have hu (n : ℕ) : IsMildSolution P W r G 1 (j n) (u n) :=
    (superposition_isMildSolution_of_bgCond_of_pos P W hW Z hZ hZpos
      r 1 G hG (data n) (hdm n) ((hdp n).mono fun _ hp y => (hp y).le) (hdicm n) (hdbg n)).2
      (u n) (hS (data n))
  have hV := hsol (S F) (hS F)
  have hfin := isRnField_superposition_finite_bg Ω P W hW Z hZ r 1 F hicm
  have hgreen : ∀ᵐ ω ∂P, ∀ (t : ℝ) (ht : r < t) (x : ℝ),
      let f := fun y => greenFunction (Z ω) 1 r y t x ht * F ω y
      Integrable f ∧ (∀ y, 0 ≤ f y) ∧ (S F t x ω = ∫ y, f y) ∧
        ∀ n, u n t x ω = ∫ y, positiveCutApprox n y * f y := by
    filter_upwards [hZpos, hpos, hfin] with ω hz hp hf
    intro t ht x
    have hn (y : ℝ) : 0 ≤ greenFunction (Z ω) 1 r y t x ht :=
      mul_nonneg (HeatKernel.heat_nonneg _ _) (hz r y t x 1 ht.le).le
    obtain ⟨hi, he⟩ := green_superposition_readout (Z ω) r t x ht (F ω) (fun y => (hp y).le) hn
    refine ⟨hi (hf t ht x), fun y => mul_nonneg (hn y) (hp y).le, (hS F t ht x ω).trans he, ?_⟩
    intro n
    dsimp only [u]
    rw [hS (data n) t ht x ω]
    refine (green_superposition_readout (Z ω) r t x ht (data n ω)
      (fun y => (mul_pos (hp y) (positiveCutApprox_pos n y)).le) hn).2.trans ?_
    exact integral_congr_ae (ae_of_all _ fun y => by
      change _ * (F ω y * positiveCutApprox n y) = _
      ring)
  -- Select a single measurable event for the limits, so that all time sections are adapted.
  obtain ⟨E, hEae, hE, hEsub⟩ := IsMeasurablyGenerated.exists_measurable_subset hgreen
  have hEadapt (t : ℝ) (ht : r ≤ t) : MeasurableSet[G t ht] E := by
    have hN : nullSigmaAlgebra P ≤ G t ht := by
      unfold G noiseFiltration
      exact le_iInf fun a => le_iInf fun b => le_iInf fun ha => le_iInf fun hb =>
        nullSigmaAlgebra_le_noiseSigma P W _ _ _
    have hEc : MeasurableSet[nullSigmaAlgebra P] Eᶜ :=
      MeasurableSpace.GenerateMeasurable.basic _ ⟨hE.compl, ae_iff.mp hEae⟩
    exact (hN Eᶜ hEc).of_compl
  have hEevent : ∀ᵐ ω ∂P, ω ∈ E := hEae
  let U (t x : ℝ) (ω : Ω) :=
    if h : r < t ∧ ω ∈ E then ∫ y in Ioi 0, greenFunction (Z ω) 1 r y t x h.1 * F ω y else 0
  have hUeq (t x : ℝ) (ω : Ω) (ht : r < t) (hω : ω ∈ E) :
      U t x ω = ∫ y in Ioi 0, greenFunction (Z ω) 1 r y t x ht * F ω y :=
    dite_eq_left (show r < t ∧ ω ∈ E from ⟨ht, hω⟩)
  have hUl (ω : Ω) (hω : ω ∈ E) (t : ℝ) (ht : r < t) (x : ℝ) :
      Tendsto (fun n => u n t x ω) atTop (𝓝 (U t x ω)) := by
    obtain ⟨hi, _, _, he⟩ := hEsub hω t ht x
    rw [hUeq t x ω ht hω]
    exact (positiveCutApprox_integral hi).congr fun n => (he n).symm
  have him (t x : ℝ) (ht : r < t) : Measurable[G t ht.le] (U t x) := by
    let : MeasurableSpace Ω := G t ht.le
    refine measurable_of_tendsto_metrizable (fun n => ((hu n).2.1 t ht x).indicator
      (hEadapt t ht.le)) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ E
    · simpa only [indicator_of_mem hω] using hUl ω hω t ht x
    · simp only [indicator_of_notMem hω, U, hω, and_false, dite_eq_right, not_false_eq_true]
      exact tendsto_const_nhds
  have hjm : Measurable (fun p : Ω × Ioi r × ℝ => U p.2.1 p.2.2 p.1) := by
    refine measurable_of_tendsto_metrizable
      (fun n => (hu n).1.indicator (hE.preimage measurable_fst)) (tendsto_pi_nhds.2 fun p => ?_)
    by_cases hω : p ∈ Prod.fst ⁻¹' E
    · simpa only [indicator_of_mem hω] using hUl p.1 hω p.2.1 p.2.1.2 p.2.2
    · simp only [indicator_of_notMem hω, U, (show p.1 ∉ E from hω), and_false, dite_eq_right, not_false_eq_true]
      exact tendsto_const_nhds
  let jU (t x : ℝ) (ω : Ω) := ∫ y in Ioi 0, heat (t - r) (x - y) * F ω y
  have hju : ∀ᵐ ω ∂P, ∀ t, r < t → ∀ x,
      Tendsto (fun n => j n t x ω) atTop (𝓝 (jU t x ω)) := by
    filter_upwards [hheat] with ω hh t ht x
    refine (positiveCutApprox_integral (hh t ht x)).congr fun n => ?_
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [data, ContinuousMap.mul_apply, mul_left_comm, mul_comm])
  have hbound : ∀ᵐ ω ∂P, ∀ t, r < t → ∀ x n, ‖u n t x ω‖ ≤ ‖S F t x ω‖ := by
    filter_upwards [hgreen] with ω hg t ht x n
    obtain ⟨hi, hp, heF, he⟩ := hg t ht x
    let f y := greenFunction (Z ω) 1 r y t x ht * F ω y
    have hnon (y : ℝ) : 0 ≤ positiveCutApprox n y * f y := mul_nonneg (positiveCutApprox_pos n y).le (hp y)
    have hle (y : ℝ) : positiveCutApprox n y * f y ≤ f y :=
      mul_le_of_le_one_left (hp y) (positiveCutApprox_le_one n y)
    have hmeas := (positiveCutApprox n).continuous.measurable.aestronglyMeasurable.mul hi.1
    have hip : Integrable (fun y => positiveCutApprox n y * f y) :=
      hi.mono' hmeas (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hnon y)]; exact hle y)
    rw [he n, heF, Real.norm_of_nonneg (integral_nonneg hnon), Real.norm_of_nonneg (integral_nonneg hp)]
    exact integral_mono hip hi hle
  -- The common majorant permits the Walsh integral to pass to the L² limit.
  have hwalsh := mildWalsh_of_dominated_limit P W hW G hG u (S F) U j _ jU hu hV
    (hEevent.mono hUl) hbound hju
  obtain ⟨J, hJ, hfinal⟩ := hwalsh
  refine ⟨hheat.mono fun ω hh t x => (hh t t.2 x).integrableOn,
    U, ⟨hjm, fun t ht x => him t x ht, J, hJ, fun t ht x => ?_⟩, ?_⟩
  · obtain ⟨X, hX, hvalue⟩ := hfinal t ht x
    exact ⟨X, hX, by simpa only [one_mul] using hvalue⟩
  · filter_upwards [hEae] with ω hω t x
    exact ⟨(hEsub hω t t.2 x).1.integrableOn, hUeq t x ω t.2 hω⟩

private theorem positiveRestriction_mem_icm {f : ℝ → ℝ} (hf : f ∈ cicm) :
    (volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (f y)) ∈ icm := by
  have hm := cicm_withDensity_mem_icm ⟨f, hf⟩
  rw [← restrict_withDensity measurableSet_Ioi]
  refine ⟨?_, fun a ha => lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) (hm.2 a ha)⟩
  intro hzero
  have hz : (volume.withDensity fun y => ENNReal.ofReal (f y)) (Ioi 0) = 0 := by
    rw [← Measure.restrict_apply_univ, hzero]
    simp
  rw [withDensity_apply_eq_zero hf.1.measurable.ennreal_ofReal] at hz
  have he : {y | ENNReal.ofReal (f y) ≠ 0} = univ := by
    ext y
    exact iff_true_intro (ENNReal.ofReal_pos.2 (hf.2.1 y)).ne'
  rw [he, univ_inter, Real.volume_Ioi] at hz
  exact ENNReal.top_ne_zero hz

private theorem positiveRestriction_superposition (z : NormalizedGreenFunction) (s t x : ℝ)
    (hst : s < t) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hz : ∀ y, 0 ≤ physicalGreen z t x s y hst)
    (hfin : superposition z 1 s t x hst
      ((volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (f y))) < ⊤) :
    IntegrableOn (fun y => physicalGreen z t x s y hst * f y) (Ioi 0) ∧
    (superposition z 1 s t x hst
      ((volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (f y)))).toReal =
      ∫ y in Ioi 0, physicalGreen z t x s y hst * f y := by
  have hc : Continuous (fun y : ℝ => z (⟨(s, y, t, x), hst.le⟩, 1)) :=
    z.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_const)
  have hm : Measurable (fun y : ℝ => physicalGreen z t x s y hst) :=
    (measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul hc.measurable
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun y => physicalGreen z t x s y hst * f y :=
    ae_of_all _ fun y => mul_nonneg (hz y) (hf0 y)
  have hsm := (hm.mul hf).aestronglyMeasurable
    (μ := (volume : Measure ℝ).restrict (Ioi 0))
  have hsuper : superposition z 1 s t x hst
      ((volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (f y))) =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (physicalGreen z t x s y hst * f y) := by
    change (∫⁻ y, ENNReal.ofReal (physicalGreen z t x s y hst)
      ∂(volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (f y))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hm.ennreal_ofReal]
    apply lintegral_congr
    intro y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf0 y), mul_comm]
  rw [hsuper] at hfin ⊢
  exact ⟨⟨hsm, (hasFiniteIntegral_iff_ofReal hnn).2 hfin⟩,
    (integral_eq_lintegral_of_nonneg_ae hnn hsm).symm⟩

private theorem gridCylinderIntegral_mem_cicm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (ε : Ioi (0 : ℝ)) (θ : ℝ)
      (hI : ∀ (t : Ioi (0 : ℝ)) (x : ℝ),
        IntegrableOn (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _))
      (t : Ioi (0 : ℝ)),
      (fun x => gridCylinderIntegral ε (Z ω) θ t x t.2 (hI t x)) ∈ cicm := by
  filter_upwards [isRnField_superposition_readout_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hRead hZpos
  intro ε θ hI
  have hp (s : ℝ) (t : Ioi s) (x y : ℝ) : 0 ≤ physicalGreen (Z ω) t x s y t.2 :=
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hZpos s y t x 1 t.2.le).le
  let v (t : Ioi (0 : ℝ)) (x : ℝ) := gridCylinderIntegral ε (Z ω) θ t x t.2 (hI t x)
  have hstep (n : ℕ) :
      ∀ t : Ioi (0 : ℝ), (t : ℝ) ≤ ((n : ℝ) + 1) * ε → v t ∈ cicm := by
    induction n with
    | zero =>
        intro t ht
        have ht' : (t : ℝ) ≤ ε := by simpa using ht
        let μ : ↥icm := ⟨(volume.restrict (Ioi 0)).withDensity
          (fun y => ENNReal.ofReal (Real.exp (θ * y))), positiveExponential_mem_icm θ⟩
        have heq (x : ℝ) : v t x = (superposition (Z ω) 1 0 t x t.2 μ.1).toReal :=
          (gridCylinderIntegral_firstMesh ε (Z ω) θ t x ht' (hI t x)).2.trans (by
            rw [(positiveRestriction_superposition _ _ _ _ _ _
              (by fun_prop) (fun _ => (Real.exp_pos _).le) (hp 0 t x)
              ((hRead μ 0 t 1 t.2).1 x).1.2).2]
            exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))
        exact (funext heq).symm ▸ (hRead μ 0 t 1 t.2).2.1
    | succ n ih =>
        intro t ht
        by_cases hle : (t : ℝ) ≤ ((n : ℝ) + 1) * ε
        · exact ih t hle
        let k : ℤ := (n : ℤ) + 1
        have hk : (k : ℝ) = (n : ℝ) + 1 := by simp [k]
        have hc : 0 < (k : ℝ) * ε := by rw [hk]; exact mul_pos (by positivity) ε.2
        let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hc⟩
        have hct : (c : ℝ) < t := by change (k : ℝ) * ε < t; rw [hk]; exact lt_of_not_ge hle
        have ht' : (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε := by simpa [hk, Nat.cast_succ] using ht
        have hv : v c ∈ cicm := ih c (by change (k : ℝ) * ε ≤ _; rw [hk])
        let μ : ↥icm := ⟨(volume.restrict (Ioi 0)).withDensity
          (fun y => ENNReal.ofReal (v c y)), positiveRestriction_mem_icm hv⟩
        have heq (x : ℝ) : v t x = (superposition (Z ω) 1 c t x hct μ.1).toReal :=
          (gridCylinderIntegral_lastMesh ε (Z ω) θ x t k hc hct ht' (hI t x)
            (hI c)).2.trans
              (positiveRestriction_superposition _ _ _ _ _ _ hv.1.measurable
                (fun y => (hv.2.1 y).le) (hp c ⟨t, hct⟩ x) ((hRead μ c t 1 hct).1 x).1.2).2.symm
        exact (funext heq).symm ▸ (hRead μ c t 1 hct).2.1
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / ε)
  exact hstep n t ((div_le_iff₀ ε.2).1 (hn.le.trans (le_add_of_nonneg_right zero_le_one)))

/-- The continuous adapted readout of the pre-cut cylinder in `eq:phiepsdef` with KS-E41. -/
theorem exists_gridCylinder_cutDatum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (ε : Ioi (0 : ℝ)) (θ : ℝ)
    (r : Ioi (0 : ℝ)) (Φ : ℝ → Ω → ℝ)
    (hadapt : ∀ y, Measurable[noiseFiltration P W 0 r r.2.le] (Φ y))
    (hcyl : ∀ᵐ ω ∂P, ∀ y, ∃ h : IntegrableOn
      (gridGreenWeight ε (Z ω) θ r y r.2) (positiveOrthant _),
      Φ y ω = gridCylinderIntegral ε (Z ω) θ r y r.2 h) :
    ∃ F : Ω → C(ℝ, ℝ),
      Measurable[noiseFiltration P W 0 r r.2.le] F ∧
      (∀ᵐ ω ∂P, ∀ y, F ω y = Φ y ω) ∧
      ∀ᵐ ω ∂P,
        (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (F ω y)) ∈ icm := by
  classical
  obtain ⟨A, _, hAae, Q, _, hQ⟩ := phiPlusGrid_eq_cylinder P W hW Z hZ
  have hI : ∀ᵐ ω ∂P, ∀ (t : Ioi (0 : ℝ)) (x : ℝ),
      IntegrableOn (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _) := by
    filter_upwards [hAae] with ω hω t x
    obtain ⟨_, _, _, hgrid⟩ := hQ ⟨ω, hω⟩ θ t t.2 x
    exact (hgrid ε).1
  -- The original cylinder and the section supplied by the caller agree on the common event.
  have hC : ∀ᵐ ω ∂P, (fun y => Φ y ω) ∈ cicm := by
    filter_upwards [hcyl, hI, gridCylinderIntegral_mem_cicm P W hW Z hZ] with ω hc hi hpath
    have he (y : ℝ) : Φ y ω = gridCylinderIntegral ε (Z ω) θ r y r.2 (hi r y) := by
      obtain ⟨_, he⟩ := hc y
      exact he
    exact (funext he).symm ▸ hpath ε θ hi r
  obtain ⟨E, hEae, hEm, hE⟩ := IsMeasurablyGenerated.exists_measurable_subset hC
  have hEv : ∀ᵐ ω ∂P, ω ∈ E := hEae
  let m := noiseFiltration P W 0 r r.2.le
  have hEadapt : MeasurableSet[m] E := by
    have hm : @nullSigmaAlgebra Ω mΩ P ≤ m := by
      unfold m noiseFiltration
      exact le_iInf fun a => le_iInf fun b => le_iInf fun ha => le_iInf fun hb =>
        @nullSigmaAlgebra_le_noiseSigma Ω mΩ P W _ _ _
    exact (hm Eᶜ (MeasurableSpace.GenerateMeasurable.basic _ ⟨hEm.compl, ae_iff.mp hEv⟩)).of_compl
  let F (ω : Ω) : C(ℝ, ℝ) := if h : ω ∈ E then ⟨fun y => Φ y ω, (hE h).1⟩ else 0
  have hF (ω : Ω) (hω : ω ∈ E) : F ω = ⟨fun y => Φ y ω, (hE hω).1⟩ := dite_eq_left hω
  refine ⟨F, ?_, hEv.mono fun ω hω y => congrArg (fun (f : C(ℝ, ℝ)) => f y) (hF ω hω), ?_⟩
  · let : MeasurableSpace Ω := m
    refine ContinuousMap.measurable_iff_eval.2 fun y => ?_
    have he : (fun ω => F ω y) = E.indicator (Φ y) := by
      funext ω
      by_cases hω : ω ∈ E
      · rw [hF ω hω, indicator_of_mem hω]
        rfl
      · rw [indicator_of_notMem hω]
        change (if h : ω ∈ E then ⟨fun y => Φ y ω, (hE h).1⟩ else (0 : C(ℝ, ℝ))) y = _
        rw [dite_eq_right hω]
        rfl
    rw [he]
    exact (hadapt y).indicator hEadapt
  · filter_upwards [hEv] with ω hω
    rw [hF ω hω]
    exact cicm_withDensity_mem_icm ⟨_, hE hω⟩

end PathLaws.KS

end
