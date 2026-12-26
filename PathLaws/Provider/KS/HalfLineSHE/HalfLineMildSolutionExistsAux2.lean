module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux
public import PathLaws.StochasticIntegral.L2Aux
public import GreensCDRP.Walsh.Defs
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.Holder
import GaussianAnalysis.Frozen.BI.A3JointRepresentative.ExistsJointlyMeasurableRepresentative
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped ENNReal Topology

local notation "Q" => (volume : Measure (ℝ × ℝ))

private theorem norm_mul_le_sum_sq (u v : ℝ) : ‖u * v‖ ≤ (u ^ 2 + v ^ 2) / 2 := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]

private theorem integrable_mul_translate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {f g : Ω × (ℝ × ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun z => f z ^ 2) (P.prod Q))
    (hgi : Integrable (fun z => g z ^ 2) (P.prod Q)) (d : ℝ × ℝ) :
    Integrable (fun z => f z * g (z.1, z.2 + d)) (P.prod Q) := by
  have hmp := (MeasurePreserving.id P).prod (measurePreserving_add_right Q d)
  have hgit : Integrable (fun z => g (z.1, z.2 + d) ^ 2) (P.prod Q) :=
    hmp.integrable_comp_of_integrable hgi
  exact ((hfi.add hgit).div_const 2).mono'
    (hf.mul (hg.comp hmp.measurable)).aestronglyMeasurable
    (ae_of_all _ fun z => norm_mul_le_sum_sq _ _)

private theorem continuous_pair_translate_space {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    Continuous (fun d : ℝ × ℝ => ∫ q, f q * g (q + d) ∂Q) := by
  let Z := hg.toLp g
  let X := hf.toLp f
  have hmp (d : ℝ × ℝ) := measurePreserving_add_right Q d
  let tr (d : ℝ × ℝ) : C(ℝ × ℝ, ℝ × ℝ) := ⟨(· + d), continuous_id.add continuous_const⟩
  have ht : Continuous tr :=
    ContinuousMap.continuous_of_continuous_uncurry tr (continuous_snd.add continuous_fst)
  have hct := (continuous_const (y := Z)).compMeasurePreservingLp ht hmp
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hc : Continuous (fun d => inner ℝ X (Lp.compMeasurePreserving _ (hmp d) Z)) :=
    continuous_const.inner hct
  convert hc using 1
  funext d
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving Z (hmp d),
    (hmp d).quasiMeasurePreserving.ae hg.coeFn_toLp] with q hq htq hZq
  change f q * g (q + d) = (Lp.compMeasurePreserving _ (hmp d) Z) q * X q
  rw [htq, hq, Function.comp_apply, hZq, mul_comm]

private theorem continuous_pair_translate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {f g : Ω × (ℝ × ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun z => f z ^ 2) (P.prod Q))
    (hgi : Integrable (fun z => g z ^ 2) (P.prod Q)) :
    Continuous (fun d : ℝ × ℝ => ∫ z, f z * g (z.1, z.2 + d) ∂(P.prod Q)) := by
  let F := fun d (ω : Ω) => ∫ q, f (ω, q) * g (ω, q + d) ∂Q
  have he (d : ℝ × ℝ) : (∫ z, f z * g (z.1, z.2 + d) ∂(P.prod Q)) = ∫ ω, F d ω ∂P :=
    integral_prod _ (integrable_mul_translate P hf hg hfi hgi d)
  simp only [he]
  have hm (d : ℝ × ℝ) : AEStronglyMeasurable (F d) P := by
    have hm : Measurable (fun z : Ω × (ℝ × ℝ) => f z * g (z.1, z.2 + d)) :=
      hf.mul (hg.comp (by fun_prop))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable
  let B := fun ω : Ω => ((∫ q, f (ω, q) ^ 2 ∂Q) + (∫ q, g (ω, q) ^ 2 ∂Q)) / 2
  have hB : Integrable B P := (hfi.integral_prod_left.add hgi.integral_prod_left).div_const _
  have hBdom (d : ℝ × ℝ) : ∀ᵐ ω ∂P, ‖F d ω‖ ≤ B ω := by
    filter_upwards [hfi.prod_right_ae, hgi.prod_right_ae] with ω hωf hωg
    have hmp := measurePreserving_add_right Q d
    have hωgt : Integrable (fun q => g (ω, q + d) ^ 2) Q :=
      hmp.integrable_comp_of_integrable hωg
    have hmajor := (hωf.add hωgt).div_const 2
    have hminor : Integrable (fun q => ‖f (ω, q) * g (ω, q + d)‖) Q := by
      refine hmajor.mono' ?_ (ae_of_all _ fun q => ?_)
      · exact ((hf.comp measurable_prodMk_left).mul
          (hg.comp (by fun_prop))).norm.aestronglyMeasurable
      · rw [norm_norm]
        exact norm_mul_le_sum_sq _ _
    calc
      _ ≤ ∫ q, ‖f (ω, q) * g (ω, q + d)‖ ∂Q := norm_integral_le_integral_norm _
      _ ≤ ∫ q, (f (ω, q) ^ 2 + g (ω, q + d) ^ 2) / 2 ∂Q :=
        integral_mono hminor hmajor fun q => norm_mul_le_sum_sq _ _
      _ = B ω := by
        have heq : (∫ q, g (ω, q + d) ^ 2 ∂Q) = ∫ q, g (ω, q) ^ 2 ∂Q :=
          hmp.integral_comp (MeasurableEquiv.addRight d).measurableEmbedding
            (fun q => g (ω, q) ^ 2)
        rw [integral_div, integral_add hωf hωgt, heq]
  refine continuous_of_dominated hm hBdom hB ?_
  filter_upwards [hfi.prod_right_ae, hgi.prod_right_ae] with ω hωf hωg
  exact continuous_pair_translate_space
    ((memLp_two_iff_integrable_sq (hf.comp measurable_prodMk_left).aestronglyMeasurable).mpr hωf)
    ((memLp_two_iff_integrable_sq (hg.comp measurable_prodMk_left).aestronglyMeasurable).mpr hωg)

private theorem integral_pair_future_square_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (G : (s : ℝ) → 0 ≤ s → MeasurableSpace Ω)
    (Z : Lp ℝ 2 (P.prod Q)) (hZ : Z ∈ (walshDomain P 0 G)ᗮ)
    (q : ℝ × ℝ) (hq : 0 ≤ q.1) (Y : Ω → ℝ) (hYG : Measurable[G q.1 hq] Y)
    (hY : MemLp Y 2 P) {δ : ℝ} (hδ : 0 < δ) :
    (∫ d in Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ,
      ∫ ω, Y ω * Z (ω, q + d) ∂P) = 0 := by
  let R := Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ
  let B := Ioc q.2 (q.2 + δ)
  let S := Ioc q.1 (q.1 + δ) ×ˢ B
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hSf : Q S ≠ ∞ := volume_Ioc_prod_ne_top _ _ (by simp [B])
  have hpre : (fun d => q + d) ⁻¹' S = R := by
    ext d
    simp only [mem_preimage, S, B, R, mem_prod, mem_Ioc, Prod.fst_add, Prod.snd_add]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm := memLp_two_mul_indicator P Y hY S hS hSf
  let V := hm.toLp _
  have hV : V ∈ walshDomain P 0 G := by
    apply walshElementarySet_subset_walshDomain P 0 G
    exact toLp_mem_walshElementarySet P 0 G 2 q.1 (q.1 + δ) hq B Y hS hSf
      (by linarith) hYG hY hY
  have hz : inner ℝ V Z = 0 := (walshDomain P 0 G).inner_right_of_mem_orthogonal hV hZ
  let H := fun z : Ω × (ℝ × ℝ) => Z z * (Y z.1 * S.indicator (fun _ => (1 : ℝ)) z.2)
  have he : (fun z => inner ℝ (V z) (Z z)) =ᵐ[P.prod Q] H := by
    filter_upwards [hm.coeFn_toLp] with z hz
    simp only [Real.inner_apply, V, hz, H]
    exact mul_comm _ _
  have hi : Integrable H (P.prod Q) := (L2.integrable_inner V Z).congr he
  rw [L2.inner_def, integral_congr_ae he, integral_prod_symm _ hi] at hz
  have hS_eq : (fun w => ∫ ω, H (ω, w) ∂P) =
      S.indicator (fun w => ∫ ω, Y ω * Z (ω, w) ∂P) := by
    funext w
    by_cases hw : w ∈ S
    · simp only [H, Set.indicator_of_mem hw, mul_one, mul_comm]
    · simp only [H, Set.indicator_of_notMem hw, mul_zero, integral_zero]
  rw [hS_eq, integral_indicator hS] at hz
  have hchange := (measurePreserving_add_left Q q).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft q).measurableEmbedding
    (fun w => ∫ ω, Y ω * Z (ω, w) ∂P) S
  rw [hpre] at hchange
  exact hchange.trans hz

private theorem eq_zero_of_integral_future_square_eq_zero {A : ℝ × ℝ → ℝ}
    (hA : Continuous A)
    (hzero : ∀ δ > (0 : ℝ), IntegrableOn A (Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ) ∧
      (∫ d in Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ, A d) = 0) :
    A 0 = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := 0))
    (|A 0| / 2) (half_pos (abs_pos.mpr hne))
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let R := Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ
  have hRm : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hRvol : Q R = ENNReal.ofReal δ * ENNReal.ofReal δ := by
    simp [R, Measure.volume_eq_prod, Measure.prod_prod]
  have hRf : Q R ≠ ∞ := by
    rw [hRvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hRp : 0 < Measure.real Q R := by
    rw [Measure.real, hRvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    exact mul_pos hδ hδ
  have : IsFiniteMeasure (Measure.restrict Q R) := ⟨by simpa using hRf.lt_top⟩
  have hcloseR (d : ℝ × ℝ) (hd : d ∈ R) : |A d - A 0| < |A 0| / 2 := by
    apply hclose
    rw [Prod.dist_eq]
    change max (dist d.1 (0 : ℝ)) (dist d.2 (0 : ℝ)) < ε
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hd.1.1.le, abs_of_nonneg hd.2.1.le]
    exact (max_le hd.1.2 hd.2.2).trans_lt (half_lt_self hε)
  obtain ⟨hi, hz⟩ := hzero δ hδ
  have hsmall : ∀ᵐ d ∂(Measure.restrict Q R), ‖A d - A 0‖ ≤ |A 0| / 2 := by
    filter_upwards [ae_restrict_mem (μ := Q) hRm] with d hd
    exact (hcloseR d hd).le
  have hbound : ‖∫ d in R, (A d - A 0)‖ ≤ (|A 0| / 2) * Measure.real Q R :=
    by simpa only [Measure.real, Measure.restrict_apply_univ] using
      norm_integral_le_of_norm_le_const hsmall
  rw [integral_sub hi (integrable_const _), hz, zero_sub, norm_neg,
    setIntegral_const, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hRp.le] at hbound
  nlinarith [mul_pos (abs_pos.mpr hne) hRp]

/-- Adapted jointly measurable square-integrable integrands supported at positive
times lie in the closed Walsh domain. This supplies elementary approximation
for the isometry in Dunlap–Sørensen `eq:secondmomentintegrals`. -/
theorem exists_walshDomain_of_adapted {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : (s : ℝ) → 0 ≤ s → MeasurableSpace Ω)
    (f : Ω × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hfi : MemLp f 2 (P.prod Q))
    (hG : ∀ (q : ℝ × ℝ) (hq : 0 ≤ q.1), Measurable[G q.1 hq] (fun ω => f (ω, q)))
    (hzero : ∀ (q : ℝ × ℝ), q.1 < 0 → ∀ ω, f (ω, q) = 0) :
    ∃ X : walshDomain P 0 G, ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod Q] f := by
  let X := hfi.toLp f
  let D := walshDomain P 0 G
  have : CompleteSpace D := completeSpace_walshDomain P 0 G
  suffices hX : X ∈ D by exact ⟨⟨X, hX⟩, hfi.coeFn_toLp⟩
  rw [← D.orthogonal_orthogonal]
  apply (Dᗮ.mem_orthogonal' X).mpr
  intro Z hZ
  let I := fun d : ℝ × ℝ => ∫ z, f z * Z (z.1, z.2 + d) ∂(P.prod Q)
  have hZmeas := (Lp.stronglyMeasurable Z).measurable
  have hf2 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hfi
  have hZ2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable Z)).mp (Lp.memLp Z)
  have hc : Continuous I := continuous_pair_translate P hf hZmeas hf2 hZ2
  -- Every future-square average pairs to zero with the orthogonal complement.
  have havg (δ : ℝ) (hδ : 0 < δ) :
      IntegrableOn I (Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ) ∧
        (∫ d in Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ, I d) = 0 := by
    let R := Ioc (0 : ℝ) δ ×ˢ Ioc (0 : ℝ) δ
    let μ := Measure.restrict Q R
    have hRf : Q R ≠ ∞ := volume_Ioc_prod_ne_top _ _ (by simp)
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hRf.lt_top⟩
    let H := fun z : (ℝ × ℝ) × Ω × (ℝ × ℝ) =>
      f z.2 * Z (z.2.1, z.2.2 + z.1)
    have hHmeas : Measurable H := (hf.comp measurable_snd).mul (hZmeas.comp (by fun_prop))
    have hsec (d : ℝ × ℝ) : Integrable (fun z => H (d, z)) (P.prod Q) :=
      integrable_mul_translate P hf hZmeas hf2 hZ2 d
    have hHi : Integrable H (μ.prod (P.prod Q)) := by
      refine (integrable_prod_iff hHmeas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ hsec, ?_⟩
      have hmeas := hHmeas.norm.stronglyMeasurable.integral_prod_right'
        (ν := P.prod Q)
      let C := ((∫ z, f z ^ 2 ∂(P.prod Q)) + (∫ z, Z z ^ 2 ∂(P.prod Q))) / 2
      refine (integrable_const C).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun d => ?_)
      have hm := (MeasurePreserving.id P).prod (measurePreserving_add_right Q d)
      have hZi : Integrable (fun z => Z (z.1, z.2 + d) ^ 2) (P.prod Q) :=
        hm.integrable_comp_of_integrable hZ2
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ ≤ ∫ z, (f z ^ 2 + Z (z.1, z.2 + d) ^ 2) / 2 ∂(P.prod Q) :=
          integral_mono (hsec d).norm ((hf2.add hZi).div_const _) fun _ => norm_mul_le_sum_sq _ _
        _ = C := by
          have heq : (∫ z : Ω × (ℝ × ℝ), Z (z.1, z.2 + d) ^ 2 ∂(P.prod Q)) =
              ∫ z, Z z ^ 2 ∂(P.prod Q) :=
            hm.integral_comp
              ((MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.addRight d)).measurableEmbedding
              (fun z => Z z ^ 2)
          rw [integral_div, integral_add hf2 hZi, heq]
    refine ⟨hHi.integral_prod_left, ?_⟩
    let A := fun (d q : ℝ × ℝ) => ∫ ω, f (ω, q) * Z (ω, q + d) ∂P
    have hIA (d) : I d = ∫ q, A d q ∂Q := integral_prod_symm _ (hsec d)
    have hmp := ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap
      (μ := Q) (ν := P))).comp (measurePreserving_prodAssoc μ Q P)
    have hA := (hmp.integrable_comp_of_integrable hHi).integral_prod_left
    change (∫ d, I d ∂μ) = 0
    simp only [hIA]
    rw [integral_integral_swap (f := A) hA]
    have hz : (fun q => ∫ d, A d q ∂μ) =ᵐ[Q] 0 := by
      have hFsections := (Measure.measurePreserving_swap (μ := Q) (ν := P)
        |>.integrable_comp_of_integrable hf2).prod_right_ae
      filter_upwards [hFsections] with q hq
      by_cases hq0 : 0 ≤ q.1
      · have hFq : MemLp (fun ω => f (ω, q)) 2 P :=
          (memLp_two_iff_integrable_sq (hf.comp measurable_prodMk_right).aestronglyMeasurable).mpr hq
        exact integral_pair_future_square_eq_zero P G Z hZ q hq0 _ (hG q hq0) hFq hδ
      · simp [A, hzero q (lt_of_not_ge hq0)]
    rw [integral_congr_ae hz]
    exact integral_zero _ _
  have hI0 := eq_zero_of_integral_future_square_eq_zero hc havg
  rw [L2.inner_def]
  calc
    _ = I 0 := by
      apply integral_congr_ae
      filter_upwards [hfi.coeFn_toLp] with z hz
      simp only [Real.inner_apply, X, hz, add_zero, Prod.eta]
    _ = 0 := hI0

/-- The adapted killed heat convolution of Dunlap–Sørensen
`eq:secondmomentintegrals` belongs to the Walsh domain, by
`memLp_killedWalshIntegrand` and `exists_walshDomain_of_adapted`. -/
theorem exists_walshDomain_killedWalshIntegrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineField P W σ U) (hmoment : HasHalfLineSecondMomentBound P σ θ U)
    (p : halfLineInterior σ) :
    ∃ X : walshDomain P 0 (noiseFiltration P W 0),
      ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod Q] killedWalshIntegrand σ U p := by
  refine exists_walshDomain_of_adapted P (noiseFiltration P W 0) _
    (measurable_killedWalshIntegrand hU.1 p) (memLp_killedWalshIntegrand P W σ θ U hU hmoment p)
    ?_ ?_
  · intro q hq
    by_cases h : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
    · let r : halfLineDomain σ :=
        ⟨q, hq, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩
      have he : (fun ω => killedWalshIntegrand σ U p (ω, q)) =
          fun ω => GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) h.1.2 * U r ω := by
        funext ω
        unfold killedWalshIntegrand
        rw [dite_eq_left h]
      rw [he]
      exact measurable_const.mul (hU.2 r)
    · have he : (fun ω => killedWalshIntegrand σ U p (ω, q)) = fun _ => 0 := by
        funext ω
        unfold killedWalshIntegrand
        rw [dite_eq_right h]
      rw [he]
      exact measurable_const
  · intro q hq ω
    unfold killedWalshIntegrand
    rw [dite_eq_right (fun h => hq.not_gt h.1.1)]

/-- The Walsh integral of a supported integrand is measurable at its terminal time.
Dunlap–Sørensen `eq:phiepsmild` uses this measurability implicitly. In Lean,
truncate elementary integrands and apply `noiseSigma_le_noiseFiltration` to
the retained noise increments. -/
theorem measurable_walshIntegral_of_timeSupport {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ)
    (hW : IsWhiteNoise P W) (t : ℝ) (ht : 0 < t)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (X : walshDomain P 0 (noiseFiltration P W 0))
    (hX : ∀ᵐ z ∂(P.prod Q), t < z.2.1 →
      ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) z = 0) :
    Measurable[noiseFiltration P W 0 t ht.le] (J X : Ω → ℝ) := by
  let G := noiseFiltration P W 0
  let D := walshDomain P 0 G
  let m := G t ht.le
  let _ambient : MeasurableSpace Ω := mΩ
  let S := lpMeas ℝ ℝ m 2 P
  let E := Lp ℝ 2 (P.prod Q)
  let g : Ω × (ℝ × ℝ) → ℝ := fun z => (Iic t).indicator (fun _ => (1 : ℝ)) z.2.1
  have hgm : Measurable g :=
    (measurable_const.indicator measurableSet_Iic).comp (measurable_fst.comp measurable_snd)
  have hg : MemLp g ⊤ (P.prod Q) := memLp_top_of_bound hgm.aestronglyMeasurable 1
    (ae_of_all _ fun z => by by_cases hz : z.2.1 ≤ t <;> simp [g, hz])
  let M : E →L[ℝ] E := (ContinuousLinearMap.mul ℝ ℝ).holderL (P.prod Q) ⊤ 2 2 (hg.toLp g)
  have hM (V : E) : (M V : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z => g z * V z := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hg.toLp g) V,
      hg.coeFn_toLp] with z h₁ h₂
    rw [show M V = (ContinuousLinearMap.mul ℝ ℝ).holderL (P.prod Q) ⊤ 2 2 (hg.toLp g) V from rfl,
      ContinuousLinearMap.holderL_apply_apply, h₁, ContinuousLinearMap.mul_apply', h₂]
  -- A truncated elementary integrand remains elementary, or it vanishes.
  have helem (e : E) (he : e ∈ walshElementaryIntegrands P 0 G 2) :
      ∃ V : D, (V : E) = M e ∧ J V ∈ S := by
    obtain ⟨a, b, ha, B, Y, _, hB, hBf, hYG, hY, heq⟩ := he
    let R := Ioc a (min b t) ×ˢ B
    have hR : MeasurableSet R := measurableSet_Ioc.prod hB
    have hRf : Q R ≠ ∞ := volume_Ioc_prod_ne_top _ _ hBf
    have hMe : (M e : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
        fun z => Y z.1 * R.indicator (fun _ => (1 : ℝ)) z.2 := by
      filter_upwards [hM e, heq] with z h₁ h₂
      rw [h₁, h₂]
      by_cases hz : z.2.1 ≤ t
      · have hmem : z.2 ∈ R ↔ z.2 ∈ Ioc a b ×ˢ B := by
          simp [R, mem_prod, mem_Ioc, hz]
        rw [show g z = 1 from Set.indicator_of_mem (show z.2.1 ∈ Iic t from hz) _, one_mul]
        by_cases hm : z.2 ∈ R
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mp hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun hh => hm (hmem.mpr hh))]
      · have hn : z.2 ∉ R := fun h => hz (h.1.2.trans (min_le_right b t))
        simp [g, hz, Set.indicator_of_notMem hn]
    by_cases hlt : a < min b t
    · let V : D := ⟨M e, mem_walshDomain_of_ae_eq P 0 G (M e) a (min b t) ha B Y
        hR hRf hlt hYG hY hMe⟩
      have hnoise : Measurable[m] (W (indicatorConstLp 2 hR hRf (1 : ℝ))) := by
        have hband := Noise.indicatorConstLp_mem_timeBandL2
          (EReal.coe_lt_coe_iff.2 ht) hR hRf
          (fun q hq => ⟨EReal.coe_le_coe_iff.2 (ha.trans hq.1.1.le),
            EReal.coe_le_coe_iff.2 (hq.1.2.trans (min_le_right b t))⟩)
        exact (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ _ hband).mono
          (noiseSigma_le_noiseFiltration P W 0 t ht) le_rfl
      have hy : Measurable[m] Y := hYG.mono
        (noiseFiltration_mono P W 0 a t ha (hlt.le.trans (min_le_right b t))) le_rfl
      exact ⟨V, rfl, mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((hy.mul hnoise).stronglyMeasurable.aestronglyMeasurable.congr
          (hJ V a (min b t) ha B Y hR hRf hlt hYG hY hMe).symm)⟩
    · have hz : M e = 0 := by
        apply Lp.ext
        rw [show R = ∅ by simp [R, Ioc_eq_empty hlt]] at hMe
        exact (by simpa only [indicator_empty, mul_zero] using hMe :
          (M e : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun _ => 0).trans
            (Lp.coeFn_zero ℝ 2 (P.prod Q)).symm
      exact ⟨0, hz.symm, by simp⟩
  have hMD : D ≤ D.comap M.toLinearMap :=
    walshDomain_le_of_isClosed P 0 G _ ((isClosed_walshDomain P 0 G).preimage M.continuous)
      fun e he => by
        obtain ⟨V, hV, _⟩ := helem e he
        change M e ∈ D
        rw [← hV]
        exact V.2
  let cut : D →L[ℝ] D := (M.comp D.subtypeL).codRestrict D (fun V => hMD V.2)
  let L : D →L[ℝ] Lp ℝ 2 P := J.toContinuousLinearMap.comp cut
  have hclosed : IsClosed (S : Set (Lp ℝ 2 P)) :=
    isClosed_aestronglyMeasurable (noiseFiltration_le P W hW.1 0 t ht.le)
  have hLS : L X ∈ S := by
    apply (denseRange_inclusion_walshDomain P 0 G).induction_on
      (p := fun V => L V ∈ S) X (hclosed.preimage L.continuous)
    rintro ⟨e, he⟩
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨V, hV, hJV⟩ := helem e he
      have heq : cut ⟨e, walshElementarySet_subset_walshDomain P 0 G he⟩ = V :=
        Subtype.ext hV.symm
      change J (cut ⟨e, _⟩) ∈ S
      rwa [heq]
    | zero => exact (map_zero L).symm ▸ S.zero_mem
    | add e₁ e₂ he₁ he₂ ih₁ ih₂ =>
      exact (map_add L ⟨e₁, span_walshElementarySet_le_walshDomain P 0 G he₁⟩
        ⟨e₂, span_walshElementarySet_le_walshDomain P 0 G he₂⟩).symm ▸ S.add_mem ih₁ ih₂
    | smul c e he ih =>
      exact (map_smul L c ⟨e, span_walshElementarySet_le_walshDomain P 0 G he⟩).symm ▸
        S.smul_mem c ih
  have hcut : cut X = X := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hM (X : E), hX] with z hz hzs
    change (M (X : E)) z = (X : E) z
    rw [hz]
    by_cases hzt : z.2.1 ≤ t
    · simp [g, hzt]
    · simp [hzs (lt_of_not_ge hzt)]
  have hae : AEStronglyMeasurable[m] (J X : Ω → ℝ) P := by
    apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
    change J (cut X) ∈ S at hLS
    rwa [hcut] at hLS
  have hnull : nullSigmaAlgebra P ≤ m :=
    (nullSigmaAlgebra_le_noiseSigma P W _ _ (EReal.coe_lt_coe_iff.2 ht)).trans
      (noiseSigma_le_noiseFiltration P W 0 t ht)
  exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull hae.stronglyMeasurable_mk.measurable
    (Lp.stronglyMeasurable (J X)).measurable hae.ae_eq_mk

private theorem ae_continuousAt_killedWalshIntegrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : HalfLineSign)
    (U : halfLineDomain σ → Ω → ℝ) (p : halfLineInterior σ) :
    ∀ᵐ z ∂(P.prod Q),
      ContinuousAt (fun b => killedWalshIntegrand σ U b z) p := by
  let t := fun b : halfLineInterior σ => b.1.1.1
  let x := fun b : halfLineInterior σ => σ.1 * b.1.1.2
  have ht : Continuous t := by fun_prop
  have hx : Continuous x := by fun_prop
  -- Only the time hyperplane of the terminal point can change the cutoff locally.
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t p := by simp [ae_iff]
  have hne := (Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := (volume : Measure ℝ).prod (volume : Measure ℝ))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hae)
  filter_upwards [hne] with z hz
  by_cases hp : z.2.1 ∈ Ioo 0 (t p) ∧ 0 < σ.1 * z.2.2
  · let r : halfLineDomain σ :=
      ⟨z.2, hp.1.1.le, hp.2.le, fun e => hp.1.1.ne' (congrArg Prod.fst e)⟩
    have hh (c : ℝ) : ContinuousAt (fun b => (Real.sqrt (2 * Real.pi * (t b - z.2.1)))⁻¹ *
        Real.exp (-((x b + c) ^ 2) / (2 * (t b - z.2.1)))) p := by
      have hg : 0 < t p - z.2.1 := sub_pos.mpr hp.1.2
      refine (ContinuousAt.inv₀ (by fun_prop) ?_).mul (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
      · exact (Real.sqrt_pos.2 (by positivity)).ne'
      · positivity
    refine ((hh (-(σ.1 * z.2.2))).sub (hh (σ.1 * z.2.2))).mul_const (U r z.1) |>.congr ?_
    filter_upwards [(ht.tendsto p).eventually (Ioi_mem_nhds hp.1.2)] with b hb
    rw [killedWalshIntegrand, dite_eq_left ⟨⟨hp.1.1, hb⟩, hp.2⟩, GPlus_eq_reflection,
      ite_eq_left ⟨b.2.2.le, hp.2.le⟩, mul_one]
    have hgap : (b.1.1.1 - z.2.1) ∈ Ioi (0 : ℝ) := sub_pos.2 hb
    simp only [G, heat, x, t, Pi.sub_apply]
    rw [Set.indicator_of_mem hgap]
    simp only [mul_one, sub_eq_add_neg]
    rfl
  · apply ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
    by_cases hs : 0 < z.2.1 ∧ 0 < σ.1 * z.2.2
    · have hlt : t p < z.2.1 := lt_of_le_of_ne
        (le_of_not_gt (fun he => hp ⟨⟨hs.1, he⟩, hs.2⟩)) (Ne.symm hz)
      filter_upwards [(ht.tendsto p).eventually (Iio_mem_nhds hlt)] with b hb
      rw [killedWalshIntegrand, dite_eq_right (fun h => (show t b < z.2.1 from hb).not_gt h.1.2)]
    · exact .of_forall fun b => by
        change 0 = killedWalshIntegrand σ U b z
        rw [killedWalshIntegrand, dite_eq_right (fun h => hs ⟨h.1.1, h.2⟩)]

/-- The killed Walsh inputs of Dunlap–Sørensen `eq:secondmomentintegrals` form a
strongly measurable family in the Walsh domain. -/
theorem exists_stronglyMeasurable_killedWalshIntegrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineField P W σ U) (hmoment : HasHalfLineSecondMomentBound P σ θ U) :
    ∃ X : halfLineInterior σ → walshDomain P 0 (noiseFiltration P W 0),
      StronglyMeasurable X ∧ ∀ p,
        ((X p : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod Q] killedWalshIntegrand σ U p := by
  choose X hX using exists_walshDomain_killedWalshIntegrand P W σ θ U hU hmoment
  refine ⟨X, ?_, hX⟩
  let hf := memLp_killedWalshIntegrand P W σ θ U hU hmoment
  have he (p : halfLineInterior σ) : (hf p).toLp (killedWalshIntegrand σ U p) =
      (X p : Lp ℝ 2 (P.prod Q)) :=
    Lp.ext ((hf p).coeFn_toLp.trans (hX p).symm)
  exact (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp <|
    (funext he) ▸ stronglyMeasurable_toLp_of_continuousAt_ae (measurable_killedWalshIntegrand hU.1)
      hf (ae_continuousAt_killedWalshIntegrand P σ U)

/-- The Walsh isometry in Dunlap–Sørensen `eq:secondmomentintegrals` transfers
`killedWalshIntegrand_sq_integral_le` to the Picard stochastic convolution.
The spatial bound retains the time-dependent second-moment envelope. -/
theorem killedWalsh_readout_secondMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (σ : HalfLineSign) (θ T : ℝ) :
    ∃ K > (0 : ℝ), ∀ (U : halfLineDomain σ → Ω → ℝ),
      Measurable (fun q : Ω × halfLineDomain σ => U q.2 q.1) →
      ∀ b : ℝ → ℝ, Measurable b → (∃ C : ℝ, ∀ s ∈ Ioc 0 T, 0 ≤ b s ∧ b s ≤ C) →
      (∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        Integrable (fun ω => |U p.1 ω| ^ 2) P ∧
        (∫ ω, |U p.1 ω| ^ 2 ∂P) ≤ b p.1.1.1 * Real.exp (2 * σ.1 * θ * p.1.1.2)) →
      ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        ∀ X : walshDomain P 0 (noiseFiltration P W 0),
          ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ U p →
          IntegrableOn (fun s => b s / Real.sqrt (p.1.1.1 - s)) (Ioo 0 p.1.1.1) ∧
          Integrable (fun ω => |(J X) ω| ^ 2) P ∧
          (∫ ω, |(J X) ω| ^ 2 ∂P) ≤ K * Real.exp (2 * σ.1 * θ * p.1.1.2) *
            (∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s)) := by
  obtain ⟨K, hKpos, hK⟩ := killedWalshIntegrand_sq_integral_le P σ θ T
  refine ⟨K, hKpos, fun U hU b hb hB hC p hp X hX => ?_⟩
  obtain ⟨htime, _, hbound⟩ := hK U hU b hb hB hC p hp
  obtain ⟨hi, hiso⟩ := integral_sq_eq_norm_sq (J X)
  refine ⟨htime, by simpa only [sq_abs] using hi, ?_⟩
  simp only [sq_abs, hiso, J.norm_map]
  change ‖(X : Lp ℝ 2 (P.prod Q))‖ ^ 2 ≤ _
  rw [← (integral_sq_eq_norm_sq (X : Lp ℝ 2 (P.prod Q))).2,
    integral_congr_ae (hX.mono fun _ h => congrArg (· ^ 2) h)]
  exact hbound

private theorem exists_jointlyMeasurable_Lp {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Measure Ω) (Y : A → Lp ℝ 2 P) (hY : StronglyMeasurable Y) :
    ∃ V : A × Ω → ℝ, Measurable V ∧ ∀ a, (fun ω => V (a, ω)) =ᵐ[P] Y a := by
  borelize ↥(Lp ℝ 2 P)
  let E := Submodule.span ℝ (range Y)
  have : TopologicalSpace.SeparableSpace E := (hY.isSeparable_range.span (R := ℝ)).separableSpace
  let y : A → E := fun a => ⟨Y a, Submodule.subset_span (mem_range_self a)⟩
  have hy : Measurable y := hY.measurable.subtype_mk
  obtain ⟨r, hr, he⟩ := GaussianAnalysis.exists_jointly_measurable_representative P E.subtypeL
  exact ⟨fun z => r (y z.1, z.2), hr.measurable.comp
    ((hy.comp measurable_fst).prodMk measurable_snd), fun a => he (y a)⟩

/-- A strongly measurable family of killed Walsh integrands has jointly
measurable adapted readouts for the Picard step at interior points.
Use `GaussianAnalysis.exists_jointly_measurable_representative` on the
separable span of the readout range and apply
`measurable_walshIntegral_of_timeSupport` for adaptedness. This supplies the
measurability needed for the next application of `eq:secondmomentintegrals`. -/
theorem exists_jointlyMeasurable_killedWalshReadout {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (σ : HalfLineSign) (U : halfLineDomain σ → Ω → ℝ)
    (X : halfLineInterior σ → walshDomain P 0 (noiseFiltration P W 0))
    (hXm : StronglyMeasurable X)
    (hX : ∀ p, ((X p : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
      killedWalshIntegrand σ U p) :
    ∃ V : Ω × halfLineInterior σ → ℝ, Measurable V ∧
      ∀ p : halfLineInterior σ,
        Measurable[noiseFiltration P W 0 p.1.1.1 p.2.1.le] (fun ω => V (ω, p)) ∧
        (fun ω => V (ω, p)) =ᵐ[P] J (X p) := by
  obtain ⟨V, hV, hVe⟩ := exists_jointlyMeasurable_Lp P _
    (J.continuous.comp_stronglyMeasurable hXm)
  refine ⟨V ∘ Prod.swap, hV.comp measurable_swap, fun p => ⟨?_, hVe p⟩⟩
  have hJm := measurable_walshIntegral_of_timeSupport P W hW _ p.2.1 J hJ (X p) (by
    filter_upwards [hX p] with z hz ht
    rw [hz, killedWalshIntegrand, dite_eq_right (fun h => ht.not_gt h.1.2)])
  have hnull := (nullSigmaAlgebra_le_noiseSigma P W _ _ (EReal.coe_lt_coe_iff.2 p.2.1)).trans
    (noiseSigma_le_noiseFiltration P W 0 p.1.1.1 p.2.1)
  exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull hJm
    (hV.comp measurable_prodMk_left) (hVe p)

end PathLaws.KS

end
