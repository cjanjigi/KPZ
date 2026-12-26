module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionMeasurableAux
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology
open scoped ENNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

-- The adapted Walsh approximation follows the future-rectangle argument in
-- HalfLineMildSolutionExistsAux2, using section representatives after Fubini.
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
for the isometry in Dunlap–Sørensen `eq:secondmomentintegrals`. The overlap with
the existence provider’s future-rectangle proof has a review waiver pending
shared-module cleanup. The sectionwise a.e. hypothesis is used after Fubini. -/
private theorem exists_walshDomain_of_ae_adapted {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : (s : ℝ) → 0 ≤ s → MeasurableSpace Ω)
    (f : Ω × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hfi : MemLp f 2 (P.prod Q))
    (hG : ∀ᵐ q ∂Q, ∀ (hq : 0 ≤ q.1), ∃ Y : Ω → ℝ,
      Measurable[G q.1 hq] Y ∧ (fun ω => f (ω, q)) =ᵐ[P] Y)
    (hzero : ∀ᵐ q ∂Q, q.1 < 0 → (fun ω => f (ω, q)) =ᵐ[P] 0) :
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
      filter_upwards [hFsections, hG, hzero] with q hq hqG hqzero
      have hFq : MemLp (fun ω => f (ω, q)) 2 P :=
        (memLp_two_iff_integrable_sq (hf.comp measurable_prodMk_right).aestronglyMeasurable).mpr hq
      by_cases hq0 : 0 ≤ q.1
      · obtain ⟨Y, hY, heq⟩ := hqG hq0
        have hY2 : MemLp Y 2 P := MemLp.ae_eq heq hFq
        have hAq (d : ℝ × ℝ) : A d q = ∫ ω, Y ω * Z (ω, q + d) ∂P :=
          integral_congr_ae (heq.mul (EventuallyEq.rfl (f := fun ω => Z (ω, q + d))))
        simp only [hAq]
        exact integral_pair_future_square_eq_zero P G Z hZ q hq0 Y hY hY2 hδ
      · have hAq (d : ℝ × ℝ) : A d q = 0 := by
          have heq := (hqzero (lt_of_not_ge hq0)).mul
            (EventuallyEq.rfl (f := fun ω => Z (ω, q + d)))
          simpa only [A, Pi.mul_apply, Pi.zero_apply, zero_mul, integral_zero] using
            integral_congr_ae heq
        simp only [hAq, integral_zero, Pi.zero_apply]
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

-- The everywhere adapted case uses the same approximation as the Fubini sections.
/-- In the Picard argument for Dunlap–Sørensen `cor:phipmmeasurable`, the
positive-time, adapted integrands have representatives for the Walsh
isometry in `eq:secondmomentintegrals`. -/
theorem exists_picardWalshDomain_of_adapted {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : (s : ℝ) → 0 ≤ s → MeasurableSpace Ω)
    (f : Ω × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hfi : MemLp f 2 (P.prod Q))
    (hG : ∀ (q : ℝ × ℝ) (hq : 0 ≤ q.1), Measurable[G q.1 hq] (fun ω => f (ω, q)))
    (hzero : ∀ (q : ℝ × ℝ), q.1 < 0 → ∀ ω, f (ω, q) = 0) :
    ∃ X : walshDomain P 0 G, ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod Q] f :=
  exists_walshDomain_of_ae_adapted P G f hf hfi
    (.of_forall fun q hq => ⟨_, hG q hq, EventuallyEq.rfl⟩)
    (.of_forall fun q hq => .of_forall (hzero q hq))

/-- The killed integrand in Dunlap–Sørensen `eq:stochtermconverges` lies in
the intersection Walsh domain when the field is adapted to time and measurable
for the augmented signed-quadrant noise. The ambient Walsh representative
supplies square integrability, and Fubini recovers adapted section representatives. -/
theorem exists_killedWalsh_intersection_domain
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign)
    (F : halfLineDomain σ → Ω → ℝ) (hF : IsHalfLineField P W σ F)
    (hFσ : ∀ q, Measurable[halfLineNoiseSigma P W σ] (F q))
    (p : halfLineInterior σ)
    (X : walshDomain P 0 (noiseFiltration P W 0))
    (hX : ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod Q] killedWalshIntegrand σ F p) :
    ∃ Y : walshDomain P 0 (fun s hs => noiseFiltration P W 0 s hs ⊓ halfLineNoiseSigma P W σ),
      ((Y : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod Q] killedWalshIntegrand σ F p := by
  -- Change the order of the product factors to obtain the section representatives.
  have hswap := Measure.measurePreserving_swap (μ := Q) (ν := P)
  have hsections : ∀ᵐ q ∂Q, ∀ᵐ ω ∂P,
      (X : Lp ℝ 2 (P.prod Q)) (ω, q) = killedWalshIntegrand σ F p (ω, q) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hX)
  -- Approximate the original L² class using sections measurable at the smaller filtration.
  obtain ⟨Y, hY⟩ := exists_walshDomain_of_ae_adapted P
    (fun s hs => noiseFiltration P W 0 s hs ⊓ halfLineNoiseSigma P W σ) _
    (Lp.stronglyMeasurable (X : Lp ℝ 2 (P.prod Q))).measurable (Lp.memLp _)
    (hsections.mono fun q hq hq0 =>
      ⟨fun ω => killedWalshIntegrand σ F p (ω, q),
        killedWalshIntegrand_measurable_intersection_section P W σ F hF hFσ p q hq0, hq⟩)
    (hsections.mono fun q hq hq0 => hq.mono fun ω hω => hω.trans (by
      rw [killedWalshIntegrand, dite_eq_right (fun h => hq0.not_gt h.1.1)]
      rfl))
  exact ⟨Y, hY.trans hX⟩

/-- For the well-posedness argument of Dunlap–Sørensen `cor:phipmmeasurable`,
each iterate of the killed convolution and the coordinatewise limsup have
raw-noise representatives. The recursion uses the killed integrand from
`eq:stochtermconverges` and one Walsh operator throughout. -/
theorem halfLinePicard_raw_coordinate_versions
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (U : ℕ → halfLineDomain σ → Ω → ℝ)
    (hU : ∀ n, IsHalfLineField P W σ (U n) ∧ HasHalfLineTraces σ θ (U n))
    (hseed : ∀ (p : halfLineInterior σ) (ω : Ω),
      IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
        U 0 p.1 ω = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y)
    (hrec : ∀ (n : ℕ) (p : halfLineInterior σ),
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
          killedWalshIntegrand σ (U n) p ∧
        U (n + 1) p.1 =ᵐ[P] fun ω => U 0 p.1 ω + J X ω) :
    (∀ n p, ∃ f : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] f ∧ U n p =ᵐ[P] f) ∧
      ∀ p, ∃ f : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] f ∧
        (fun ω => limsup (fun n => U n p ω) atTop) =ᵐ[P] f := by
  have hσ := halfLineNoiseSigma_eq_raw_sup_null P W hW σ
  -- The initial term and both traces are deterministic.
  have hseedRaw (p : halfLineInterior σ) : Measurable[halfLineRawNoiseSigma W σ] (U 0 p.1) := by
    have heq : U 0 p.1 = fun _ => ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y :=
      funext fun ω => (hseed p ω).2
    rw [heq]
    exact measurable_const
  have htraceRaw (n : ℕ) (p : halfLineDomain σ)
      (hp : ¬ (0 < p.1.1 ∧ 0 < σ.1 * p.1.2)) :
      Measurable[halfLineRawNoiseSigma W σ] (U n p) := by
    by_cases ht : p.1.1 = 0
    · rw [show U n p = fun _ => Real.exp (σ.1 * θ * p.1.2) from
        funext fun ω => ((hU n).2 p ω).1 ht]
      exact measurable_const
    · have hx : σ.1 * p.1.2 = 0 :=
        le_antisymm (not_lt.mp fun h => hp ⟨p.2.1.lt_of_ne' ht, h⟩) p.2.2.1
      have hx0 : p.1.2 = 0 := (mul_eq_zero.mp hx).resolve_left (by
        rcases σ.2 with h | h <;> rw [h] <;> norm_num)
      rw [show U n p = fun _ => 0 from funext fun ω => ((hU n).2 p ω).2 hx0]
      exact measurable_const
  have hRaw : ∀ n p, ∃ f : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] f ∧
      U n p =ᵐ[P] f := by
    intro n
    induction n with
    | zero =>
        intro p
        by_cases hp : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
        · exact ⟨U 0 p, hseedRaw ⟨p, hp⟩, EventuallyEq.rfl⟩
        · exact ⟨U 0 p, htraceRaw 0 p hp, EventuallyEq.rfl⟩
    | succ n ih =>
        intro p
        by_cases hp : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
        · -- Augmentation makes the actual iterate measurable at every coordinate.
          have hAug (q : halfLineDomain σ) : Measurable[halfLineNoiseSigma P W σ] (U n q) := by
            obtain ⟨f, hf, heq⟩ := ih q
            rw [hσ]
            exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P le_sup_right
              (hf.mono le_sup_left le_rfl) ((hU n).1.1.comp measurable_prodMk_right) heq
          -- Construct the intersection-domain witness for the next Walsh integrand.
          let r : halfLineInterior σ := ⟨p, hp⟩
          obtain ⟨X, hX, hnext⟩ := hrec n r
          obtain ⟨Y, hY⟩ := exists_killedWalsh_intersection_domain P W σ (U n) (hU n).1
            hAug r X hX
          obtain ⟨g, hg, hJg⟩ := exists_raw_killedWalsh_readout P W hW σ (U n) r J hJ X Y hX hY
          exact ⟨fun ω => U 0 p ω + g ω, (hseedRaw r).add hg,
            hnext.trans (EventuallyEq.rfl.add hJg)⟩
        · exact ⟨U (n + 1) p, htraceRaw (n + 1) p hp, EventuallyEq.rfl⟩
  -- The raw versions agree with the iterates simultaneously at each fixed coordinate.
  refine ⟨hRaw, fun p => ?_⟩
  choose f hf heq using fun n => hRaw n p
  refine ⟨fun ω => limsup (fun n => f n ω) atTop, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := halfLineRawNoiseSigma W σ
    exact Measurable.limsup hf
  · filter_upwards [ae_all_iff.mpr heq] with ω hω
    simp only [hω]

end PathLaws.KS

end
