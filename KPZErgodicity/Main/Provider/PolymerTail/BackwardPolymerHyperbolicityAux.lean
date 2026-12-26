module

public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastDiameter
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerConditionalLaw
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastFilter
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerTailEvent
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerTailPullback
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw
import ExtremeDecomposition.Provider.ReverseMartingale.TendstoELpNormCondExpOfAntitone
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import PathLaws.Measure.CommonKernelVariation
import PathLaws.Measure.ProbabilityVariation
import GreensCDRP.Polymer.OneSidedConditioning
import PathLaws.Measure.FiniteEvaluationExt
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerBoundaryMeasure

/-! Restriction and conditioning of the backward path laws in `thm:hyp`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Restricting a continuous path to the earlier half-line is measurable (`hyp59`). -/
theorem measurable_backwardPolymerPast {r t : ℝ} (hrt : r ≤ t) :
    Measurable (backwardPolymerPast r t hrt) := by
  let : LocallyCompactSpace (Set.Iic r) := isClosed_Iic.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval (⟨u.1, u.2.trans hrt⟩ : Set.Iic t)

/-- Two successive restrictions give the restriction to the earlier cut (`hyp59`). -/
theorem backwardPolymerPast_comp {a r t : ℝ} (har : a ≤ r) (hrt : r ≤ t) :
    backwardPolymerPast a r har ∘ backwardPolymerPast r t hrt =
      backwardPolymerPast a t (har.trans hrt) := rfl

/-- On a half-line the past fields increase with the cut (`hyp.ii`). -/
private theorem backwardPolymerPastSigma_mono {a r t : ℝ} (har : a ≤ r) (hrt : r ≤ t) :
    backwardPolymerPastSigma a t (har.trans hrt) ≤ backwardPolymerPastSigma r t hrt := by
  rw [backwardPolymerPastSigma, backwardPolymerPastSigma, ← backwardPolymerPast_comp har hrt,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_backwardPolymerPast har).comap_le

/-- A cofinal sequence of cuts gives the same tail field as all negative cuts (`hyp.ii`). -/
private theorem backwardPolymerTailSigma_eq_iInf (t : ℝ) :
    backwardPolymerTailSigma t =
      ⨅ n : ℕ, backwardPolymerPastSigma (min t 0 - ((n : ℝ) + 1)) t
        (by linarith [min_le_left t 0, Nat.cast_nonneg (α := ℝ) n]) := by
  let a : ℕ → ℝ := fun n => min t 0 - ((n : ℝ) + 1)
  have hat (n : ℕ) : a n ≤ t := by dsimp [a]; linarith [min_le_left t 0, Nat.cast_nonneg (α := ℝ) n]
  have ha0 (n : ℕ) : a n < 0 := by dsimp [a]; linarith [min_le_right t 0, Nat.cast_nonneg (α := ℝ) n]
  change backwardPolymerTailSigma t = ⨅ n, backwardPolymerPastSigma (a n) t (hat n)
  unfold backwardPolymerTailSigma
  apply le_antisymm
  · exact le_iInf fun n => iInf_le_of_le (a n) (iInf_le_of_le (hat n) (iInf_le _ (ha0 n)))
  · refine le_iInf fun r => le_iInf fun hrt => le_iInf fun _ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (min t 0 - r)
    have har : a n ≤ r := by dsimp [a]; linarith
    exact (iInf_le _ n).trans (backwardPolymerPastSigma_mono har hrt)

/-- The absolute difference on a measurable event is bounded by the signed
variation of the laws, as used in `hyp.ii` and `lm:var-dist`. -/
theorem abs_measureReal_sub_le_variationNorm {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) {A : Set Ω} (hA : MeasurableSet A) :
    |(P : Measure Ω).real A - (Q : Measure Ω).real A| ≤ AppendixC.variationNorm P Q := by
  let s := (P : Measure Ω).toSignedMeasure - (Q : Measure Ω).toSignedMeasure
  have h := (s.enorm_measure_le_variation A).trans (measure_mono (subset_univ A))
  rw [← SignedMeasure.totalVariation_eq_variation] at h
  simpa only [AppendixC.variationNorm, s, Measure.toSignedMeasure_sub_apply hA,
    Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono (measure_ne_top s.totalVariation univ) h

/-- Contraction under a common kernel in the variation convention of `hyp59`. -/
theorem variationNorm_le_of_common_kernel {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (K : Kernel Ω Ω') [IsMarkovKernel K] (P Q : ProbabilityMeasure Ω)
    (P' Q' : ProbabilityMeasure Ω') (hP : (P' : Measure Ω') = K ∘ₘ (P : Measure Ω))
    (hQ : (Q' : Measure Ω') = K ∘ₘ (Q : Measure Ω)) :
    AppendixC.variationNorm P' Q' ≤ AppendixC.variationNorm P Q := by
  simp only [AppendixC.variationNorm, Measure.toSignedMeasure_congr hP, Measure.toSignedMeasure_congr hQ]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (PathLaws.totalVariation_comp_sub_le K _ _)

/-- The triangle inequality comparing two terminal laws through one reference
law, as in the KE52 repair to `hyp67`. -/
theorem variationNorm_le_add {Ω : Type*} [MeasurableSpace Ω]
    (P Q R : ProbabilityMeasure Ω) :
    AppendixC.variationNorm P R ≤ AppendixC.variationNorm P Q + AppendixC.variationNorm R Q := by
  let p := (P : Measure Ω).toSignedMeasure
  let q := (Q : Measure Ω).toSignedMeasure
  let r := (R : Measure Ω).toSignedMeasure
  simp only [AppendixC.variationNorm, SignedMeasure.totalVariation_eq_variation]
  change ((p - r).variation univ).toReal ≤
    ((p - q).variation univ).toReal + ((r - q).variation univ).toReal
  have hpq : (p - q).variation univ ≠ ∞ := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_ne_top _ _
  have hrq : (r - q).variation univ ≠ ∞ := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_ne_top _ _
  rw [← ENNReal.toReal_add hpq hrq]
  have hsum : (p - q) - (r - q) = p - r := by abel
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpq, hrq⟩)
    (by simpa only [hsum, Measure.add_apply] using
      VectorMeasure.variation_sub_le (μ := p - q) (ν := r - q) univ)

/-- An event in the remote past is an event on any earlier negative cut
pulled back by the half-line restriction (`hyp.ii`). -/
theorem exists_past_preimage_of_tail {r t : ℝ} (hrt : r ≤ t) (hr : r < 0)
    (A : BackwardPolymerTailEvent t) :
    ∃ D : Set (BackwardPolymerPath r), MeasurableSet D ∧
      A.1 = backwardPolymerPast r t hrt ⁻¹' D := by
  have hle : backwardPolymerTailSigma t ≤ backwardPolymerPastSigma r t hrt :=
    iInf_le_of_le r (iInf_le_of_le hrt (iInf_le _ hr))
  obtain ⟨D, hD, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hle _ A.2)
  exact ⟨D, hD, hEq.symm⟩

/-- Finite-window restriction on backward paths is measurable (`sem-pol.a`). -/
private theorem measurable_backwardPolymerWindow {a t : ℝ} :
    Measurable (backwardPolymerWindow a t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval (⟨u.1, u.2.2⟩ : Set.Iic t)

private theorem exists_window_of_grid {r : ℝ} {n : ℕ} (τ : Fin n → Set.Iic r) :
    ∃ a : ℝ, a < r ∧ ∀ i, a ≤ (τ i).1 := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => (τ i).1)).bddBelow
  exact ⟨min b (r - 1), (min_le_right _ _).trans_lt (by linarith), fun i =>
    (min_le_left _ _).trans (hb (Set.mem_range_self i))⟩

private theorem restrictWindow_past {a r t : ℝ} (hrt : r ≤ t)
    (X : BackwardPolymerPath t) :
    GreensCDRP.restrictPath le_rfl hrt (backwardPolymerWindow a t X) =
      backwardPolymerWindow a r (backwardPolymerPast r t hrt X) := rfl

private theorem measurable_future_restriction {a r t : ℝ} (har : a ≤ r) (hrt : r ≤ t) :
    @Measurable (GreensCDRP.Path a t) (GreensCDRP.Path r t)
      (⨆ v : {v : Set.Icc a t // (⟨r, har, hrt⟩ : Set.Icc a t) ≤ v},
        (borel ℝ).comap (fun X : GreensCDRP.Path a t => X v.1))
      inferInstance (GreensCDRP.restrictPath har le_rfl) := by
  let : MeasurableSpace (GreensCDRP.Path a t) :=
    ⨆ v : {v : Set.Icc a t // (⟨r, har, hrt⟩ : Set.Icc a t) ≤ v},
      (borel ℝ).comap (fun X : GreensCDRP.Path a t => X v.1)
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  let v : {v : Set.Icc a t // (⟨r, har, hrt⟩ : Set.Icc a t) ≤ v} :=
    ⟨⟨u.1, har.trans u.2.1, u.2.2⟩, u.2.1⟩
  exact Measurable.of_comap_le (le_iSup
    (fun v : {v : Set.Icc a t // (⟨r, har, hrt⟩ : Set.Icc a t) ≤ v} =>
      (borel ℝ).comap (fun X : GreensCDRP.Path a t => X v.1)) v)

private theorem measurable_halfLine_law {r : ℝ} (R : ℝ → BackwardPolymerLaw r)
    (hR : ∀ a : ℝ, a < r → Measurable (fun w => (backwardPolymerWindowLaw a r (R w)).toMeasure)) :
    Measurable (fun w => (R w).toMeasure) := by
  let : LocallyCompactSpace (Set.Iic r) := isClosed_Iic.locallyCompactSpace
  let e := fun (u : Set.Iic r) (X : BackwardPolymerPath r) => X u
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (ContinuousMap.borel_eq_iSup_comap_eval.trans (GreensCDRP.iSup_comap_eq_generateFrom_finEval e))
    (GreensCDRP.isPiSystem_finEval_preimages e)
  rintro A ⟨n, τ, D, hD, rfl⟩
  obtain ⟨a, ha, hτ⟩ := exists_window_of_grid τ
  let F : Set (GreensCDRP.Path a r) := (fun X => fun i => X ⟨(τ i).1, hτ i, (τ i).2⟩) ⁻¹' D
  have hF : MeasurableSet F := hD.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hc := (Measure.measurable_coe hF).comp (hR a ha)
  convert hc using 1
  funext w
  change _ = (backwardPolymerWindowLaw a r (R w)).toMeasure F
  rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_backwardPolymerWindow hF]
  rfl

/-- The common past kernel in `hyp59` and `hyp.ii` is the backward law rooted
at the cut. The finite-window identity in
`GreensCDRP.m2mPolymer_condExp_prefix_ae` applies on each window with the same
left boundary measure and determines the whole-half-line identity. -/
theorem backwardPolymer_past_kernel_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (b : SignedCocycle) (lam : ℝ) (Q : BackwardPolymerFamily),
      (∀ (a t y : ℝ) (hat : a < t),
        is_icm_dirac_polymer (Z ω) a t hat (backwardPolymerBoundaryMeasure b lam .minus a) y
          (backwardPolymerWindowLaw a t (Q t y))) →
      ∀ r : ℝ, ∃ K : Kernel ℝ (BackwardPolymerPath r), IsMarkovKernel K ∧
        (∀ w, K w = (Q r w).toMeasure) ∧
        ∀ (t y : ℝ) (hrt : r < t) (D : Set (GreensCDRP.Path r t)), MeasurableSet D →
          let μ := (Q t y).toMeasure.restrict (backwardPolymerWindow r t ⁻¹' D)
          μ.map (backwardPolymerPast r t hrt.le) =
            K ∘ₘ μ.map (fun X => X ⟨r, hrt.le⟩) := by
  filter_upwards [GreensCDRP.measurable_m2mPolymer_one_sided_laws_ae Ω P W hW Z hZ,
    GreensCDRP.m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ] with ω hmeas hprefix
  intro b lam Q hwindow r
  have hK : Measurable (fun w => (Q r w).toMeasure) := by
    apply measurable_halfLine_law
    intro a har
    let f : ↥GreensCDRP.icm := ⟨backwardPolymerBoundaryMeasure b lam .minus a,
      (hwindow a r 0 har).1⟩
    exact (hmeas 1 a r (r + 1) har (lt_add_one r) f f).1
      (fun w => backwardPolymerWindowLaw a r (Q r w)) (fun w => (hwindow a r w har).2)
  let K : Kernel ℝ (BackwardPolymerPath r) := ⟨fun w => (Q r w).toMeasure, hK⟩
  let : IsMarkovKernel K := ⟨fun w => by change IsProbabilityMeasure (Q r w).toMeasure; infer_instance⟩
  refine ⟨K, inferInstance, fun _ => rfl, ?_⟩
  intro t y hrt D hD
  dsimp only
  let future := backwardPolymerWindow r t ⁻¹' D
  let μ := (Q t y).toMeasure.restrict future
  let cut : BackwardPolymerPath t → ℝ := fun X => X ⟨r, hrt.le⟩
  have hcut : Measurable cut := ContinuousMap.measurable_eval _
  let : LocallyCompactSpace (Set.Iic r) := isClosed_Iic.locallyCompactSpace
  let e := fun (u : Set.Iic r) (X : BackwardPolymerPath r) => X u
  -- A finite past grid fits in one left window, and these grids determine the past law.
  apply ext_of_generate_finite _
    (ContinuousMap.borel_eq_iSup_comap_eval.trans (GreensCDRP.iSup_comap_eq_generateFrom_finEval e))
    (GreensCDRP.isPiSystem_finEval_preimages e)
  · rintro A ⟨n, τ, B, hB, rfl⟩
    obtain ⟨a, har, haτ⟩ := exists_window_of_grid τ
    let A : Set (BackwardPolymerPath r) := (fun X => fun i => X (τ i)) ⁻¹' B
    let F : Set (GreensCDRP.Path a r) := (fun X => fun i => X ⟨(τ i).1, haτ i, (τ i).2⟩) ⁻¹' B
    have hA : MeasurableSet A := hB.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    have hF : MeasurableSet F := hB.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    let M := backwardPolymerWindowLaw a t (Q t y)
    let R := fun w => backwardPolymerWindowLaw a r (Q r w)
    let f : ↥GreensCDRP.icm := ⟨backwardPolymerBoundaryMeasure b lam .minus a,
      (hwindow a r 0 har).1⟩
    have hdirac : Measure.dirac y ∈ GreensCDRP.icm := by
      refine ⟨Measure.dirac_ne_zero, fun c _ => ?_⟩
      rw [lintegral_dirac]
      exact ENNReal.ofReal_lt_top
    let G := GreensCDRP.restrictPath har.le le_rfl ⁻¹' D
    have hG := hD.preimage (measurable_future_restriction har.le hrt.le)
    have hspace : (⨆ v : {v : Set.Icc a t // (⟨r, har.le, hrt.le⟩ : Set.Icc a t) ≤ v},
        (borel ℝ).comap (fun X : GreensCDRP.Path a t => X v.1)) ≤
        (inferInstance : MeasurableSpace (GreensCDRP.Path a t)) :=
      iSup_le fun _ => (ContinuousMap.measurable_eval _).comap_le
    let test : GreensCDRP.Path a r → ℝ := F.indicator (fun _ => 1)
    obtain ⟨hi, _, _, _, hce⟩ :=
      hprefix 1 a r t har hrt f ⟨Measure.dirac y, hdirac⟩ M
        (hwindow a t y (har.trans hrt)).2 R (fun w => (hwindow a r w har).2)
        test (measurable_const.indicator hF) ⟨1, fun X => by by_cases h : X ∈ F <;> simp [test, h]⟩
    dsimp only at hi hce
    -- Integrate the finite-window conditional identity over the future event.
    have hcond := (setIntegral_condExp hspace hi hG).symm.trans (setIntegral_congr_ae
      (hspace _ hG) (hce.mono fun _ h _ => h))
    have hpred (X : GreensCDRP.Path a t) :
        GreensCDRP.pathExpectation (R (X ⟨r, har.le, hrt.le⟩)) test =
          ((Q r (X ⟨r, har.le, hrt.le⟩)).toMeasure A).toReal := by
      have hI : GreensCDRP.pathExpectation (R (X ⟨r, har.le, hrt.le⟩)) test =
          (R (X ⟨r, har.le, hrt.le⟩)).toMeasure.real F := integral_indicator_one hF
      rw [hI]
      unfold R
      rw [measureReal_def, backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_backwardPolymerWindow) hF]
      rfl
    simp_rw [hpred] at hcond
    have hm : Measurable (backwardPolymerWindow a t) :=
      measurable_backwardPolymerWindow
    have hG' : MeasurableSet G := hspace _ hG
    have hM : M.toMeasure.restrict G = μ.map (backwardPolymerWindow a t) := by
      have hh := Measure.restrict_map (μ := (Q t y).toMeasure) hm hG'
      change ((Q t y).toMeasure.map _).restrict G = _
      rw [hh]
      rfl
    rw [hM] at hcond
    rw [integral_map hm.aemeasurable, integral_map hm.aemeasurable] at hcond
    · change ∫ X, test (GreensCDRP.restrictPath le_rfl hrt.le
          (backwardPolymerWindow a t X)) ∂μ =
          ∫ X, ((Q r (cut X)).toMeasure A).toReal ∂μ at hcond
      simp_rw [restrictWindow_past hrt.le] at hcond
      have htest : (fun X : BackwardPolymerPath t => test (backwardPolymerWindow a r
          (backwardPolymerPast r t hrt.le X))) =
          (backwardPolymerPast r t hrt.le ⁻¹' A).indicator (fun _ => 1) := rfl
      rw [htest] at hcond
      have hI : (∫ X, (backwardPolymerPast r t hrt.le ⁻¹' A).indicator (fun _ => (1 : ℝ)) X ∂μ) =
          (μ (backwardPolymerPast r t hrt.le ⁻¹' A)).toReal :=
        integral_indicator_one (hA.preimage (measurable_backwardPolymerPast hrt.le))
      rw [hI] at hcond
      change μ.map (backwardPolymerPast r t hrt.le) A = (K ∘ₘ μ.map cut) A
      rw [Measure.map_apply (measurable_backwardPolymerPast hrt.le) hA,
        Measure.bind_apply hA K.aemeasurable, lintegral_map (K.measurable_coe hA) hcut]
      have hfin : (∫⁻ X, K (cut X) A ∂μ) ≠ ∞ := by
        apply ne_of_lt ((lintegral_mono fun X =>
          (prob_le_one (μ := K (cut X)) : K (cut X) A ≤ 1)).trans_lt _)
        simp
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).mp
      exact hcond.trans (integral_toReal ((K.measurable_coe hA).comp hcut).aemeasurable
        (ae_of_all _ fun X => lt_of_le_of_lt (prob_le_one (μ := K (cut X)))
          ENNReal.one_lt_top))
    · exact (((Measure.measurable_coe hA).comp hK).ennreal_toReal.comp
        (ContinuousMap.measurable_eval _)).aestronglyMeasurable
    · exact ((measurable_const.indicator hF).comp
        (GreensCDRP.measurable_restrictPath le_rfl hrt.le)).aestronglyMeasurable
  · change (μ.map (backwardPolymerPast r t hrt.le)) univ = (K ∘ₘ μ.map cut) univ
    rw [Measure.comp_apply_univ, Measure.map_apply hcut MeasurableSet.univ,
      Measure.map_apply (measurable_backwardPolymerPast hrt.le) MeasurableSet.univ,
      preimage_univ, preimage_univ]

/-- A remote-tail event can be read on the remote tail of any earlier negative
cut, with the same pullback event on the original path space (`hyp.ii`). -/
private theorem exists_tail_preimage_of_tail {r t : ℝ} (hrt : r ≤ t) (hr : r < 0)
    (A : BackwardPolymerTailEvent t) :
    ∃ D : BackwardPolymerTailEvent r, A.1 = backwardPolymerTailPullback r t hrt D := by
  obtain ⟨D, _, hD⟩ := exists_past_preimage_of_tail hrt hr A
  let extend (X : BackwardPolymerPath r) : BackwardPolymerPath t :=
    X.comp ⟨fun u => ⟨min r u.1, min_le_left _ _⟩,
      (continuous_const.min continuous_subtype_val).subtype_mk _⟩
  have hext (a : ℝ) (har : a ≤ r) (X : BackwardPolymerPath r) :
      backwardPolymerPast a t (har.trans hrt) (extend X) = backwardPolymerPast a r har X := by
    ext u
    exact congrArg X (Subtype.ext (min_eq_right (u.2.trans har)))
  have hid (X : BackwardPolymerPath r) : backwardPolymerPast r t hrt (extend X) = X :=
    hext r le_rfl X
  refine ⟨⟨D, ?_⟩, hD⟩
  unfold backwardPolymerTailSigma
  simp only [MeasurableSpace.measurableSet_iInf]
  intro a har ha
  obtain ⟨E, hE, hAE⟩ := exists_past_preimage_of_tail (har.trans hrt) ha A
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨E, hE, ?_⟩
  ext X
  have h := Set.ext_iff.mp (hAE.symm.trans hD) (extend X)
  simp only [mem_preimage, hid] at h
  rw [hext a har X] at h
  exact h

private theorem measurable_tail_event {t : ℝ} (A : BackwardPolymerTailEvent t) :
    MeasurableSet A.1 := by
  obtain ⟨D, hD, hA⟩ := exists_past_preimage_of_tail (min_le_left t (-1))
    ((min_le_right t (-1)).trans_lt (by norm_num)) A
  exact hA ▸ hD.preimage (measurable_backwardPolymerPast (min_le_left t (-1)))

/-- Equality of backward laws on the remote tail and the common past kernel
give tail triviality. The increasing window fields recover the tail event by
Lévy's upward theorem, as in the proof of `hyp.ii`. -/
theorem backwardPolymer_tail_trivial_of_kernel (Q : BackwardPolymerFamily)
    (hkernel : ∀ r : ℝ, ∃ K : Kernel ℝ (BackwardPolymerPath r), IsMarkovKernel K ∧
      (∀ w, K w = (Q r w).toMeasure) ∧
      ∀ (t y : ℝ) (hrt : r < t) (D : Set (GreensCDRP.Path r t)), MeasurableSet D →
        let μ := (Q t y).toMeasure.restrict (backwardPolymerWindow r t ⁻¹' D)
        μ.map (backwardPolymerPast r t hrt.le) = K ∘ₘ μ.map (fun X => X ⟨r, hrt.le⟩))
    (hequal : ∀ (r s x t y : ℝ) (hrs : r ≤ s) (hrt : r ≤ t) (A : BackwardPolymerTailEvent r),
      (Q s x).toMeasure (backwardPolymerTailPullback r s hrs A) =
        (Q t y).toMeasure (backwardPolymerTailPullback r t hrt A))
    (t y : ℝ) (A : BackwardPolymerTailEvent t) :
    (Q t y).toMeasure A.1 = 0 ∨ (Q t y).toMeasure A.1 = 1 := by
  let μ := (Q t y).toMeasure
  let a : ℕ → ℝ := fun n => min t 0 - ((n : ℝ) + 1)
  have hat (n : ℕ) : a n < t := by dsimp [a]; linarith [min_le_left t 0, Nat.cast_nonneg (α := ℝ) n]
  have ha0 (n : ℕ) : a n < 0 := by dsimp [a]; linarith [min_le_right t 0, Nat.cast_nonneg (α := ℝ) n]
  have ha : Antitone a := fun m n h => by dsimp [a]; gcongr
  let m := fun n => MeasurableSpace.comap (backwardPolymerWindow (a n) t) (borel (GreensCDRP.Path (a n) t))
  have hm (n : ℕ) : m n ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) :=
    measurable_backwardPolymerWindow.comap_le
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) :=
    ⟨m, fun i j hij => by
      change (borel (GreensCDRP.Path (a i) t)).comap _ ≤ (borel (GreensCDRP.Path (a j) t)).comap _
      rw [← show GreensCDRP.restrictPath (ha hij) le_rfl ∘ backwardPolymerWindow (a j) t =
          backwardPolymerWindow (a i) t from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (GreensCDRP.measurable_restrictPath (ha hij) le_rfl).comap_le,
      hm⟩
  have hsup : (⨆ n, ℱ n) = (inferInstance : MeasurableSpace (BackwardPolymerPath t)) := by
    let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
    apply le_antisymm (iSup_le hm)
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun u => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (min t 0 - u.1)
    have hnu : a n ≤ u.1 := by dsimp [a]; linarith
    exact (show @Measurable _ _ (m n) (borel ℝ) (fun X => X u) from
      ((ContinuousMap.measurable_eval (⟨u.1,hnu,u.2⟩ : Set.Icc (a n) t)).comp
        (comap_measurable _))).comap_le.trans (le_iSup (fun n => ℱ n) n)
  have hA := measurable_tail_event A
  let Y := A.1.indicator (fun _ => (1 : ℝ))
  let c := μ.real A.1
  have hY : Integrable Y μ := (integrable_const 1).indicator hA
  -- Every conditional expectation on a finite window takes the common tail value.
  have hce (n : ℕ) : μ[Y | ℱ n] =ᵐ[μ] fun _ => c := by
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (hm n) hY
      (fun _ _ _ => (integrable_const c).integrableOn) ?_ aestronglyMeasurable_const
    intro D hD _
    obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
    obtain ⟨T, hT⟩ := exists_tail_preimage_of_tail (hat n).le (ha0 n) A
    obtain ⟨K, hK, hKlaw, hk⟩ := hkernel (a n)
    let : IsMarkovKernel K := hK
    have hTm := measurable_tail_event T
    let μE := μ.restrict (backwardPolymerWindow (a n) t ⁻¹' E)
    have hcut : Measurable (fun X : BackwardPolymerPath t => X ⟨a n, (hat n).le⟩) :=
      ContinuousMap.measurable_eval _
    have hKc (w : ℝ) : K w T.1 = μ A.1 := by
      rw [hKlaw w, hT]
      exact hequal (a n) (a n) w t y le_rfl (hat n).le T
    have hp : μE A.1 = μ A.1 * μE univ := by
      have h := congrArg (fun ν : Measure (BackwardPolymerPath (a n)) => ν T.1)
        (hk t y (hat n) E hE)
      change (μE.map (backwardPolymerPast (a n) t (hat n).le)) T.1 =
        (K ∘ₘ μE.map (fun X => X ⟨a n, (hat n).le⟩)) T.1 at h
      rw [Measure.map_apply (measurable_backwardPolymerPast (hat n).le) hTm,
        Measure.bind_apply hTm K.aemeasurable, lintegral_map (K.measurable_coe hTm) hcut] at h
      change μE (backwardPolymerTailPullback (a n) t (hat n).le T) =
        ∫⁻ X, K (X ⟨a n, (hat n).le⟩) T.1 ∂μE at h
      rw [← hT] at h
      simpa only [hKc, lintegral_const] using h
    change (∫ _ : BackwardPolymerPath t, c ∂μE) = ∫ X, Y X ∂μE
    have hI : (∫ X, Y X ∂μE) = (μE A.1).toReal := integral_indicator_one hA
    rw [hI, integral_const, smul_eq_mul, measureReal_def, hp, ENNReal.toReal_mul, mul_comm]
    rfl
  have hlim := hY.tendsto_ae_condExp (ℱ := ℱ) (hsup.symm ▸ (measurable_const.indicator hA).stronglyMeasurable)
  have hconst : ∀ᵐ X ∂μ, ∀ n, μ[Y | ℱ n] X = c := ae_all_iff.mpr hce
  have hf : ∀ᵐ X ∂μ, Y X = c := by
    filter_upwards [hlim, hconst] with X hx hX
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (hX n).symm)
  obtain ⟨X, hX⟩ := hf.exists
  by_cases h : X ∈ A.1
  · right
    have hc : 1 = (μ A.1).toReal := by simpa only [Y, indicator_of_mem h, c, measureReal_def] using hX
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa only [ENNReal.toReal_one] using hc.symm)
  · left
    have hc : 0 = (μ A.1).toReal := by simpa only [Y, indicator_of_notMem h, c, measureReal_def] using hX
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
      (by simpa only [ENNReal.toReal_zero] using hc.symm)

private theorem backwardPolymerPastLaw_contract {a r t : ℝ} (har : a ≤ r) (hrt : r ≤ t)
    (P Q : BackwardPolymerLaw t) :
    AppendixC.variationNorm (backwardPolymerPastLaw a t (har.trans hrt) P)
        (backwardPolymerPastLaw a t (har.trans hrt) Q) ≤
      AppendixC.variationNorm (backwardPolymerPastLaw r t hrt P)
        (backwardPolymerPastLaw r t hrt Q) := by
  let K := Kernel.deterministic (backwardPolymerPast a r har) (measurable_backwardPolymerPast har)
  have hmap (M : BackwardPolymerLaw t) :
      (backwardPolymerPastLaw a t (har.trans hrt) M).toMeasure =
        K ∘ₘ (backwardPolymerPastLaw r t hrt M).toMeasure := by
    rw [Measure.deterministic_comp_eq_map, backwardPolymerPastLaw, backwardPolymerPastLaw,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_backwardPolymerPast har) (measurable_backwardPolymerPast hrt),
      backwardPolymerPast_comp har hrt]
  exact variationNorm_le_of_common_kernel K _ _ _ _ (hmap P) (hmap Q)

/-- The mixing implication cited in Kallenberg, Theorem 26.10 (`hyp.iii`,
`hyp61`): tail triviality makes the centered conditional density's tail
conditional expectation vanish, and the L¹ reverse martingale theorem gives
convergence of the conditioned laws. -/
theorem backwardPolymer_conditioning_tendsto {t : ℝ} (Q : BackwardPolymerLaw t)
    (htrivial : ∀ A : BackwardPolymerTailEvent t, Q.toMeasure A.1 = 0 ∨ Q.toMeasure A.1 = 1)
    (A : BackwardPolymerPositiveEvent t Q) :
    Tendsto (fun r : Set.Iic t => AppendixC.variationNorm
      (backwardPolymerPastLaw r.1 t r.2 Q)
      (backwardPolymerPastLaw r.1 t r.2 (backwardPolymerConditionalLaw t Q A)))
      (backwardPolymerPastFilter t) (𝓝 0) := by
  let μ := Q.toMeasure
  let ν := backwardPolymerConditionalLaw t Q A
  let c := (μ A.1).toReal
  have hc : 0 < c := ENNReal.toReal_pos (ne_of_gt A.2.2) (measure_ne_top _ _)
  let Y : BackwardPolymerPath t → ℝ := fun X => c⁻¹ * A.1.indicator (fun _ => 1) X - 1
  have hI := (integrable_const (1 : ℝ) (μ := μ)).indicator A.2.1
  have hY : Integrable Y μ := (hI.const_mul _).sub (integrable_const 1)
  have hν (D : Set (BackwardPolymerPath t)) : ν.toMeasure.real D = c⁻¹ * (μ (A.1 ∩ D)).toReal := by
    change (ProbabilityTheory.cond μ A.1 D).toReal = _
    rw [cond_apply A.2.1, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hset (D : Set (BackwardPolymerPath t)) :
      (∫ X in D, Y X ∂μ) = ν.toMeasure.real D - μ.real D := by
    have hmass : (∫ X in D, A.1.indicator (fun _ => (1 : ℝ)) X ∂μ) = (μ (A.1 ∩ D)).toReal := by
      change (∫ X, A.1.indicator (fun _ => (1 : ℝ)) X ∂μ.restrict D) = _
      have hm : (∫ X, A.1.indicator (fun _ => (1 : ℝ)) X ∂μ.restrict D) =
          ((μ.restrict D) A.1).toReal := integral_indicator_one A.2.1
      rw [hm, Measure.restrict_apply A.2.1]
    change (∫ X in D, c⁻¹ * A.1.indicator (fun _ => (1 : ℝ)) X - 1 ∂μ) = _
    rw [integral_sub (hI.const_mul _).integrableOn (integrable_const 1).integrableOn,
      integral_const_mul, hmass, setIntegral_const, smul_eq_mul, mul_one]
    rw [hν]
  let a : ℕ → ℝ := fun n => min t 0 - ((n : ℝ) + 1)
  have hat (n : ℕ) : a n ≤ t := by dsimp [a]; linarith [min_le_left t 0, Nat.cast_nonneg (α := ℝ) n]
  let m := fun n => backwardPolymerPastSigma (a n) t (hat n)
  have hm (n : ℕ) : m n ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) :=
    (measurable_backwardPolymerPast (hat n)).comap_le
  have hanti : Antitone m := fun i j h =>
    backwardPolymerPastSigma_mono (show a j ≤ a i by dsimp [a]; gcongr) (hat i)
  have htail : (⨅ n, m n) = backwardPolymerTailSigma t :=
    (backwardPolymerTailSigma_eq_iInf t).symm
  -- The centered density integrates to zero on each event in the trivial tail.
  have hzero : μ[Y | ⨅ n, m n] =ᵐ[μ] 0 := by
    apply EventuallyEq.symm
    refine ae_eq_condExp_of_forall_setIntegral_eq ((iInf_le m 0).trans (hm 0)) hY
      (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn) ?_ aestronglyMeasurable_const
    intro D hD _
    have hDm := (hm 0) _ (MeasurableSpace.measurableSet_iInf.mp hD 0)
    have hDt : MeasurableSet[backwardPolymerTailSigma t] D := htail ▸ hD
    rw [Pi.zero_def, integral_zero, hset D]
    rw [hν, measureReal_def]
    rcases htrivial ⟨D, hDt⟩ with h | h
    · have hz : μ (A.1 ∩ D) = 0 := bot_unique ((measure_mono inter_subset_right).trans_eq h)
      rw [hz, h, ENNReal.toReal_zero, mul_zero, sub_zero]
    · have hfull : μ (A.1 ∩ D) = μ A.1 :=
        measure_inter_conull ((prob_compl_eq_zero_iff hDm).mpr h)
      rw [hfull, h, ENNReal.toReal_one, inv_mul_cancel₀ hc.ne', sub_self]
  have hlim := ExtremeDecomposition.tendsto_eLpNorm_condExp_of_antitone_provider μ m hanti hm Y hY
  have hnorm : Tendsto (fun n => eLpNorm (μ[Y | m n]) 1 μ) atTop (𝓝 0) := by
    apply hlim.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [hzero] with X hX
    simp [hX]
  have hbound (n : ℕ) :
      AppendixC.variationNorm (backwardPolymerPastLaw (a n) t (hat n) Q)
        (backwardPolymerPastLaw (a n) t (hat n) ν) ≤
          2 * (eLpNorm (μ[Y | m n]) 1 μ).toReal := by
    let P := backwardPolymerPastLaw (a n) t (hat n) Q
    let R := backwardPolymerPastLaw (a n) t (hat n) ν
    let H := μ[Y | m n]
    have hi : Integrable H μ := integrable_condExp
    have hfinite : eLpNorm H 1 μ ≠ ∞ := (memLp_one_iff_integrable.mpr hi).eLpNorm_lt_top.ne
    have hv := PathLaws.totalVariation_sub_div_two_le_of_apply_bound P R (eLpNorm H 1 μ) ?_
    · have hv' := ENNReal.toReal_mono hfinite hv
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hv'
      change AppendixC.variationNorm P R / 2 ≤ _ at hv'
      linarith only [hv']
    · intro D hD
      let E := backwardPolymerPast (a n) t (hat n) ⁻¹' D
      have hE : MeasurableSet[m n] E := MeasurableSpace.measurableSet_comap.mpr ⟨D, hD, rfl⟩
      change ENNReal.ofReal |P.toMeasure.real D - R.toMeasure.real D| ≤ eLpNorm H 1 μ
      have hmap (S : BackwardPolymerLaw t) :
          (backwardPolymerPastLaw (a n) t (hat n) S).toMeasure.real D = S.toMeasure.real E := by
        rw [measureReal_def, backwardPolymerPastLaw, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (measurable_backwardPolymerPast (hat n)) hD]
        rfl
      rw [hmap Q, hmap ν, abs_sub_comm, ← hset E, ← setIntegral_condExp (hm n) hY hE,
        eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hi]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _))
  -- A cofinal cut controls every earlier cut by measurable restriction.
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm
  have hsmall : ∀ᶠ n in atTop, (eLpNorm (μ[Y | m n]) 1 μ).toReal < ε / 2 :=
    hl.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  obtain ⟨n, hn⟩ := hsmall.exists
  have hcut : Tendsto (Subtype.val : Set.Iic t → ℝ) (backwardPolymerPastFilter t) atBot := tendsto_comap
  filter_upwards [hcut.eventually (eventually_le_atBot (a n))] with r hr
  have hb := (backwardPolymerPastLaw_contract hr (hat n) Q ν).trans (hbound n)
  change dist (AppendixC.variationNorm (backwardPolymerPastLaw r.1 t r.2 Q)
    (backwardPolymerPastLaw r.1 t r.2 ν)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ AppendixC.variationNorm _ _ from ENNReal.toReal_nonneg)]
  linarith only [hb, hn]

end KPZErgodicity

end
