module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux5
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
import GreensCDRP.Noise.SigmaBasic
import GaussianAnalysis.HeatKernel.Derivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

-- Pointwise trace identities of a continuous modification hold together on each trace.
private theorem ae_eq_everywhere_of_continuous {Ω S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.SeparableSpace S] (P : Measure Ω)
    (F : S → Ω → ℝ) (g : S → ℝ) (hg : Continuous g)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => F s ω)) (he : ∀ s, F s =ᵐ[P] fun _ => g s) :
    ∀ᵐ ω ∂P, ∀ s, F s ω = g s := by
  obtain ⟨d, hd, dense⟩ := TopologicalSpace.exists_countable_dense S
  filter_upwards [hc, (ae_ball_iff hd).mpr (fun s _ => he s)] with ω hω hdω
  intro s
  exact (show Set.EqOn (fun s => F s ω) g d from hdω).closure hω hg (dense s)

/-- A jointly measurable continuous modification of the mild solution for
Dunlap–Sørensen `cor:phipmmeasurable` preserves the Walsh identity and moment
bound after restoring the pointwise traces `eq:hlSHE-ic` and `eq:hlSHE-bc`. -/
theorem continuous_mildSolution_of_modification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign) (θ : ℝ)
    (U V : halfLineDomain σ → Ω → ℝ) (hU : IsHalfLineMildSolution P W σ θ U)
    (hm : HasHalfLineSecondMomentBound P σ θ U)
    (hV : Measurable (fun q : Ω × halfLineDomain σ => V q.2 q.1))
    (he : ∀ p, V p =ᵐ[P] U p) (hc : ∀ᵐ ω ∂P, Continuous (fun p => V p ω)) :
    ∃ Z : halfLineDomain σ → Ω → ℝ, IsHalfLineContinuousMildSolution P W σ θ Z := by
  classical
  obtain ⟨hfield, htr, J, hJ, hidentity⟩ := hU
  let S : Set (halfLineDomain σ) := {p | 0 < p.1.1 ∧ 0 < σ.1 * p.1.2}
  let A : Set (halfLineDomain σ) := {p | p.1.1 = 0}
  let B : Set (halfLineDomain σ) := {p | p.1.2 = 0}
  let Z := fun p ω => if p ∈ S then V p ω else U p ω
  have hS : MeasurableSet S :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_subtype_coe)).inter
      (measurableSet_Ioi.preimage (measurable_const.mul (measurable_snd.comp measurable_subtype_coe)))
  have hZm : Measurable (fun q : Ω × halfLineDomain σ => Z q.2 q.1) :=
    Measurable.ite (hS.preimage measurable_snd) hV hfield.1
  have hZe (p : halfLineDomain σ) : Z p =ᵐ[P] U p := by
    by_cases h : p ∈ S
    · simpa only [Z, ite_eq_left h] using he p
    · exact .of_forall fun ω => by simp only [Z, ite_eq_right h]
  have hZa (p : halfLineDomain σ) : Measurable[noiseFiltration P W 0 p.1.1 p.2.1] (Z p) := by
    by_cases h : p ∈ S
    · have hp : 0 < p.1.1 := h.1
      have hnull := (nullSigmaAlgebra_le_noiseSigma P W _ _ (EReal.coe_lt_coe_iff.2 hp)).trans
        (noiseSigma_le_noiseFiltration P W 0 p.1.1 hp)
      exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull (hfield.2 p)
        (hZm.comp measurable_prodMk_right) (hZe p)
    · simpa only [Z, ite_eq_right h] using hfield.2 p
  have hZtr : HasHalfLineTraces σ θ Z := by
    intro p ω
    exact ⟨fun ht => by simp only [Z, ite_eq_right (fun h : p ∈ S => h.1.ne' ht), (htr p ω).1 ht],
      fun hx => by
        have hn : p ∉ S := fun h => h.2.ne' (by rw [hx, mul_zero])
        simp only [Z, ite_eq_right hn, (htr p ω).2 hx]⟩
  have hZa0 : ∀ᵐ ω ∂P, ∀ p : A, V p.1 ω = Real.exp (σ.1 * θ * p.1.1.2) :=
    ae_eq_everywhere_of_continuous P (fun p : A => V p.1) _ (by fun_prop)
      (hc.mono fun ω hω => hω.comp continuous_subtype_val)
      (fun p => (he p.1).mono fun ω hω => hω.trans ((htr p.1 ω).1 p.2))
  have hZb0 : ∀ᵐ ω ∂P, ∀ p : B, V p.1 ω = 0 :=
    ae_eq_everywhere_of_continuous P (fun p : B => V p.1) _ continuous_const
      (hc.mono fun ω hω => hω.comp continuous_subtype_val)
      (fun p => (he p.1).mono fun ω hω => hω.trans ((htr p.1 ω).2 p.2))
  have hZc : ∀ᵐ ω ∂P, Continuous (fun p => Z p ω) := by
    filter_upwards [hc, hZa0, hZb0] with ω hcω ha hb
    refine hcω.congr fun p => ?_
    by_cases hp : p ∈ S
    · simp only [Z, ite_eq_left hp]
    · change V p ω = (if p ∈ S then V p ω else U p ω)
      rw [ite_eq_right hp]
      by_cases ht : p.1.1 = 0
      · exact (ha ⟨p, ht⟩).trans ((htr p ω).1 ht).symm
      · have hx : p.1.2 = 0 := by
          have hz : σ.1 * p.1.2 = 0 := le_antisymm
            (le_of_not_gt (fun hh => hp ⟨lt_of_le_of_ne p.2.1 (Ne.symm ht), hh⟩)) p.2.2.1
          exact (mul_eq_zero.mp hz).resolve_left (by rcases σ.2 with h | h <;> rw [h] <;> norm_num)
        exact (hb ⟨p, hx⟩).trans ((htr p ω).2 hx).symm
  refine ⟨Z, ⟨⟨hZm, hZa⟩, hZtr, J, hJ, ?_⟩, ?_, hZc⟩
  · intro p
    obtain ⟨hi, X, hX, hread⟩ := hidentity p
    have hmeas := measurableSet_eq_fun (measurable_killedWalshIntegrand hfield.1 p)
      (measurable_killedWalshIntegrand hZm p)
    have hproduct : killedWalshIntegrand σ U p =ᵐ[P.prod Q] killedWalshIntegrand σ Z p := by
      apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
      apply (Measure.ae_ae_comm hmeas).mpr
      refine .of_forall fun (q : ℝ × ℝ) => ?_
      by_cases h : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
      · let r : halfLineDomain σ := ⟨q, h.1.1.le, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩
        filter_upwards [hZe r] with ω hω
        simp only [killedWalshIntegrand, dite_eq_left h]
        exact congrArg (fun u => GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) h.1.2 * u) hω.symm
      · exact .of_forall fun _ => by simp only [killedWalshIntegrand, dite_eq_right h]
    exact ⟨hi, X, hX.trans hproduct, (hZe p.1).trans hread⟩
  · intro T hT
    obtain ⟨C, hC⟩ := hm T hT
    refine ⟨C, fun p hp => ?_⟩
    have hs : (fun ω => |Z p.1 ω| ^ 2) =ᵐ[P] fun ω => |U p.1 ω| ^ 2 :=
      (hZe p.1).mono fun _ h => congrArg (fun v : ℝ => |v| ^ 2) h
    exact ⟨(hC p hp).1.congr hs.symm, (integral_congr_ae hs).trans_le (hC p hp).2⟩

private theorem continuousAt_gaussian_initial (θ : ℝ) {t x : ℝ} (ht : 0 ≤ t)
    (h : 0 < t ∨ x ≠ 0) :
    ContinuousAt (fun a : ℝ × ℝ =>
      ∫ z, (Ioi (0 : ℝ)).indicator (fun y => Real.exp (θ * y))
        (a.2 + Real.sqrt a.1 * z) ∂gaussianReal 0 1) (t, x) := by
  let G := gaussianReal 0 1
  let f := (Ioi (0 : ℝ)).indicator (fun y => Real.exp (θ * y))
  let V := fun (a : ℝ × ℝ) (z : ℝ) => a.2 + Real.sqrt a.1 * z
  let C := Real.exp (|θ| * (|x| + 1))
  let b := |θ| * Real.sqrt (t + 1)
  have hf : Measurable f := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id)).indicator measurableSet_Ioi
  have hi : Integrable (fun z => C * (Real.exp (b * z) + Real.exp (-b * z))) G :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-b))).const_mul C
  have havoid : ∀ᵐ z ∂G, V (t, x) z ≠ 0 := by
    by_cases ht' : 0 < t
    · let : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
      filter_upwards [G.ae_ne (-x / Real.sqrt t)] with z hz
      intro he
      apply hz
      apply (eq_div_iff (Real.sqrt_pos.2 ht').ne').2
      dsimp [V] at he
      linarith only [he, mul_comm z (Real.sqrt t)]
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht') ht
      exact .of_forall fun z => by simpa [V, ht0] using h.resolve_left ht'
  change Tendsto (fun a => ∫ z, f (V a z) ∂G) (𝓝 (t, x)) (𝓝 (∫ z, f (V (t, x) z) ∂G))
  -- Work under a fixed Gaussian law and dominate the integrands on a neighborhood.
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun a =>
    (hf.comp (show Measurable (V a) by fun_prop)).aestronglyMeasurable) ?_ hi ?_
  · have ht' : ∀ᶠ a : ℝ × ℝ in 𝓝 (t, x), a.1 < t + 1 :=
      continuous_fst.continuousAt (gt_mem_nhds (by linarith : t < t + 1))
    have hx' : ∀ᶠ a : ℝ × ℝ in 𝓝 (t, x), |a.2| < |x| + 1 :=
      continuous_snd.abs.continuousAt (gt_mem_nhds (by linarith : |x| < |x| + 1))
    filter_upwards [ht', hx'] with a ha hx
    refine .of_forall fun z => ?_
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hV : |V a z| ≤ (|x| + 1) + Real.sqrt (t + 1) * |z| := by
      calc
        _ ≤ |a.2| + |Real.sqrt a.1 * z| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          gcongr
    have hθ : θ * V a z ≤ |θ| * (|x| + 1) + b * |z| := by
      calc
        _ ≤ |θ * V a z| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          simpa only [b, mul_add, mul_assoc] using mul_le_mul_of_nonneg_left hV (abs_nonneg θ)
    have hExp : Real.exp (θ * V a z) ≤ C * Real.exp (b * |z|) := by
      dsimp only [C]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hθ
    have hsum : Real.exp (b * |z|) ≤ Real.exp (b * z) + Real.exp (-b * z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]
        linarith [Real.exp_pos (-b * z)]
      · rw [abs_of_nonpos hz, mul_neg, neg_mul]
        linarith [Real.exp_pos (b * z)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))
    by_cases hz : V a z ∈ Ioi (0 : ℝ)
    · simpa only [f, indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hExp
    · simp only [f, indicator_of_notMem hz, norm_zero]
      positivity
  · filter_upwards [havoid] with z hz
    have hc : ContinuousAt (V · z) (t, x) := by fun_prop
    rcases lt_or_gt_of_ne hz with hn | hp
    · have he : ∀ᶠ a in 𝓝 (t, x), f (V a z) = 0 :=
        (hc.eventually (gt_mem_nhds hn)).mono fun a ha => indicator_of_notMem (not_lt.mpr ha.le) _
      rw [show f (V (t, x) z) = 0 from indicator_of_notMem (not_lt.mpr hn.le) _]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm he)
    · have he : ∀ᶠ a in 𝓝 (t, x), f (V a z) = Real.exp (θ * V a z) :=
        (hc.eventually (lt_mem_nhds hp)).mono fun a ha => indicator_of_mem ha _
      rw [show f (V (t, x) z) = Real.exp (θ * V (t, x) z) from indicator_of_mem hp _]
      exact (Real.continuous_exp.continuousAt.tendsto.comp (hc.const_mul θ)).congr' (EventuallyEq.symm he)

private theorem gaussian_initial_eq (θ : ℝ) {t x : ℝ} (ht : 0 < t) :
    (∫ z, (Ioi (0 : ℝ)).indicator (fun y => Real.exp (θ * y))
        (x + Real.sqrt t * z) ∂gaussianReal 0 1) =
      ∫ y in Ioi (0 : ℝ), heat t (x - y) * Real.exp (θ * y) := by
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : v ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  let g := (Ioi (0 : ℝ)).indicator (fun y => Real.exp (θ * y))
  have hg : Measurable g := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id)).indicator measurableSet_Ioi
  have hmap : (gaussianReal 0 1).map (fun z => x + Real.sqrt t * z) = gaussianReal x v := by
    rw [show (fun z => x + Real.sqrt t * z) = (x + ·) ∘ (Real.sqrt t * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt ht.le)
  change ∫ z, g (x + Real.sqrt t * z) ∂gaussianReal 0 1 = _
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℝ => x + Real.sqrt t * z) (gaussianReal 0 1))
    hg.aestronglyMeasurable, hmap, integral_gaussianReal_eq_integral_smul hv]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change gaussianPDFReal x v y * g y = _
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · unfold g
    rw [indicator_of_mem hy, indicator_of_mem hy, heat_eq_centered_gaussianPDFReal ht]
    congr 1
    simp only [gaussianPDFReal, sub_zero, v, NNReal.coe_mk]
    congr 2
    change -(y - x) ^ 2 / (2 * t) = -(x - y) ^ 2 / (2 * t)
    ring
  · unfold g
    rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

/-- The reflected initial convolution in Dunlap–Sørensen `eq:dettermconverges`
extends continuously to the two prescribed traces on the punctured domain
of `cor:phipmmeasurable` (KS-E43). -/
theorem exists_continuous_halfLine_initial (σ : HalfLineSign) (θ : ℝ) :
    ∃ f : halfLineDomain σ → ℝ, Continuous f ∧
      (∀ p, (p.1.1 = 0 → f p = Real.exp (σ.1 * θ * p.1.2)) ∧ (p.1.2 = 0 → f p = 0)) ∧
      ∀ p : halfLineInterior σ,
        IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
        f p.1 = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y := by
  let H := fun a : ℝ × ℝ =>
    ∫ z, (Ioi (0 : ℝ)).indicator (fun y => Real.exp (θ * y))
      (a.2 + Real.sqrt a.1 * z) ∂gaussianReal 0 1
  let f : halfLineDomain σ → ℝ := fun p =>
    H (p.1.1, σ.1 * p.1.2) - H (p.1.1, -(σ.1 * p.1.2))
  refine ⟨f, continuous_iff_continuousAt.mpr fun p => ?_, fun p => ⟨?_, ?_⟩, fun p => ?_⟩
  · have h : 0 < p.1.1 ∨ σ.1 * p.1.2 ≠ 0 := by
      by_cases ht : 0 < p.1.1
      · exact Or.inl ht
      · have ht0 := le_antisymm (le_of_not_gt ht) p.2.1
        have hx : p.1.2 ≠ 0 := fun hx => p.2.2.2 (Prod.ext ht0 hx)
        exact Or.inr (mul_ne_zero (by rcases σ.2 with hs | hs <;> rw [hs] <;> norm_num) hx)
    have hn : 0 < p.1.1 ∨ -(σ.1 * p.1.2) ≠ 0 := h.imp_right neg_ne_zero.mpr
    exact ((continuousAt_gaussian_initial θ p.2.1 h).comp (f := fun q : halfLineDomain σ => (q.1.1, σ.1 * q.1.2)) (by fun_prop :
      ContinuousAt (fun q : halfLineDomain σ => (q.1.1, σ.1 * q.1.2)) p)).sub
      ((continuousAt_gaussian_initial θ p.2.1 hn).comp (f := fun q : halfLineDomain σ => (q.1.1, -(σ.1 * q.1.2))) (by fun_prop :
        ContinuousAt (fun q : halfLineDomain σ => (q.1.1, -(σ.1 * q.1.2))) p))
  · intro ht
    have hx : 0 < σ.1 * p.1.2 := lt_of_le_of_ne p.2.2.1 (Ne.symm fun hz =>
      p.2.2.2 (Prod.ext ht ((mul_eq_zero.mp hz).resolve_left
        (by rcases σ.2 with hs | hs <;> rw [hs] <;> norm_num))))
    simp only [f, H, ht, Real.sqrt_zero, zero_mul, add_zero,
      indicator_of_mem (show σ.1 * p.1.2 ∈ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show -(σ.1 * p.1.2) ∉ Ioi (0 : ℝ) by simp [hx.le]), integral_const,
      probReal_univ, one_smul, sub_zero]
    congr 1
    ring
  · intro hx
    simp [f, hx]
  · refine ⟨(killedInitialIntegrand_integrableOn_and_integral_le σ θ p).1, ?_⟩
    let t := p.1.1.1
    let x := σ.1 * p.1.1.2
    let S := {y : ℝ | 0 < σ.1 * y}
    let A := fun y => heat t (x - y) * Real.exp (θ * y)
    let B := fun y => heat t (-x - y) * Real.exp (θ * y)
    have hi (u : ℝ) : Integrable (fun y => heat t (u - y) * Real.exp (θ * y)) := by
      have h := GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp ⟨t, p.2.1.le⟩
        (fun e => p.2.1.ne' (congrArg NNReal.toReal e)) θ u
      convert h.1 using 1
      funext y
      rw [heat_eq_centered_gaussianPDFReal (show 0 < t from p.2.1)]
      rfl
    change H (t, x) - H (t, -x) = _
    rw [show H (t, x) = ∫ y in Ioi 0, A y from gaussian_initial_eq θ p.2.1,
      show H (t, -x) = ∫ y in Ioi 0, B y from gaussian_initial_eq θ p.2.1,
      ← integral_sub (hi x).integrableOn (hi (-x)).integrableOn]
    have hreflect :
        (∫ y in Ioi (0 : ℝ), A y - B y) = ∫ y in S, A (σ.1 * y) - B (σ.1 * y) := by
      rcases σ.2 with hs | hs
      · have he : S = Ioi 0 := by ext y; simp [S, hs]
        rw [he]
        simp only [hs, one_mul]
      · have he : S = Neg.neg ⁻¹' Ioi (0 : ℝ) := by ext y; simp [S, hs]
        rw [he]
        simpa only [hs, neg_one_mul] using
            ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              measurableEmbedding_neg (fun y => A y - B y) (Ioi 0)).symm
    rw [hreflect]
    apply setIntegral_congr_fun
      (measurableSet_Ioi.preimage (measurable_const.mul measurable_id))
    intro y hy
    have hy' : 0 < σ.1 * y := hy
    have heven : heat t (-x - σ.1 * y) = heat t (x + σ.1 * y) := by
      rw [show -x - σ.1 * y = 0 - (x + σ.1 * y) by ring, heat_sub_comm, sub_zero]
    change A (σ.1 * y) - B (σ.1 * y) = killedInitialIntegrand σ θ p y
    simp only [killedInitialIntegrand, GPlus_eq_reflection, ite_eq_left (show 0 ≤ σ.1 * p.1.1.2 ∧ 0 ≤ σ.1 * y from ⟨p.2.2.le, hy'.le⟩),
      mul_one, G, sub_zero]
    dsimp only [A, B, t, x] at heven ⊢
    rw [heven, sub_mul, show θ * (σ.1 * y) = σ.1 * θ * y by ring]

private theorem heat_derivative_time_le {δ r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hr : δ ≤ r) (z : ℝ) :
    |(z ^ 2 / (2 * r ^ 2) - 1 / (2 * r)) * heat r z| ≤
      2 / (Real.sqrt (2 * Real.pi) * δ ^ 2) := by
  have hr₀ : 0 < r := hδ.trans_le hr
  let u := z ^ 2 / (2 * r)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hue : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp u]
  have habs : |u - 1 / 2| * Real.exp (-u) ≤ 2 := by
    calc
      _ ≤ (u + 1 / 2) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by
          simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hu,
            abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] using abs_sub_le u 0 (1 / 2)) (Real.exp_nonneg _)
      _ ≤ _ := by linarith
  have hs : δ ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq hδ.le]
    simpa only [pow_two] using Real.sqrt_le_sqrt ((mul_le_of_le_one_right hδ.le hδ₁).trans hr)
  rw [abs_mul, abs_of_nonneg (HeatKernel.heat_nonneg r z),
    HeatKernel.heat_eq_of_pos hr₀, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    show z ^ 2 / (2 * r ^ 2) - 1 / (2 * r) = (u - 1 / 2) / r by
      dsimp [u]; field_simp,
    abs_div, abs_of_pos hr₀,
    show -(z ^ 2) / (2 * r) = -u by dsimp [u]; ring]
  calc
    _ = (|u - 1 / 2| * Real.exp (-u)) / (Real.sqrt (2 * Real.pi) * (r * Real.sqrt r)) := by ring
    _ ≤ _ := by
      gcongr
      simpa only [pow_two] using mul_le_mul hr hs hδ.le hr₀.le

private theorem heat_derivative_space_le {δ r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hr : δ ≤ r) (z : ℝ) :
    |-z / r * heat r z| ≤ 2 / (Real.sqrt (2 * Real.pi) * δ ^ 2) := by
  have hr₀ : 0 < r := hδ.trans_le hr
  let u := z ^ 2 / (2 * r)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hue : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp u]
  have hz : |z| / r ≤ 1 / (2 * r) + u := by
    dsimp [u]
    apply (div_le_iff₀ hr₀).2
    rw [add_mul]
    have hpoly : 2 * |z| ≤ 1 + z ^ 2 := by
      nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    field_simp
    linarith
  have hprod : |z| / r * Real.exp (-u) ≤ 2 / δ := by
    calc
      _ ≤ (1 / (2 * r) + u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)
      _ ≤ 1 / (2 * δ) + 1 := by
        rw [add_mul]
        gcongr
        calc
          _ ≤ 1 / (2 * r) * 1 := mul_le_mul_of_nonneg_left he (by positivity)
          _ ≤ _ := by rw [mul_one]; gcongr
      _ ≤ _ := (le_div_iff₀ hδ).2 (by
        rw [add_mul, one_mul, show 1 / (2 * δ) * δ = 1 / 2 by field_simp]
        linarith)
  have hs : δ ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq hδ.le]
    simpa only [pow_two] using Real.sqrt_le_sqrt ((mul_le_of_le_one_right hδ.le hδ₁).trans hr)
  rw [abs_mul, abs_of_nonneg (HeatKernel.heat_nonneg r z),
    HeatKernel.heat_eq_of_pos hr₀, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    abs_div, abs_neg, abs_of_pos hr₀,
    show -(z ^ 2) / (2 * r) = -u by dsimp [u]; ring]
  calc
    _ = (|z| / r * Real.exp (-u)) / (Real.sqrt (2 * Real.pi) * Real.sqrt r) := by ring
    _ ≤ (2 / δ) / (Real.sqrt (2 * Real.pi) * δ) := by gcongr
    _ = _ := by ring

/-- The mean-value estimate for the free heat kernel away from its time
singularity, used for the reflected kernel in Dunlap–Sørensen
`eq:Gepslimit`. The bound is uniform in the integration variable. -/
theorem heat_sub_le_of_gap {δ r s : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hr : δ ≤ r) (hs : δ ≤ s) (x y : ℝ) :
    |heat r x - heat s y| ≤
      2 / (Real.sqrt (2 * Real.pi) * δ ^ 2) * (|r - s| + |x - y|) := by
  let C := 2 / (Real.sqrt (2 * Real.pi) * δ ^ 2)
  have ht (u : ℝ) (hu : u ∈ Ici δ) :
      HasDerivWithinAt (fun a => heat a x)
        ((x ^ 2 / (2 * u ^ 2) - 1 / (2 * u)) * heat u x) (Ici δ) u := by
    have hu' : 0 < u := hδ.trans_le hu
    have hd := GaussianAnalysis.hasDerivAt_gaussianPDFReal_time hu' x
    rw [← heat_eq_centered_gaussianPDFReal hu'] at hd
    refine hd.hasDerivWithinAt.congr (fun a ha => ?_) ?_
    · exact HeatKernel.heat_eq_of_pos (hδ.trans_le ha) x
    · exact HeatKernel.heat_eq_of_pos hu' x
  have hsp (z : ℝ) : HasDerivWithinAt (heat s) (-z / s * heat s z) univ z := by
    have hs' : 0 < s := hδ.trans_le hs
    have hd := GaussianAnalysis.hasDerivAt_gaussianPDFReal_space hs' z 0
    simp only [sub_zero, ← heat_eq_centered_gaussianPDFReal hs'] at hd
    exact hd.hasDerivWithinAt
  have htime : |heat r x - heat s x| ≤ C * |r - s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici δ).norm_image_sub_le_of_norm_hasDerivWithin_le ht
        (fun u hu => by simpa only [Real.norm_eq_abs] using heat_derivative_time_le hδ hδ₁ hu x)
        hs hr
  have hspace : |heat s x - heat s y| ≤ C * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => hsp z)
        (fun z _ => by simpa only [Real.norm_eq_abs] using heat_derivative_space_le hδ hδ₁ hs z)
        (mem_univ y) (mem_univ x)
  calc
    _ ≤ |heat r x - heat s x| + |heat s x - heat s y| := abs_sub_le _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add htime hspace

/-- The reflected kernel from Dunlap–Sørensen `eq:Gepslimit`, restricted to the
time and space support of the Walsh integral in `eq:stochtermconverges`. -/
noncomputable def killedWalshKernel (σ : HalfLineSign) (p q : ℝ × ℝ) : ℝ :=
  if h : q.1 ∈ Ioo 0 p.1 ∧ 0 < σ.1 * q.2 then
    GPlus p.1 (σ.1 * p.2) q.1 (σ.1 * q.2) h.1.2
  else 0

/-- Free and reflected heat kernels give the masked coefficient of
Dunlap–Sørensen `eq:stochtermconverges` by `eq:Gepslimit`. -/
theorem killedWalshKernel_eq {σ : HalfLineSign} {p q : ℝ × ℝ}
    (hx : 0 ≤ σ.1 * p.2) :
    killedWalshKernel σ p q =
      if 0 < q.1 ∧ 0 < σ.1 * q.2 then
        heat (p.1 - q.1) (σ.1 * p.2 - σ.1 * q.2) -
          heat (p.1 - q.1) (σ.1 * p.2 + σ.1 * q.2)
      else 0 := by
  unfold killedWalshKernel
  by_cases h : 0 < q.1 ∧ 0 < σ.1 * q.2
  · rw [ite_eq_left h]
    by_cases ht : q.1 < p.1
    · rw [dite_eq_left ⟨⟨h.1, ht⟩, h.2⟩, GPlus_eq_reflection, ite_eq_left ⟨hx, h.2.le⟩, mul_one]
    · rw [dite_eq_right (fun hh => ht hh.1.2)]
      simp only [HeatKernel.heat_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt ht)), sub_zero]
  · rw [ite_eq_right h, dite_eq_right (fun hh => h ⟨hh.1.1, hh.2⟩)]

private theorem killedWalshKernel_eq_zero_of_trace {σ : HalfLineSign} {p q : ℝ × ℝ}
    (ht : 0 ≤ p.1) (hx : 0 ≤ σ.1 * p.2)
    (h : ¬ (0 < p.1 ∧ 0 < σ.1 * p.2)) : killedWalshKernel σ p q = 0 := by
  rcases eq_or_lt_of_le ht with ht0 | ht
  · exact dite_eq_right fun hh => hh.1.1.not_gt (ht0 ▸ hh.1.2)
  · have hx0 := le_antisymm (le_of_not_gt (fun hp => h ⟨ht, hp⟩)) hx
    rw [killedWalshKernel_eq hx, hx0, zero_sub, zero_add,
      show heat (p.1 - q.1) (-(σ.1 * q.2)) = heat (p.1 - q.1) (σ.1 * q.2) by
        simpa only [zero_sub, sub_zero] using heat_sub_comm (p.1 - q.1) (σ.1 * q.2) 0]
    split_ifs <;> simp

/-- For the convolution in Dunlap–Sørensen `eq:stochtermconverges`,
the Walsh moment inequality bounds increments by the weighted square
increment of the reflected kernel. The stochastic term vanishes at both
traces `eq:hlSHE-ic` and `eq:hlSHE-bc`. -/
theorem exists_halfLineWalshReadout_increment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineMildSolution P W σ θ U) (f : halfLineDomain σ → ℝ)
    (hf : ∀ p, (p.1.1 = 0 → f p = Real.exp (σ.1 * θ * p.1.2)) ∧ (p.1.2 = 0 → f p = 0))
    (hfI : ∀ p : halfLineInterior σ,
      IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
      f p.1 = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y)
    (r : ℝ) (hr : 2 ≤ r) (T : ℝ)
    {C : ℝ≥0} (hC : ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
      eLpNorm (U p.1) (ENNReal.ofReal r) P ^ 2 ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * σ.1 * θ * p.1.1.2))) :
    ∃ B : ℝ≥0, ∀ p p' : halfLineDomain σ, p.1.1 ≤ T → p'.1.1 ≤ T →
      (∫⁻ q, ENNReal.ofReal ((killedWalshKernel σ p.1 q - killedWalshKernel σ p'.1 q) ^ 2 *
        Real.exp (2 * σ.1 * θ * q.2)) ∂Q) < ⊤ →
      eLpNorm (fun ω => (U p ω - f p) - (U p' ω - f p')) (ENNReal.ofReal r) P ^ 2 ≤
        (B : ℝ≥0∞) * (∫⁻ q, ENNReal.ofReal
          ((killedWalshKernel σ p.1 q - killedWalshKernel σ p'.1 q) ^ 2 *
            Real.exp (2 * σ.1 * θ * q.2)) ∂Q) := by
  classical
  obtain ⟨_, htr, J, hJ, hrec⟩ := hU
  choose X hX hE using fun p => (hrec p).2
  let Y (p : halfLineDomain σ) : walshDomain P 0 (noiseFiltration P W 0) :=
    if h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2 then X ⟨p, h⟩ else 0
  -- The readout is the stochastic term in the interior and zero on either trace.
  have hJY (p : halfLineDomain σ) : (fun ω => U p ω - f p) =ᵐ[P] (J (Y p) : Ω → ℝ) := by
    by_cases h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
    · dsimp only [Y]
      rw [dite_eq_left h]
      filter_upwards [hE ⟨p, h⟩] with ω he
      rw [he, (hfI ⟨p, h⟩).2]
      ring
    · dsimp only [Y]
      rw [dite_eq_right h, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hw
      change U p ω - f p = (0 : Lp ℝ 2 P) ω
      rw [hw, Pi.zero_apply]
      apply sub_eq_zero.mpr
      by_cases ht : p.1.1 = 0
      · exact ((htr p ω).1 ht).trans ((hf p).1 ht).symm
      · have hx := le_antisymm
          (le_of_not_gt (fun hx => h ⟨lt_of_le_of_ne p.2.1 (Ne.symm ht), hx⟩)) p.2.2.1
        have hx0 := (mul_eq_zero.mp hx).resolve_left
          (by rcases σ.2 with hs | hs <;> rw [hs] <;> norm_num)
        exact ((htr p ω).2 hx0).trans ((hf p).2 hx0).symm
  let V (q : ℝ × ℝ) : Ω → ℝ :=
    if h : 0 < q.1 ∧ 0 < σ.1 * q.2 then
      U ⟨q, h.1.le, h.2.le, fun e => h.1.ne' (congrArg Prod.fst e)⟩
    else 0
  have hY (p : halfLineDomain σ) :
      ((Y p : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
        fun z => killedWalshKernel σ p.1 z.2 * V z.2 z.1 := by
    by_cases h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
    · dsimp only [Y]
      rw [dite_eq_left h]
      filter_upwards [hX ⟨p, h⟩] with z hz
      rw [hz]
      unfold killedWalshIntegrand killedWalshKernel V
      by_cases hq : z.2.1 ∈ Ioo 0 p.1.1 ∧ 0 < σ.1 * z.2.2
      · rw [dite_eq_left hq, dite_eq_left hq, dite_eq_left (show 0 < z.2.1 ∧ 0 < σ.1 * z.2.2
          from ⟨hq.1.1, hq.2⟩)]
      · rw [dite_eq_right hq, dite_eq_right hq, zero_mul]
    · dsimp only [Y]
      rw [dite_eq_right h]
      filter_upwards [Lp.coeFn_zero ℝ 2 (P.prod Q)] with z hz
      simpa only [ZeroMemClass.coe_zero, killedWalshKernel_eq_zero_of_trace p.2.1 p.2.2.1 h,
        zero_mul, Pi.zero_apply] using hz
  let M := ENNReal.ofReal (r - 1) *
    eLpNorm (fun u : ℝ => u) (ENNReal.ofReal r) (gaussianReal 0 1) ^ 2
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)
  refine ⟨M.toNNReal * C, fun p p' hp hp' hfin => ?_⟩
  let D := fun q => killedWalshKernel σ p.1 q - killedWalshKernel σ p'.1 q
  -- Linearity reduces the increment to the difference of two inputs in the same Walsh domain.
  have hD :
      ((Y p - Y p' : walshDomain P 0 (noiseFiltration P W 0)) : Lp ℝ 2 (P.prod Q)) =ᵐ[P.prod Q]
        fun z => D z.2 * V z.2 z.1 := by
    filter_upwards [hY p, hY p', Lp.coeFn_sub (Y p : Lp ℝ 2 (P.prod Q)) (Y p' : Lp ℝ 2 (P.prod Q))]
      with z hz hz' hsub
    change ((Y p : Lp ℝ 2 (P.prod Q)) - (Y p' : Lp ℝ 2 (P.prod Q))) z = _
    dsimp only [D]
    rw [hsub, Pi.sub_apply, hz, hz', sub_mul]
  -- Each section is the same random variable times a deterministic kernel difference.
  have hsection (q : ℝ × ℝ) :
      eLpNorm (fun ω => D q * V q ω) (ENNReal.ofReal r) P ^ 2 ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (D q ^ 2 * Real.exp (2 * σ.1 * θ * q.2)) := by
    by_cases h : 0 < q.1 ∧ 0 < σ.1 * q.2 ∧ q.1 ≤ T
    · let s : halfLineInterior σ :=
        ⟨⟨q, h.1.le, h.2.1.le, fun e => h.1.ne' (congrArg Prod.fst e)⟩, h.1, h.2.1⟩
      change eLpNorm (D q • V q) _ P ^ 2 ≤ _
      dsimp only [V]
      rw [dite_eq_left ⟨h.1, h.2.1⟩, eLpNorm_const_smul, mul_pow, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [mul_left_comm (C : ℝ≥0∞)]
      exact mul_le_mul' le_rfl (hC s h.2.2)
    · have hz : D q = 0 := by
        dsimp only [D, killedWalshKernel]
        rw [dite_eq_right (fun hh => h ⟨hh.1.1, hh.2, hh.1.2.le.trans hp⟩),
          dite_eq_right (fun hh => h ⟨hh.1.1, hh.2, hh.1.2.le.trans hp'⟩), sub_self]
      have he : (fun ω => D q * V q ω) = (0 : Ω → ℝ) := by
        funext ω
        rw [hz, zero_mul]
        rfl
      rw [he, eLpNorm_zero, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact bot_le
  have hnorm : walshMNormSq P (ENNReal.ofReal r) (Y p - Y p') ≤
      (C : ℝ≥0∞) * (∫⁻ q, ENNReal.ofReal (D q ^ 2 * Real.exp (2 * σ.1 * θ * q.2)) ∂Q) := by
    change walshMNormSq P (ENNReal.ofReal r)
      ((Y p - Y p' : walshDomain P 0 (noiseFiltration P W 0)) : Lp ℝ 2 (P.prod Q)) ≤ _
    rw [walshMNormSq_congr_ae P _ _ _ hD, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono hsection
  have hnormFin := hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)
  have hread := walsh_readout_moment_le_of_mixedNorm P W hW J hJ r hr (Y p - Y p') hnormFin
  have heq := ((hJY p).sub (hJY p')).trans (Lp.coeFn_sub (J (Y p)) (J (Y p'))).symm
  rw [← map_sub] at heq
  change eLpNorm ((fun ω => U p ω - f p) - fun ω => U p' ω - f p') _ P ^ 2 ≤ _
  rw [eLpNorm_congr_ae heq]
  change _ ≤ _ * (∫⁻ q, ENNReal.ofReal (D q ^ 2 * Real.exp (2 * σ.1 * θ * q.2)) ∂Q)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hM, mul_assoc]
  exact hread.trans (mul_le_mul' le_rfl hnorm)

end PathLaws.KS

end
