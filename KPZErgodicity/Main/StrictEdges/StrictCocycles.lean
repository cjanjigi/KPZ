module

public import KPZErgodicity.Main.StrictEdges.StrictGreenPropagation
import KPZErgodicity.Main.StrictEdges.BackwardKernelExistence
import PathLaws.Measure.OrderedQuantile
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Set Filter

-- The Green kernel is continuous in the earlier spatial coordinate.
private theorem continuous_green_source (z : GreensCDRP.NormalizedGreenFunction)
    (r t x : ℝ) (hrt : r < t) :
    Continuous (fun w => AppendixC.green z r w t x hrt) :=
  (GreensCDRP.sheGreen z 1).continuous.comp
    (show Continuous (fun w : ℝ => (⟨(r,w,t,x), hrt⟩ :
      GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)

-- In L-char the backward law cancels the denominator in the Green ratio.
private theorem backward_kernel_ratio_expectation (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t x y : ℝ) (hrt : r < t)
    (Q : ProbabilityMeasure ℝ) (hQ : is_busemann_backward_kernel z b lam sig r t hrt x Q)
    (hrec : let f := signedRecoveryIntegrand z (b lam sig) t x r t y hrt
      Integrable f ∧ Real.exp (b lam sig ((t,x),(t,y))) = ∫ w, f w) :
    let R := fun w => AppendixC.green z r w t y hrt / AppendixC.green z r w t x hrt
    Integrable R (Q : Measure ℝ) ∧ (∫ w, R w ∂(Q : Measure ℝ)) =
      Real.exp (b lam sig ((t,x),(t,y))) := by
  dsimp only
  let d := busemannBackwardDensity z b lam sig r t hrt x
  let R := fun w => AppendixC.green z r w t y hrt / AppendixC.green z r w t x hrt
  have hd : AEMeasurable (fun w => ENNReal.ofReal (d w)) volume :=
    hQ.1.aemeasurable.ennreal_ofReal
  have hfinite : ∀ᵐ w ∂volume, ENNReal.ofReal (d w) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hcancel (w : ℝ) : (ENNReal.ofReal (d w)).toReal • R w =
      signedRecoveryIntegrand z (b lam sig) t x r t y hrt w := by
    have hpos := strict_green_positive z hz r t hrt w x
    have hdnonneg : 0 ≤ d w := mul_nonneg hpos.le (Real.exp_pos _).le
    rw [ENNReal.toReal_ofReal hdnonneg, smul_eq_mul]
    change (AppendixC.green z r w t x hrt * Real.exp (b lam sig ((t,x),(r,w)))) *
        (AppendixC.green z r w t y hrt / AppendixC.green z r w t x hrt) =
      AppendixC.green z r w t y hrt * Real.exp (b lam sig ((t,x),(r,w)))
    rw [mul_comm (AppendixC.green z r w t x hrt), mul_assoc, mul_div_cancel₀ _ hpos.ne',
      mul_comm]
  -- Transport both integrability and the integral through the density measure.
  change Integrable R (Q : Measure ℝ) ∧ (∫ w, R w ∂(Q : Measure ℝ)) = _
  rw [hQ.2, integrable_withDensity_iff_integrable_smul₀' hd hfinite,
    integral_withDensity_eq_integral_toReal_smul₀ hd hfinite]
  rw [funext hcancel]
  exact ⟨hrec.1, hrec.2.symm⟩

/-- The backward-kernel quantile coupling in `L-char` (i) and KE54 gives strictly
ordered spatial increments for two distinct ordered cocycles. -/
theorem strict_ordered_cocycles (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b₀ b₁ : ContinuousCocycle)
    (hadd₀ : ∀ p q v, b₀ (p,q) + b₀ (q,v) = b₀ (p,v))
    (hadd₁ : ∀ p q v, b₁ (p,q) + b₁ (q,v) = b₁ (p,v))
    (hrec₀ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₀ s x r t y hrt) ∧
      Real.exp (b₀ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₀ s x r t y hrt w)
    (hrec₁ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₁ s x r t y hrt) ∧
      Real.exp (b₁ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₁ s x r t y hrt w)
    (horder : ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) ≤ b₁ ((t,x),(t,y)))
    (hne : b₀ ≠ b₁) :
    ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) < b₁ ((t,x),(t,y)) := by
  classical
  -- Choose an edge on which the two maps differ.
  have hw : ∃ p : (ℝ × ℝ) × (ℝ × ℝ), b₀ p ≠ b₁ p := by
    by_contra h
    apply hne
    ext p
    exact not_exists.mp h p |> not_not.mp
  obtain ⟨⟨p,q⟩, hpq⟩ := hw
  intro t x y hxy
  -- Assume equality on the ordered terminal edge as in L-char.
  refine lt_of_le_of_ne (horder t x y hxy) ?_
  intro heq
  let r := min t (min p.1 q.1) - 1
  have hrt : r < t := by dsimp [r]; linarith [min_le_left t (min p.1 q.1)]
  have hrp : r < p.1 := by
    dsimp [r]; linarith [min_le_right t (min p.1 q.1), min_le_left p.1 q.1]
  have hrq : r < q.1 := by
    dsimp [r]; linarith [min_le_right t (min p.1 q.1), min_le_right p.1 q.1]
  -- Equality at the earlier time would propagate to both witness endpoints.
  have hdiff : ∃ u, b₀ ((r,0),(r,u)) ≠ b₁ ((r,0),(r,u)) := by
    by_contra h
    have heq : ∀ u, b₀ ((r,0),(r,u)) = b₁ ((r,0),(r,u)) := by
      intro u
      exact not_not.mp (not_exists.mp h u)
    have hanchor (v : ℝ × ℝ) (hrv : r < v.1) :
        b₀ ((r,0),v) = b₁ ((r,0),v) := by
      apply Real.exp_injective
      rw [(hrec₀ r 0 r v.1 v.2 hrv).2, (hrec₁ r 0 r v.1 v.2 hrv).2]
      apply integral_congr_ae
      filter_upwards with u
      unfold signedRecoveryIntegrand
      rw [heq u]
    have hp := hanchor p hrp
    have hq := hanchor q hrq
    have ha := hadd₀ (r,0) p q
    have hb := hadd₁ (r,0) p q
    exact hpq (by linarith)
  -- Package the two cocycles at slopes zero and one, constant in the sign.
  let b : SignedCocycle := fun lam _ => if lam = 0 then b₀ else b₁
  have hpos : (0 : ℝ) < 1 := zero_lt_one
  have hb₀ : ∀ sig : BusemannSign, b 0 sig = b₀ := fun _ => ite_eq_left rfl
  have hb₁ : ∀ sig : BusemannSign, b 1 sig = b₁ := fun _ => ite_eq_right hpos.ne'
  have ha (lam : ℝ) (sig : BusemannSign) (p q v : ℝ × ℝ) :
      b lam sig (p,q) + b lam sig (q,v) = b lam sig (p,v) := by
    by_cases h : lam = 0
    · simpa only [b, ite_eq_left h] using hadd₀ p q v
    · simpa only [b, ite_eq_right h] using hadd₁ p q v
  -- Diagonal recovery gives the two backward kernel laws at the terminal point.
  have hx₀ := hrec₀ t x r t x hrt
  have hx₁ := hrec₁ t x r t x hrt
  obtain ⟨Q₀, hQ₀⟩ := (busemann_backward_kernel_exists_unique z hz b 0 .plus r t x hrt
    (ha 0 .plus) (by rw [hb₀ .plus]; exact ⟨hx₀.1, hx₀.2 ▸ Real.exp_pos _, hx₀.2⟩)).exists
  obtain ⟨Q₁, hQ₁⟩ := (busemann_backward_kernel_exists_unique z hz b 1 .minus r t x hrt
    (ha 1 .minus) (by rw [hb₁ .minus]; exact ⟨hx₁.1, hx₁.2 ▸ Real.exp_pos _, hx₁.2⟩)).exists
  -- Apply the deterministic CDF comparison used by busemann_backward_kernel_order_provider.
  -- Each pair of signs uses the same law because the adapter ignores the sign.
  have hcdf (a : ℝ) : cdf Q₁ a ≤ cdf Q₀ a := by
    have horder' (_ : (0 : ℝ) < 1) (u v : ℝ) (huv : u < v) :
        b 0 .minus ((r,u),(r,v)) ≤ b 0 .plus ((r,u),(r,v)) ∧
        b 0 .plus ((r,u),(r,v)) ≤ b 1 .minus ((r,u),(r,v)) ∧
        b 1 .minus ((r,u),(r,v)) ≤ b 1 .plus ((r,u),(r,v)) := by
      simp only [hb₀, hb₁]
      exact ⟨le_rfl, horder r u v huv, le_rfl⟩
    exact (busemann_backward_kernel_slope_cdf z hz b 0 1 hpos r t hrt
      (fun lam sig _ => ha lam sig) horder' x Q₀ Q₀ Q₁ Q₁ hQ₀ hQ₀ hQ₁ hQ₁ a).2.1
  -- The two quantiles share an interior uniform level and push it to their kernel laws.
  let U := volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)
  let X₀ := PathLaws.orderedQuantile (Q₀ : Measure ℝ)
  let X₁ := PathLaws.orderedQuantile (Q₁ : Measure ℝ)
  have hmeas (Q : ProbabilityMeasure ℝ) :
      Measurable (PathLaws.orderedQuantile (Q : Measure ℝ)) :=
    (PathLaws.measurable_orderedQuantile (Kernel.const Unit (Q : Measure ℝ))).comp
      (show Measurable (fun u : Ioo (0 : ℝ) 1 => ((), u)) from
        measurable_const.prodMk measurable_id)
  have hmap₀ : U.map X₀ = (Q₀ : Measure ℝ) := PathLaws.map_orderedQuantile _
  have hmap₁ : U.map X₁ = (Q₁ : Measure ℝ) := PathLaws.map_orderedQuantile _
  have hX (u : Ioo (0 : ℝ) 1) : X₀ u ≤ X₁ u :=
    PathLaws.orderedQuantile_le_of_cdf_le _ _ hcdf u
  -- The crossing inequality is strict at distinct spatial points.
  let R := fun w => AppendixC.green z r w t y hrt / AppendixC.green z r w t x hrt
  have hR : StrictMono R := by
    intro v w hvw
    apply (div_lt_div_iff₀ (strict_green_positive z hz r t hrt v x)
      (strict_green_positive z hz r t hrt w x)).2
    have hcross := strict_green_determinant z hz r t hrt v w x y hvw hxy
    simpa only [mul_comm (AppendixC.green z r w t y hrt)] using sub_pos.mp hcross
  -- Recovery identifies the expectations and supplies their integrability.
  obtain ⟨hi₀, he₀⟩ := backward_kernel_ratio_expectation z hz b 0 .plus r t x y hrt Q₀ hQ₀
    (by rw [hb₀ .plus]; exact hrec₀ t x r t y hrt)
  obtain ⟨hi₁, he₁⟩ := backward_kernel_ratio_expectation z hz b 1 .minus r t x y hrt Q₁ hQ₁
    (by rw [hb₁ .minus]; exact hrec₁ t x r t y hrt)
  have hpull (Q : ProbabilityMeasure ℝ) (hI : Integrable R (Q : Measure ℝ))
      (hmap : U.map (PathLaws.orderedQuantile (Q : Measure ℝ)) = Q) :
      Integrable (R ∘ PathLaws.orderedQuantile (Q : Measure ℝ)) U ∧
      (∫ u, R (PathLaws.orderedQuantile (Q : Measure ℝ) u) ∂U) =
        ∫ w, R w ∂(Q : Measure ℝ) := by
    rw [← hmap] at hI
    exact ⟨hI.comp_measurable (hmeas Q), (integral_map (hmeas Q).aemeasurable
      hI.aestronglyMeasurable).symm.trans
        (congrArg (fun μ : Measure ℝ => ∫ w, R w ∂μ) hmap)⟩
  obtain ⟨hI₀, hE₀⟩ := hpull Q₀ hi₀ hmap₀
  obtain ⟨hI₁, hE₁⟩ := hpull Q₁ hi₁ hmap₁
  -- Equality on the terminal edge forces the ordered ratio evaluations to agree a.e.
  have hE : (∫ u, R (X₀ u) ∂U) = ∫ u, R (X₁ u) ∂U := by
    rw [hE₀, hE₁, he₀, he₁, hb₀ .plus, hb₁ .minus, heq]
  have hratio : R ∘ X₀ =ᵐ[U] R ∘ X₁ :=
    (integral_eq_iff_of_ae_le hI₀ hI₁
      (Eventually.of_forall fun u => hR.monotone (hX u))).mp hE
  -- Strictness gives equality of the sampled points and hence of their laws.
  have hXeq : X₀ =ᵐ[U] X₁ := hratio.mono fun _ hu => hR.injective hu
  have hQeq : (Q₀ : Measure ℝ) = (Q₁ : Measure ℝ) :=
    hmap₀.symm.trans ((Measure.map_congr hXeq).trans hmap₁)
  -- Equal measures have equal continuous densities, so cancel the common Green factor.
  let d₀ := busemannBackwardDensity z b 0 .plus r t hrt x
  let d₁ := busemannBackwardDensity z b 1 .minus r t hrt x
  have hcont (lam : ℝ) (sig : BusemannSign) :
      Continuous (busemannBackwardDensity z b lam sig r t hrt x) :=
    (continuous_green_source z r t x hrt).mul
      (Real.continuous_exp.comp ((b lam sig).continuous.comp (by fun_prop)))
  have hd : (fun w => ENNReal.ofReal (d₀ w)) =ᵐ[volume]
      (fun w => ENNReal.ofReal (d₁ w)) :=
    (withDensity_eq_iff_of_sigmaFinite hQ₀.1.aemeasurable.ennreal_ofReal
      hQ₁.1.aemeasurable.ennreal_ofReal).mp (hQ₀.2.symm.trans (hQeq.trans hQ₁.2))
  have hdpos (lam : ℝ) (sig : BusemannSign) (w : ℝ) :
      0 ≤ busemannBackwardDensity z b lam sig r t hrt x w :=
    mul_nonneg (strict_green_positive z hz r t hrt w x).le (Real.exp_pos _).le
  have hdreal : d₀ =ᵐ[volume] d₁ := by
    filter_upwards [hd] with w hw
    exact (ENNReal.ofReal_eq_ofReal_iff (hdpos 0 .plus w) (hdpos 1 .minus w)).mp hw
  have hdeq := (Continuous.ae_eq_iff_eq volume (hcont 0 .plus) (hcont 1 .minus)).mp hdreal
  have hback (w : ℝ) : b₀ ((t,x),(r,w)) = b₁ ((t,x),(r,w)) := by
    have h := congrFun hdeq w
    change AppendixC.green z r w t x hrt * Real.exp (b 0 .plus ((t,x),(r,w))) =
      AppendixC.green z r w t x hrt * Real.exp (b 1 .minus ((t,x),(r,w))) at h
    rw [hb₀ .plus, hb₁ .minus] at h
    exact Real.exp_injective (mul_left_cancel₀ (strict_green_positive z hz r t hrt w x).ne' h)
  -- Additivity now identifies the earlier profiles, contradicting the restart witness.
  obtain ⟨u, hu⟩ := hdiff
  apply hu
  linarith only [hback 0, hback u, hadd₀ (t,x) (r,0) (r,u), hadd₁ (t,x) (r,0) (r,u)]

/-- For `L-char` (i) with KE54, cocycle additivity turns
`strict_ordered_cocycles` into a strict comparison for reversed endpoints. -/
theorem strict_ordered_cocycles_reverse (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b₀ b₁ : ContinuousCocycle)
    (hadd₀ : ∀ p q v, b₀ (p,q) + b₀ (q,v) = b₀ (p,v))
    (hadd₁ : ∀ p q v, b₁ (p,q) + b₁ (q,v) = b₁ (p,v))
    (hrec₀ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₀ s x r t y hrt) ∧
      Real.exp (b₀ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₀ s x r t y hrt w)
    (hrec₁ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₁ s x r t y hrt) ∧
      Real.exp (b₁ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₁ s x r t y hrt w)
    (horder : ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) ≤ b₁ ((t,x),(t,y)))
    (hne : b₀ ≠ b₁) :
    ∀ t x y : ℝ, y < x → b₁ ((t,x),(t,y)) < b₀ ((t,x),(t,y)) := by
  intro t x y hyx
  have h := strict_ordered_cocycles z hz b₀ b₁ hadd₀ hadd₁ hrec₀ hrec₁ horder hne t y x hyx
  have h₀ := hadd₀ (t,y) (t,x) (t,y)
  have h₁ := hadd₁ (t,y) (t,x) (t,y)
  have hz₀ := hadd₀ (t,y) (t,y) (t,y)
  have hz₁ := hadd₁ (t,y) (t,y) (t,y)
  linarith

end KPZErgodicity
