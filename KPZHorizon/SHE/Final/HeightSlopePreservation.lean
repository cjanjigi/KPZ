module

public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZHorizon.Frozen.SHE.InvariantHeight.HeightSlopeState
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightEvolution
public import GreensCDRP.Noise.SpaceTimeNoise
import GaussianAnalysis.HeatKernel.ExponentialQuartic
import GreensCDRP.Continuity.Provider.RnPolynomialBounds
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.KPZ.Provider.SlopeConservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Order.CompletePartialOrder


/-! The Cole–Hopf map and the slope condition for the pinned KPZ height. -/

@[expose] public section

open Filter MeasureTheory PathLaws.Queues KPZErgodicity KPZErgodicity.AppendixC
open scoped Topology NNReal ENNReal

namespace KPZHorizon

private theorem scaled_limsup_lt {α : Type*} (l : Filter α) (u : α → ℝ)
    {β lam : ℝ} (hβ : 0 < β)
    (h : limsup (fun x => (u x : EReal)) l < (lam : EReal)) :
    limsup (fun x => ((β * u x : ℝ) : EReal)) l < ((β * lam : ℝ) : EReal) := by
  -- A real threshold between the extended limsup and the prescribed slope persists eventually.
  obtain ⟨c, hc, hcl⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have he : ∀ᶠ x in l, ((β * u x : ℝ) : EReal) ≤ ((β * c : ℝ) : EReal) := by
    filter_upwards [eventually_lt_of_limsup_lt hc] with x hx
    exact EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp hx).le hβ.le)
  exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt
    (EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hcl) hβ))

private theorem scaled_limsup_nonpos {α : Type*} (l : Filter α) (u : α → ℝ)
    {β : ℝ} (hβ : 0 < β) (h : limsup (fun x => (u x : EReal)) l ≤ 0) :
    limsup (fun x => ((β * u x : ℝ) : EReal)) l ≤ 0 := by
  -- Every positive threshold reduces to a positive threshold for the original quotient.
  apply (limsup_le_iff').mpr
  intro y hy
  obtain ⟨c, hc, hcy⟩ := EReal.exists_between_coe_real hy
  have hdiv : (0 : EReal) < ((c / β : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (div_pos (EReal.coe_lt_coe_iff.mp hc) hβ)
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hdiv)] with x hx
  apply le_trans _ hcy.le
  exact EReal.coe_le_coe_iff.mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ hβ).mp (EReal.coe_lt_coe_iff.mp hx) |>.le)

/-- Exponentiating the height takes H `eqn:SHE_drift_cond_intro` to the
positive static class of `eqn:SHE_drift_cond`. -/
theorem exp_height_static_class
    (β : PositiveTemperature) (lam : ℝ) (F : C(ℝ, ℝ)) (hF : height_drift_condition F lam) :
    (fun x => (⟨Real.exp (β.1 * F x), Real.exp_pos _⟩ : AppendixC.PositiveReal)) ∈
      sheStaticInitialDataClass (β.1 * lam) := by
  -- The logarithm of the positive profile is the continuous scaled height.
  let g : ℝ → PositiveReal := fun x => ⟨Real.exp (β.1 * F x), Real.exp_pos _⟩
  have hlog (x : ℝ) : Real.log (g x : ℝ) = β.1 * F x := Real.log_exp _
  have hcont : Continuous (fun x : ℝ => β.1 * F x) := continuous_const.mul F.continuous
  change g ∈ staticInitialDataClass (β.1 * lam)
  refine ⟨(Real.continuous_exp.comp hcont).measurable.subtype_mk, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨M, hM⟩ := hK.bddAbove_image hcont.continuousOn
    exact ⟨M, fun x hx => (hlog x).trans_le (hM ⟨x, hx, rfl⟩)⟩
  -- Multiplication by β preserves the exact limits and the strict upper bounds.
  · intro hlam
    obtain ⟨hopp, hlim⟩ := hF.1 ((mul_pos_iff_of_pos_left β.2).mp hlam)
    unfold g1
    simp only [hlog, mul_div_assoc]
    exact ⟨scaled_limsup_lt _ _ β.2 hopp, hlim.const_mul β.1⟩
  · intro hlam
    obtain ⟨hlim, hopp⟩ := hF.2.1 (show lam < 0 by nlinarith only [hlam, β.2])
    unfold g2
    simp only [hlog, mul_div_assoc, abs_mul, abs_of_pos β.2]
    exact ⟨hlim.const_mul β.1, scaled_limsup_lt _ _ β.2 hopp⟩
  · intro hlam
    have hz : lam = 0 := (mul_eq_zero.mp hlam).resolve_left β.2.ne'
    unfold g3
    simp only [hlog, mul_div_assoc]
    exact scaled_limsup_nonpos _ _ β.2 (hF.2.2 hz)

private theorem affine_upper_envelope (f : C(ℝ, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : ∀ᶠ x : NegativeReal in negativeInfinity, f x / |(x : ℝ)| ≤ a)
    (hright : ∀ᶠ x : PositiveReal in positiveInfinity, f x / (x : ℝ) ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, f x ≤ M + max (-a * x) (b * x) := by
  obtain ⟨L, hL⟩ := eventually_atBot.mp (eventually_comap.mp hleft)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hright)
  let T := max |L| |R| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hLt : -T ≤ L := by
    dsimp [T]
    linarith only [le_max_left |L| |R|, neg_le_abs L]
  have hRt : R ≤ T := by
    dsimp [T]
    linarith only [le_max_right |L| |R|, le_abs_self R]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (-T) T) f.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hmax : 0 ≤ max (-a * x) (b * x) := by
    rcases le_total x 0 with hx | hx
    · exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hx).trans (le_max_left _ _)
    · exact (mul_nonneg hb hx).trans (le_max_right _ _)
  by_cases hxL : x < -T
  · have hx : x < 0 := hxL.trans (neg_lt_zero.mpr hT)
    have hf := (div_le_iff₀ (abs_pos.mpr hx.ne)).mp (hL x (hxL.le.trans hLt) ⟨x, hx⟩ rfl)
    change f x ≤ a * |x| at hf
    rw [abs_of_neg hx, show a * -x = -a * x by ring] at hf
    exact hf.trans ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right M 0)))
  · by_cases hxR : T < x
    · have hx := hT.trans hxR
      have hf := (div_le_iff₀ hx).mp (hR x (hRt.trans hxR.le) ⟨x, hx⟩ rfl)
      exact hf.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_right M 0)))
    · exact (hM ⟨x, ⟨le_of_not_gt hxL, le_of_not_gt hxR⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right hmax))

private theorem affine_majorant_slopes (β : PositiveTemperature) (M : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun x : ℝ => β.1 * (M + max (-a * x) (b * x))) ∈
      GreensCDRP.asymptoticSlopeClass (-(β.1 * a)) (β.1 * b) := by
  let f := fun x : ℝ => β.1 * (M + max (-a * x) (b * x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  refine ⟨hc.measurable, fun R => ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (-R) R)
      hc.abs.continuousOn
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  · have hh := ((tendsto_inv_atBot_zero.const_mul (β.1 * M)).add_const (-(β.1 * a)))
    rw [mul_zero, zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hx' : b * x ≤ -a * x :=
      (mul_nonpos_of_nonneg_of_nonpos hb hx.le).trans (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr ha) hx.le)
    change β.1 * M * x⁻¹ + -(β.1 * a) = β.1 * (M + max (-a * x) (b * x)) / x
    rw [max_eq_left hx']
    field_simp [hx.ne]
  · have hh := ((tendsto_inv_atTop_zero.const_mul (β.1 * M)).add_const (β.1 * b))
    rw [mul_zero, zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx' : -a * x ≤ b * x :=
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hx.le).trans (mul_nonneg hb hx.le)
    change β.1 * M * x⁻¹ + β.1 * b = β.1 * (M + max (-a * x) (b * x)) / x
    rw [max_eq_right hx']
    field_simp [hx.ne']

private theorem unit_interval_mass_lower
    (t : ℝ) (ht : 0 < t) (β : PositiveTemperature) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (C : ℝ) (hC : 0 < C) (hk : ∀ x y : ℝ,
      C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ k x y)
    (hI : ∀ x : ℝ, Integrable (fun y : ℝ => GreensCDRP.heat t (x - y) *
      k x y * Real.exp (β.1 * f y))) (a δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, (∀ y ∈ Set.Icc x (x + 1), a * |y| ≤ f y) →
      c * Real.exp ((β.1 * a - 2 * δ) * |x|) ≤
        ∫ y : ℝ, GreensCDRP.heat t (x - y) * k x y * Real.exp (β.1 * f y) := by
  -- Absorb the reciprocal quartic into exponentials with rate δ at each endpoint.
  obtain ⟨D, hD, hDb⟩ := GaussianAnalysis.exists_quartic_le_exp_abs_mul hδ
  let h := GreensCDRP.heat t 1
  have hh : 0 < h := GreensCDRP.HeatKernel.heat_pos ht 1
  let c := h * C⁻¹ * D⁻¹ * Real.exp (-(δ + β.1 * |a|))
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, fun x htail => ?_⟩
  let w := c * Real.exp ((β.1 * a - 2 * δ) * |x|)
  let I := Set.Icc x (x + 1)
  have hpoint (y : ℝ) (hy : y ∈ I) :
      w ≤ GreensCDRP.heat t (x - y) * k x y * Real.exp (β.1 * f y) := by
    have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have hyx : |y - x| ≤ 1 := by rwa [abs_sub_comm]
    have habs : |y| ≤ |x| + 1 :=
      (by simpa only [sub_add_cancel] using abs_add_le (y - x) x : |y| ≤ |y - x| + |x|).trans
        (by linarith only [hyx])
    -- On the unit interval the heat kernel is at least its value at displacement one.
    have hheat : h ≤ GreensCDRP.heat t (x - y) := by
      dsimp only [h]
      rw [GreensCDRP.HeatKernel.heat_eq_of_pos ht, GreensCDRP.HeatKernel.heat_eq_of_pos ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [one_pow, neg_le_neg_iff, sq_le_one_iff_abs_le_one] using hxy
    have hpoly : 0 < 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) := by positivity
    have hinv : D⁻¹ * Real.exp (-δ * |x|) * Real.exp (-δ * |y|) ≤
        (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ := by
      simp only [neg_mul, Real.exp_neg, ← mul_inv]
      exact inv_anti₀ hpoly (hDb x y)
    have hk' : C⁻¹ * (D⁻¹ * Real.exp (-δ * |x|) * Real.exp (-δ * |y|)) ≤ k x y :=
      (mul_le_mul_of_nonneg_left hinv (by positivity)).trans (hk x y)
    have hdiff : abs (abs y - abs x) ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub y x).trans hyx
    have hf : a * |x| - |a| ≤ f y := by
      have hh' : a * (|x| - |y|) ≤ |a| := calc
        _ ≤ |a * (|x| - |y|)| := le_abs_self _
        _ = |a| * abs (abs y - abs x) := by rw [abs_mul, abs_sub_comm]
        _ ≤ |a| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff (abs_nonneg a)
      linarith only [hh', htail y hy]
    have he : (β.1 * a - 2 * δ) * |x| - (δ + β.1 * |a|) ≤
        -δ * |x| + -δ * |y| + β.1 * f y := by
      have hm := mul_le_mul_of_nonneg_left hf β.2.le
      have hd := mul_le_mul_of_nonneg_left habs hδ.le
      nlinarith only [hm, hd]
    calc
      w = (h * C⁻¹ * D⁻¹) *
          Real.exp ((β.1 * a - 2 * δ) * |x| - (δ + β.1 * |a|)) := by
        dsimp only [w, c]
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        ring
      _ ≤ (h * C⁻¹ * D⁻¹) * Real.exp (-δ * |x| + -δ * |y| + β.1 * f y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
      _ = h * (C⁻¹ * (D⁻¹ * Real.exp (-δ * |x|) * Real.exp (-δ * |y|))) *
          Real.exp (β.1 * f y) := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hheat hk' (by positivity)
          (GreensCDRP.HeatKernel.heat_nonneg _ _)) (Real.exp_pos _).le
  have hnonneg : ∀ᵐ y ∂(volume : Measure ℝ),
      0 ≤ GreensCDRP.heat t (x - y) * k x y * Real.exp (β.1 * f y) :=
    Eventually.of_forall fun y =>
      mul_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_nonneg _ _)
        ((show 0 ≤ C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ by positivity).trans
           (hk x y))) (Real.exp_pos _).le
  have hIv : volume I = 1 := by
    dsimp only [I]
    simp only [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  -- Integrate the pointwise lower bound over the interval of volume one.
  have hIfinite : volume I ≠ ∞ := hIv.symm ▸ ENNReal.one_ne_top
  have hmono :=
    setIntegral_ge_of_const_le_real measurableSet_Icc hIfinite hpoint (hI x).integrableOn
  rw [measureReal_def, hIv, ENNReal.toReal_one, mul_one] at hmono
  exact hmono.trans (setIntegral_le_integral (hI x) hnonneg)

private theorem neg_abs_tendsto :
    Tendsto (fun x : NegativeReal => |(x : ℝ)|) negativeInfinity atTop := by
  have hv : Tendsto (fun x : NegativeReal => (x : ℝ)) negativeInfinity atBot := tendsto_comap
  exact (tendsto_neg_atBot_atTop.comp hv).congr' (Eventually.of_forall
    fun x => (abs_of_neg x.2).symm)

private theorem pos_abs_tendsto :
    Tendsto (fun x : PositiveReal => |(x : ℝ)|) positiveInfinity atTop := by
  have hv : Tendsto (fun x : PositiveReal => (x : ℝ)) positiveInfinity atTop := tendsto_comap
  exact hv.congr' (Eventually.of_forall fun x => (abs_of_pos x.2).symm)

private theorem normalized_upper_eventually {α : Type*} (l : Filter α) (x : α → ℝ)
    (habs : Tendsto (fun n => |x n|) l atTop)
    (β : PositiveTemperature) (U A D : ℝ → ℝ) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (hA : ∀ y, 0 < A y) (hAD : ∀ y, A y ≤ D y)
    (hU : ∀ y, U y = Real.log (A y / A₀) / β.1) (a b : ℝ) (hab : a < b)
    (hlim : Tendsto (fun n => Real.log (D (x n)) / |x n|) l (𝓝 (β.1 * a))) :
    ∀ᶠ n in l, U (x n) / |x n| < b := by
  have hsmall : Tendsto (fun n => Real.log A₀ / |x n|) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp habs).const_mul (Real.log A₀)
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using h
  have h := (hlim.sub hsmall).div_const β.1
  rw [sub_zero, mul_div_cancel_left₀ _ β.2.ne'] at h
  filter_upwards [h.eventually (gt_mem_nhds hab),
    habs.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hpos
  have hlog := Real.log_le_log (hA (x n)) (hAD (x n))
  calc
    _ = (Real.log (A (x n)) / |x n| - Real.log A₀ / |x n|) / β.1 := by
      rw [hU, Real.log_div (hA _).ne' hA₀.ne', ← sub_div, div_div, div_div, mul_comm β.1]
    _ ≤ (Real.log (D (x n)) / |x n| - Real.log A₀ / |x n|) / β.1 :=
      div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hlog hpos.le) _)
        β.2.le
    _ < b := hn

private theorem normalized_lower_eventually {α : Type*} (l : Filter α) (x : α → ℝ)
    (habs : Tendsto (fun n => |x n|) l atTop) (β : PositiveTemperature)
    (U A : ℝ → ℝ) (A₀ : ℝ) (hA₀ : 0 < A₀) (hA : ∀ y, 0 < A y)
    (hU : ∀ y, U y = Real.log (A y / A₀) / β.1)
    (b d c : ℝ) (hc : 0 < c) (hbd : β.1 * b < d)
    (hM : ∀ᶠ n in l, c * Real.exp (d * |x n|) ≤ A (x n)) :
    ∀ᶠ n in l, b < U (x n) / |x n| := by
  have hsmall : Tendsto (fun n => (Real.log c - Real.log A₀) / |x n|) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp habs).const_mul (Real.log c - Real.log A₀)
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using h
  have hlim := (hsmall.add_const d).div_const β.1
  rw [zero_add] at hlim
  have hb : b < d / β.1 := (lt_div_iff₀ β.2).mpr (by rwa [mul_comm])
  filter_upwards [hM, hlim.eventually (lt_mem_nhds hb),
    habs.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hlt hpos
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hn
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  calc
    b < ((Real.log c - Real.log A₀) / |x n| + d) / β.1 := hlt
    _ = ((Real.log c + d * |x n|) - Real.log A₀) / |x n| / β.1 := by
      field_simp [hpos.ne']
      ring
    _ ≤ (Real.log (A (x n)) - Real.log A₀) / |x n| / β.1 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (sub_le_sub_right hlog _) hpos.le) β.2.le
    _ = U (x n) / |x n| := by
      rw [hU, Real.log_div (hA _).ne' hA₀.ne', div_div, div_div, mul_comm β.1]

private theorem nonnegative_slack {α : Type*} (l : Filter α) (u : α → ℝ) {a : ℝ}
    (ha : 0 < a) (h : limsup (fun x => (u x : EReal)) l < (a : EReal)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < a ∧ ∀ᶠ x in l, u x ≤ c := by
  obtain ⟨c, hc, hca⟩ := EReal.lt_iff_exists_real_btwn.mp h
  refine ⟨max c 0, le_max_right _ _, max_lt (EReal.coe_lt_coe_iff.mp hca) ha, ?_⟩
  exact (eventually_lt_of_limsup_lt hc).mono fun _ hx =>
    (EReal.coe_lt_coe_iff.mp hx).le.trans (le_max_left _ _)

private theorem ray_tendsto_of_comparisons {α : Type*} (l : Filter α) (f U : α → ℝ) {a : ℝ}
    (ha : 0 < a) (hf : Tendsto f l (𝓝 a))
    (hupper : ∀ c : ℝ, 0 ≤ c → (∀ᶠ x in l, f x ≤ c) →
      ∀ d : ℝ, c < d → ∀ᶠ x in l, U x < d)
    (hlower : ∀ c : ℝ, (∀ᶠ x in l, c ≤ f x) →
      ∀ d : ℝ, d < c → ∀ᶠ x in l, d < U x) :
    Tendsto U l (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro d hd
    obtain ⟨c, hdc, hca⟩ := exists_between hd
    exact hlower c ((hf.eventually (lt_mem_nhds hca)).mono fun _ hx => hx.le) d hdc
  · intro d hd
    obtain ⟨c, hac, hcd⟩ := exists_between hd
    exact hupper c (ha.le.trans hac.le)
      ((hf.eventually (gt_mem_nhds hac)).mono fun _ hx => hx.le) d hcd

private theorem punctured_eventually_of_rays (p : ℝ → Prop)
    (hl : ∀ᶠ x : NegativeReal in negativeInfinity, p x)
    (hr : ∀ᶠ x : PositiveReal in positiveInfinity, p x) :
    ∀ᶠ x : {x : ℝ // x ≠ 0} in comap (fun x => |(x : ℝ)|) atTop, p x := by
  obtain ⟨L, hL⟩ := eventually_atBot.mp (eventually_comap.mp hl)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hr)
  have h := (tendsto_comap : Tendsto (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|)
    (comap (fun x => |(x : ℝ)|) atTop) atTop).eventually
      (eventually_ge_atTop (max |L| |R|))
  filter_upwards [h] with x hx
  rcases lt_or_gt_of_ne x.2 with hn | hp
  · have hLt : (x : ℝ) ≤ L := by
      rw [abs_of_neg hn] at hx
      linarith only [hx, le_max_left |L| |R|, neg_le_abs L]
    exact hL x hLt ⟨x, hn⟩ rfl
  · have hRt : R ≤ (x : ℝ) := by
      rw [abs_of_pos hp] at hx
      exact (le_abs_self R).trans ((le_max_right |L| |R|).trans hx)
    exact hR x hRt ⟨x, hp⟩ rfl
/-- The pinned Cole–Hopf evolution in H `eqn:KPZeqn` preserves the slope
condition `eqn:SHE_drift_cond_intro` used in `thm:Busedrift`. The upper
bound applies GreensCDRP `prop:cons` to an affine majorant. The lower bound
uses GreensCDRP `cor:growth` on the tail with the prescribed limit. -/
theorem height_slope_preservation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
    (ZΩ : GreensCDRP.NormalizedGreenField Ω)
    (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ) :
    ∀ᵐ ω ∂μ, ∀ (F : HeightSlopeState lam) (t : ℝ≥0) (U : Fin k → PinnedPath),
      is_kpz_height_evolution (ZΩ ω) β F.1 t U →
        ∀ i, height_drift_condition (U i).1 (lam i) := by
  -- Take both Green estimates on one event before choosing the input, time, or coordinate.
  filter_upwards [GreensCDRP.Provider.normalizedGreenField_quartic_bounds_ae Ω μ WΩ hWΩ ZΩ hZΩ,
    GreensCDRP.Provider.kpz_height_preserves_asymptotic_slopes_ae Ω μ WΩ hWΩ ZΩ hZΩ]
    with ω hpoly hexact
  intro F t U hevo i
  rcases hevo with ⟨_, rfl⟩ | ⟨ht, V, hV, _, hUlog⟩
  · exact F.2 i
  -- Read the positive unnormalized mass from the same boundary witness at every position.
  let f := (F.1 i).1
  let u := (U i).1
  obtain ⟨A', hread', hA₀, hVform⟩ := hV
  let A (x : ℝ) := A' x i
  have hread (x : ℝ) : GreensCDRP.she_solution_value (ZΩ ω) β.1 0 (t : ℝ) x ht
      (fun y => Real.exp (β.1 * f y)) (A x) := hread' i x
  have hA (x : ℝ) : 0 < A x := (hread x).2.2.2.2.1
  have hU (x : ℝ) : u x = Real.log (A x / A 0) / β.1 := by
    rw [show u x = Real.log (V x i) / β.1 from hUlog x i, hVform x i]
  let K (x y : ℝ) := ZΩ ω (⟨(0, y, (t : ℝ), x), ht.le⟩, β.1)
  have hI (x : ℝ) : Integrable (fun y : ℝ => GreensCDRP.heat t (x - y) *
      K x y * Real.exp (β.1 * f y)) := by
    simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, sub_zero, K] using
      (hread x).2.2.2.1
  have hInt (x : ℝ) : A x = ∫ y : ℝ, GreensCDRP.heat t (x - y) *
      K x y * Real.exp (β.1 * f y) := by
    simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, sub_zero, K] using
      (hread x).2.2.2.2.2.2
  obtain ⟨C, hC, hCbd⟩ := hpoly ((t : ℝ) + 1) (β.1 + 1)
    (by linarith only [ht]) (by linarith only [β.2])
  have hK (x y : ℝ) : C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ K x y :=
    (hCbd 0 y t x β.1 ht.le
      ⟨by linarith only [ht], by linarith only [ht]⟩
      ⟨by linarith only [ht], by linarith⟩
      ⟨by linarith only [β.2], by linarith⟩).1
  -- Upper bounds on both half-lines give an affine envelope with exact slopes.
  have upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hl : ∀ᶠ x : NegativeReal in negativeInfinity, f x / |(x : ℝ)| ≤ a)
      (hr : ∀ᶠ x : PositiveReal in positiveInfinity, f x / (x : ℝ) ≤ b) :
      (∀ d : ℝ, a < d → ∀ᶠ x : NegativeReal in negativeInfinity, u x / |(x : ℝ)| < d) ∧
      (∀ d : ℝ, b < d → ∀ᶠ x : PositiveReal in positiveInfinity, u x / (x : ℝ) < d) := by
    obtain ⟨M, _, hM⟩ := affine_upper_envelope f ha hb hl hr
    let H (y : ℝ) := β.1 * (M + max (-a * y) (b * y))
    let νH := volume.withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (H y)))
    let D (x : ℝ) := (GreensCDRP.superposition (ZΩ ω) β.1 0 t x ht νH).toReal
    have hD := hexact (β.1 * b) (-(β.1 * a)) β.1 H
      (affine_majorant_slopes β M ha hb) 0 t ht
    have hAD (x : ℝ) : A x ≤ D x := by
      have hν : (volume : Measure ℝ).withDensity
          (fun y => ENNReal.ofReal (Real.exp (β.1 * f y))) ≤ νH :=
        withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM y) β.2.le)))
      rw [(hread x).2.2.2.2.2.1]
      exact ENNReal.toReal_mono (hD.1 x).2.1.ne (lintegral_mono' hν le_rfl)
    have hDslope : (fun x => Real.log (D x)) ∈
        GreensCDRP.asymptoticSlopeClass (-(β.1 * a)) (β.1 * b) := hD.2.1
    have hDn : Tendsto (fun x : NegativeReal => Real.log (D x) / |(x : ℝ)|)
        negativeInfinity (𝓝 (β.1 * a)) := by
      have hh := (hDslope.2.2.1.comp (tendsto_comap :
        Tendsto (fun x : NegativeReal => (x : ℝ)) negativeInfinity atBot)).neg
      rw [neg_neg] at hh
      exact hh.congr' (Eventually.of_forall fun x => by
        simp only [Function.comp_def, abs_of_neg x.2, div_neg])
    have hDp : Tendsto (fun x : PositiveReal => Real.log (D x) / |(x : ℝ)|)
        positiveInfinity (𝓝 (β.1 * b)) :=
      (hDslope.2.2.2.comp (tendsto_comap :
        Tendsto (fun x : PositiveReal => (x : ℝ)) positiveInfinity atTop)).congr'
        (Eventually.of_forall fun x => by simp only [Function.comp_def, abs_of_pos x.2])
    refine ⟨fun d hd => normalized_upper_eventually negativeInfinity Subtype.val neg_abs_tendsto
      β u A D (A 0) (hA₀ i) hA hAD hU a d hd hDn, fun d hd => ?_⟩
    exact (normalized_upper_eventually positiveInfinity Subtype.val pos_abs_tendsto
      β u A D (A 0) (hA₀ i) hA hAD hU b d hd hDp).mono
        fun x hx => by rwa [abs_of_pos x.2] at hx
  -- Lower bounds use only the favorable tail on a unit interval next to the terminal point.
  have lower {α : Type} (l : Filter α) (x : α → ℝ)
      (habs : Tendsto (fun n => |x n|) l atTop) (a b : ℝ) (hab : b < a)
      (htail : ∀ᶠ n in l, ∀ y ∈ Set.Icc (x n) (x n + 1), a * |y| ≤ f y) :
      ∀ᶠ n in l, b < u (x n) / |x n| := by
    let δ := β.1 * (a - b) / 4
    have hδ : 0 < δ := div_pos (mul_pos β.2 (sub_pos.mpr hab)) (by norm_num)
    obtain ⟨c, hc, hmass⟩ := unit_interval_mass_lower t ht β f K C hC hK hI a δ hδ
    have hd : β.1 * b < β.1 * a - 2 * δ := by
      dsimp only [δ]
      linarith only [mul_lt_mul_of_pos_left hab β.2]
    apply normalized_lower_eventually l x habs β u A (A 0) (hA₀ i) hA hU b _ c hc hd
    exact htail.mono fun n hn => (hmass (x n) hn).trans_eq (hInt _).symm
  have lowerL (a : ℝ) (hfL : ∀ᶠ x : NegativeReal in negativeInfinity, a ≤ f x / |(x : ℝ)|)
      (b : ℝ) (hb : b < a) : ∀ᶠ x : NegativeReal in negativeInfinity, b < u x / |(x : ℝ)| := by
    obtain ⟨N, hN⟩ := eventually_atBot.mp (eventually_comap.mp hfL)
    apply lower negativeInfinity Subtype.val neg_abs_tendsto a b hb
    have h := (tendsto_comap : Tendsto (fun x : NegativeReal => (x : ℝ))
      negativeInfinity atBot).eventually (eventually_le_atBot (min N 0 - 2))
    filter_upwards [h] with x hx y hy
    have hyN : y ≤ N := by linarith only [hy.2, min_le_left N 0, hx]
    have hy0 : y < 0 := by linarith only [hy.2, min_le_right N 0, hx]
    exact (le_div_iff₀ (abs_pos.mpr hy0.ne)).mp (hN y hyN ⟨y, hy0⟩ rfl)
  have lowerR (a : ℝ) (hfR : ∀ᶠ x : PositiveReal in positiveInfinity, a ≤ f x / (x : ℝ))
      (b : ℝ) (hb : b < a) : ∀ᶠ x : PositiveReal in positiveInfinity, b < u x / (x : ℝ) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_comap.mp hfR)
    have hh := lower positiveInfinity (fun x : PositiveReal => (x : ℝ)) pos_abs_tendsto a b hb
      (by
        have h := (tendsto_comap : Tendsto (fun x : PositiveReal => (x : ℝ))
          positiveInfinity atTop).eventually (eventually_ge_atTop N)
        filter_upwards [h] with x hx y hy
        have hy0 : 0 < y := x.2.trans_le hy.1
        rw [abs_of_pos hy0]
        exact (le_div_iff₀ hy0).mp (hN y (hx.trans hy.1) ⟨y, hy0⟩ rfl))
    exact hh.mono fun x hx => by rwa [abs_of_pos x.2] at hx
  -- Keep strict slack on the opposite tail and squeeze the prescribed limit.
  have hf : height_drift_condition f (lam i) := F.2 i
  refine ⟨?_, ?_, ?_⟩
  · intro hlam
    obtain ⟨ho, htend⟩ := hf.1 hlam
    obtain ⟨a, ha, hal, hla⟩ := nonnegative_slack _ _ hlam ho
    have hr (d : ℝ) (hd : lam i < d) : ∀ᶠ x : PositiveReal in positiveInfinity,
        f x / (x : ℝ) ≤ d := (htend.eventually (gt_mem_nhds hd)).mono fun _ hx => hx.le
    obtain ⟨c, hac, hcl⟩ := exists_between hal
    constructor
    · have h := (upper a (lam i + 1) ha (by linarith only [hlam]) hla
        (hr _ (lt_add_of_pos_right _ zero_lt_one))).1 c hac
      exact (limsup_le_of_le (by isBoundedDefault)
        (h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.le)).trans_lt
        (EReal.coe_lt_coe_iff.mpr hcl)
    · exact ray_tendsto_of_comparisons positiveInfinity _ _ hlam htend
        (fun d hd hfd => (upper a d ha hd hla hfd).2) lowerR
  · intro hlam
    obtain ⟨htend, ho⟩ := hf.2.1 hlam
    have hlpos : 0 < |lam i| := abs_pos.mpr hlam.ne
    obtain ⟨b, hb, hbl, hrb⟩ := nonnegative_slack _ _ hlpos ho
    have hl (d : ℝ) (hd : |lam i| < d) : ∀ᶠ x : NegativeReal in negativeInfinity,
        f x / |(x : ℝ)| ≤ d := (htend.eventually (gt_mem_nhds hd)).mono fun _ hx => hx.le
    obtain ⟨c, hbc, hcl⟩ := exists_between hbl
    constructor
    · exact ray_tendsto_of_comparisons negativeInfinity _ _ hlpos htend
        (fun d hd hfd => (upper d b hd hb hfd hrb).1) lowerL
    · have h := (upper (|lam i| + 1) b (by positivity) hb
        (hl _ (lt_add_of_pos_right _ zero_lt_one)) hrb).2 c hbc
      exact (limsup_le_of_le (by isBoundedDefault)
        (h.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx.le)).trans_lt
        (EReal.coe_lt_coe_iff.mpr hcl)
  · -- At zero slope the upper comparison works on both tails at every positive rate.
    intro hzero
    let L := comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop
    have hfn : Tendsto (fun x : NegativeReal => (⟨(x : ℝ), x.2.ne⟩ :
        {x : ℝ // x ≠ 0})) negativeInfinity L := tendsto_comap_iff.mpr neg_abs_tendsto
    have hfp : Tendsto (fun x : PositiveReal => (⟨(x : ℝ), x.2.ne'⟩ :
        {x : ℝ // x ≠ 0})) positiveInfinity L := tendsto_comap_iff.mpr pos_abs_tendsto
    apply (limsup_le_iff').mpr
    intro y hy
    obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
    have hεpos : 0 < ε := EReal.coe_lt_coe_iff.mp hε
    have hhalf : 0 < ε / 2 := half_pos hεpos
    have he := eventually_lt_of_limsup_lt ((hf.2.2 hzero).trans_lt
      (show (0 : EReal) < ((ε / 2 : ℝ) : EReal) from EReal.coe_lt_coe_iff.mpr hhalf))
    have hn : ∀ᶠ x : NegativeReal in negativeInfinity, f x / |(x : ℝ)| ≤ ε / 2 :=
      (hfn.eventually he).mono fun _ hx => (EReal.coe_lt_coe_iff.mp hx).le
    have hp : ∀ᶠ x : PositiveReal in positiveInfinity, f x / (x : ℝ) ≤ ε / 2 :=
      (hfp.eventually he).mono fun x hx => by
        simpa only [abs_of_pos x.2] using (EReal.coe_lt_coe_iff.mp hx).le
    obtain ⟨hleft, hright⟩ := upper _ _ hhalf.le hhalf.le hn hp
    have hright' : ∀ᶠ x : PositiveReal in positiveInfinity, u x / |(x : ℝ)| < ε :=
      (hright ε (half_lt_self hεpos)).mono fun x hx => by rwa [abs_of_pos x.2]
    exact (punctured_eventually_of_rays (fun x => u x / |x| < ε)
      (hleft ε (half_lt_self hεpos)) hright').mono fun _ hx =>
        (EReal.coe_lt_coe_iff.mpr hx).le.trans hεy.le

end KPZHorizon

end
