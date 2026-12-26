module

public import KPZHorizon.HorizonAux
public import KPZHorizon.FiniteLawAux
public import PathLaws.Brownian.DriftedLaws
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass

@[expose] public section

open MeasureTheory Filter PathLaws.Queues
open scoped Topology

namespace KPZHorizon

/-- H `itm:KPZHBM`: a finite tuple of horizon paths has its prescribed slopes
on both half-lines simultaneously. -/
theorem horizon_finite_two_sided_slopes
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) :
    ∀ᵐ F ∂μ, ∀ i : Fin k,
      Tendsto (fun x : ℝ => F.1 (lam.1 i) x / x) atBot (𝓝 (lam.1 i)) ∧
      Tendsto (fun x : ℝ => F.1 (lam.1 i) x / x) atTop (𝓝 (lam.1 i)) := by
  let : IsProbabilityMeasure μ := hμ.1
  -- Apply the left-slope theorem to the original and reflected Brownian paths.
  have hleft (i : Fin k) := brownian_left_slope μ (PathLaws.Cadlag.eval (lam.1 i))
    (lam.1 i) (horizon_brownian β μ hμ (lam.1 i))
  have hreflect (i : Fin k) := brownian_left_slope μ
    (fun F => PathLaws.rescaleBrownianPath (-1) 1 (PathLaws.Cadlag.eval (lam.1 i) F))
    (-(lam.1 i)) (PathLaws.is_two_sided_brownian_with_drift_reflect_provider μ _ 1 _
      (horizon_brownian β μ hμ (lam.1 i)))
  filter_upwards [(ae_all_iff.mpr hleft), (ae_all_iff.mpr hreflect)] with F hL hR i
  refine ⟨hL i, ?_⟩
  have h := (hR i).comp tendsto_neg_atTop_atBot
  have h' := h.neg
  simpa [has_left_slope, PathLaws.rescaleBrownianPath, PathLaws.Cadlag.eval, div_neg] using h'


open KPZErgodicity KPZErgodicity.AppendixC

private theorem exponential_static_of_slopes (β a : ℝ) (f : C(ℝ, ℝ))
    (hl : Tendsto (fun x : ℝ => f x / x) atBot (𝓝 a))
    (hr : Tendsto (fun x : ℝ => f x / x) atTop (𝓝 a)) :
    (fun x => (⟨Real.exp (β * f x), Real.exp_pos _⟩ : PositiveReal)) ∈
      staticInitialDataClass (β * a) := by
  -- Continuity gives a measurable positive profile and compact logarithmic bounds.
  let g : ℝ → PositiveReal := fun x => ⟨Real.exp (β * f x), Real.exp_pos _⟩
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul f.continuous)).subtype_mk _
  have hlog (x : ℝ) : Real.log (g x : ℝ) = β * f x := Real.log_exp _
  -- Multiply the two path slopes by β, reversing the sign on the left ray.
  have hright : Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 (β * a)) := by
    have h := (hr.const_mul β).comp (show Tendsto (fun x : PositiveReal => (x : ℝ))
      positiveInfinity atTop from tendsto_comap)
    convert h using 1; ext x; simp [hlog, mul_div_assoc]
  have hleft : Tendsto (fun x : NegativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
      negativeInfinity (𝓝 (-(β * a))) := by
    have h := ((hl.const_mul β).neg).comp
      (show Tendsto (fun x : NegativeReal => (x : ℝ)) negativeInfinity atBot from tendsto_comap)
    convert h using 1; ext x; simp [hlog, abs_of_neg x.property, div_neg, mul_div_assoc]
  refine ⟨hg.measurable, ?_, ?_, ?_, ?_⟩
  · intro K hK
    have hc : Continuous (fun x : ℝ => Real.log (g x : ℝ)) := by
      convert (continuous_const.mul f.continuous : Continuous (fun x : ℝ => β * f x)) using 1
      ext x
      exact hlog x
    obtain ⟨M, hM⟩ := (hK.image hc).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  · intro hp
    -- The left limiting slope is negative, hence strictly below the positive drift.
    refine ⟨?_, hright⟩
    have he := hleft.eventually (Iio_mem_nhds (show -(β * a) < 0 by linarith))
    have hb : limsup (fun x : NegativeReal =>
        ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity ≤ 0 := by
      apply limsup_le_of_le (by isBoundedDefault)
      exact he.mono fun x hx => by exact_mod_cast hx.le
    exact hb.trans_lt (by exact_mod_cast hp)
  · intro hn
    -- The right limiting slope is negative, hence strictly below the absolute drift.
    refine ⟨?_, ?_⟩
    · rw [abs_of_neg hn]
      exact hleft
    · have he := hright.eventually (Iio_mem_nhds (show β * a < 0 from hn))
      have hb : limsup (fun x : PositiveReal =>
          ((Real.log (g x : ℝ) / (x : ℝ) : ℝ) : EReal)) positiveInfinity ≤ 0 := by
        apply limsup_le_of_le (by isBoundedDefault)
        exact he.mono fun x hx => by exact_mod_cast hx.le
      exact hb.trans_lt (by exact_mod_cast abs_pos.mpr hn.ne)
  · intro hz
    -- Both half-line slopes vanish; combine their eventual bounds outside a compact interval.
    have hl0 : Tendsto (fun x : ℝ => β * (f x / x)) atBot (𝓝 0) := by
      simpa [hz] using hl.const_mul β
    have hr0 : Tendsto (fun x : ℝ => β * (f x / x)) atTop (𝓝 0) := by
      simpa [hz] using hr.const_mul β
    apply (limsup_le_iff').mpr
    intro y hy
    obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
    have hεpos : 0 < ε := by exact_mod_cast hε
    have hle := hl0.eventually (Ioi_mem_nhds (show -ε < 0 by linarith))
    have hre := hr0.eventually (Iio_mem_nhds hεpos)
    obtain ⟨L, hL⟩ := eventually_atBot.mp hle
    obtain ⟨R, hR⟩ := eventually_atTop.mp hre
    change ∀ᶠ x : {x : ℝ // x ≠ 0} in
      comap (fun x => |(x : ℝ)|) atTop, _
    rw [eventually_comap, eventually_atTop]
    refine ⟨max (max (-L) R) 1, ?_⟩
    intro b hb x hx
    have hxlarge : max (max (-L) R) 1 ≤ |(x : ℝ)| := by rw [hx]; exact hb
    apply le_trans _ hεy.le
    apply EReal.coe_le_coe_iff.mpr
    rw [hlog]
    rcases lt_or_gt_of_ne x.property with hxneg | hxpos
    · have hxL : (x : ℝ) ≤ L := by rw [abs_of_neg hxneg] at hxlarge; linarith [le_max_left (max (-L) R) 1, le_max_left (-L) R]
      have h := hL _ hxL
      rw [abs_of_neg hxneg, div_neg, mul_div_assoc]
      linarith
    · have hxR : R ≤ (x : ℝ) := by rw [abs_of_pos hxpos] at hxlarge; linarith [le_max_left (max (-L) R) 1, le_max_right (-L) R]
      rw [abs_of_pos hxpos, mul_div_assoc]
      exact (hR _ hxR).le

/-- H `eqn:SHE_drift_cond` and `cor:SHEBuse=KPZH`: every selected horizon
exponential belongs to its positive static initial-data class. -/
theorem horizon_exponential_static_data
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) :
    ∀ᵐ F ∂μ, ∀ i : Fin k,
      (fun x => (⟨Real.exp (β.1 * F.1 (lam.1 i) x), Real.exp_pos _⟩ :
        PositiveReal)) ∈ staticInitialDataClass (β.1 * lam.1 i) := by
  -- Apply the deterministic tail argument on the common finite-coordinate event.
  filter_upwards [horizon_finite_two_sided_slopes β μ hμ k lam] with F hF i
  exact exponential_static_of_slopes β.1 (lam.1 i) (F.1 (lam.1 i)) (hF i).1 (hF i).2


end KPZHorizon
