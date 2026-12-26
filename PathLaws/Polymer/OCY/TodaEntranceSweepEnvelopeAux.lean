module

public import PathLaws.Polymer.OCY.TodaEntranceFiniteSweep
public import PathLaws.Polymer.OCY.Ensemble
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! # Estimates for the finite-start Toda entrance sweep -/

open MeasureTheory Set Filter
open scoped NNReal BigOperators Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8 and `tendsto_integral_of_dominated_convergence`:
dominated pointwise convergence certifies the integrands and norm differences,
and gives a vanishing error controlling integrals over all time prefixes. -/
theorem dominated_integral_uniform_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ) (f b : α → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∀ n, Integrable (F n) μ) ∧
    (∀ n, Integrable (fun x => ‖F n x - f x‖) μ) ∧
    Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) ∧
    ∀ n (s : Set α), ‖(∫ x in s, F n x ∂μ) - ∫ x in s, f x ∂μ‖ ≤
      ∫ x, ‖F n x - f x‖ ∂μ := by
  -- The common bound passes to the almost-everywhere limit.
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hbx
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hbx)
  have hf : Integrable f μ := hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hF hlim) hfb
  have hFi (n : ℕ) : Integrable (F n) μ := hb.mono' (hF n) (hbound n)
  -- Dominated convergence applies to the norm of the difference.
  have hdiff : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => 2 * b x)
      (F := fun n x => ‖F n x - f x‖) (f := fun _ => 0)
      (fun n => ((hF n).sub hf.aestronglyMeasurable).norm) (hb.const_mul 2)
      (fun n => by
        filter_upwards [hbound n, hfb] with x hn hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc
          ‖F n x - f x‖ ≤ ‖F n x‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ 2 * b x := by linarith)
      (by
        filter_upwards [hlim] with x hx
        have hc : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
        simpa only [sub_self, norm_zero] using (hx.sub hc).norm)
    simpa only [integral_zero] using h
  refine ⟨hf, hFi, fun n => ((hFi n).sub hf).norm, hdiff, ?_⟩
  intro n s
  -- Each restricted integral is dominated by the full-horizon L¹ error.
  rw [← integral_sub (hFi n).restrict hf.restrict]
  calc
    ‖∫ x in s, (F n x - f x) ∂μ‖ ≤ ∫ x in s, ‖F n x - f x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖F n x - f x‖ ∂μ :=
      setIntegral_le_integral ((hFi n).sub hf).norm (ae_of_all _ fun _ => norm_nonneg _)

/-- O'Connell, Section 8 and `dominated_integral_uniform_error`: dominated
convergence certifies the integrands and controls every family of prefixes. -/
theorem dominated_integral_tendstoUniformlyOn_prefixes {α β : Type*}
    [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ) (f b : α → ℝ)
    (A : β → Set α) (s : Set β)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∀ n, Integrable (F n) μ) ∧ TendstoUniformlyOn
      (fun n u => ∫ x in A u, F n x ∂μ)
      (fun u => ∫ x in A u, f x ∂μ) atTop s := by
  -- One full-horizon L¹ error dominates the error on every prefix.
  obtain ⟨hf, hFi, _, herror, hprefix⟩ := dominated_integral_uniform_error μ F f b hF hb hbound hlim
  refine ⟨hf, hFi, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp herror) δ hδ] with n hn u _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hn
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  rw [norm_sub_rev]
  exact (hprefix n (A u)).trans_lt hn

/-- O'Connell, Section 8 and `UniformContinuousOn.comp_tendstoUniformlyOn_eventually`:
uniform convergence survives logarithms when the factors stay in a compact
interval bounded away from zero. -/
theorem tendstoUniformlyOn_log_of_bounds {α : Type*} (s : Set α)
    (F : ℕ → α → ℝ) (f : α → ℝ) (c C : ℝ) (hc : 0 < c)
    (hF : ∀ᶠ n in atTop, ∀ x ∈ s, F n x ∈ Icc c C)
    (hf : ∀ x ∈ s, f x ∈ Icc c C)
    (h : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun n x => Real.log (F n x)) (fun x => Real.log (f x))
      atTop s := by
  -- Compactness makes the logarithm uniformly continuous away from zero.
  have hlog : UniformContinuousOn Real.log (Icc c C) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuousOn_log.mono fun _ hx => (hc.trans_le hx.1).ne')
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hF hf hlog h

end PathLaws.Polymer.OCY
