module

public import PathLaws.Whittaker.Defs
public import PathLaws.Polymer.OCY.TodaWhittaker

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

noncomputable section
namespace OpenMathHelpers

private lemma whittakerFourierIntegrand_zero
    (N : ℕ) (x : TodaState N) (z : TriangleCoordinates N) :
    whittakerFourierIntegrand N x 0 z =
      (Real.exp (-whittakerEnergy N x z) : ℂ) := by
  simp [whittakerFourierIntegrand]

private lemma whittakerFourierIntegrand_zero_re
    (N : ℕ) (x : TodaState N) (z : TriangleCoordinates N) :
    (whittakerFourierIntegrand N x 0 z).re =
      Real.exp (-whittakerEnergy N x z) := by
  rw [whittakerFourierIntegrand_zero]
  simp only [Complex.ofReal_re]

private lemma norm_whittakerFourierIntegrand_eq_zero_re
    (N : ℕ) (x a : TodaState N) (z : TriangleCoordinates N) :
    ‖whittakerFourierIntegrand N x a z‖ =
      (whittakerFourierIntegrand N x 0 z).re := by
  rw [norm_whittakerFourierIntegrand, whittakerFourierIntegrand_zero_re]

end OpenMathHelpers

/-- Joint continuity and the zero-spectrum bound in Astra (K), correcting Kozlowski’s kernel estimate. -/
theorem givental_kernel_domain
    (N : ℕ) :
    Continuous (fun p : TodaState N × TodaState N => giventalIntegral N p.1 p.2) ∧
      ∀ x a, ‖giventalIntegral N x a‖ ≤ (giventalIntegral N x 0).re := by
  classical
  constructor
  -- The installed path-to-top-row estimate supplies a local integrable majorant.
  · rw [continuous_iff_continuousAt]
    intro p
    unfold giventalIntegral
    obtain ⟨g, hg, hbound⟩ := whittaker_weight_derivatives_locally_dominated N 0 p.1
    have hclosed : Metric.ball p.1 (1 : ℝ) ∈ 𝓝 p.1 :=
      Metric.ball_mem_nhds _ (by norm_num)
    have hnear : {q : TodaState N × TodaState N |
        q.1 ∈ Metric.ball p.1 (1 : ℝ)} ∈ 𝓝 p :=
      continuousAt_fst.preimage_mem_nhds hclosed
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (TriangleCoordinates N)))
      (l := 𝓝 p)
      (F := fun q z => whittakerFourierIntegrand N q.1 q.2 z)
      (f := fun z => whittakerFourierIntegrand N p.1 p.2 z)
      (bound := g)
    · filter_upwards [] with q
      exact (integrable_whittaker_fourier N q.1 q.2).aestronglyMeasurable
    · filter_upwards [hnear] with q hq
      filter_upwards [] with z
      rw [norm_whittakerFourierIntegrand]
      have h := hbound q.1 hq z
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] using h
    · exact hg
    · filter_upwards [] with z
      have hm : Continuous (fun q : TodaState N × TodaState N =>
          (q.1, q.2, z)) := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      have hc := (continuous_whittakerFourierIntegrand N).comp hm
      have heq : (fun r : TodaState N × TodaState N × TriangleCoordinates N =>
          whittakerFourierIntegrand N r.1 r.2.1 r.2.2) ∘
          (fun q : TodaState N × TodaState N =>
            (q.1, q.2, z)) = fun q : TodaState N × TodaState N =>
              whittakerFourierIntegrand N q.1 q.2 z := by
        funext q
        rfl
      rw [heq] at hc
      exact hc.continuousAt
  -- The phase has modulus one, so the integral norm is bounded by its zero-spectrum value.
  · intro x a
    have h₀ := integrable_whittaker_fourier N x 0
    have hnorm (z : TriangleCoordinates N) :
        ‖whittakerFourierIntegrand N x a z‖ =
          (whittakerFourierIntegrand N x 0 z).re :=
      OpenMathHelpers.norm_whittakerFourierIntegrand_eq_zero_re N x a z
    calc
      ‖giventalIntegral N x a‖
          ≤ ∫ z, ‖whittakerFourierIntegrand N x a z‖ := by
            unfold giventalIntegral
            exact norm_integral_le_integral_norm _
      _ = ∫ z, (whittakerFourierIntegrand N x 0 z).re := by
            apply integral_congr_ae
            filter_upwards [] with z
            exact hnorm z
      _ = (∫ z, whittakerFourierIntegrand N x 0 z).re := by
            exact integral_re h₀
      _ = (giventalIntegral N x 0).re := by
            rfl


/-- Spectral reflection conjugates the Givental kernel, as used in Kozlowski's forward transform. -/
theorem givental_neg (N : ℕ) (x a : TodaState N) :
    giventalIntegral N x (-a) = star (giventalIntegral N x a) := by
  unfold giventalIntegral
  change (∫ z, whittakerFourierIntegrand N x (-a) z) = star (∫ z, whittakerFourierIntegrand N x a z)
  change (∫ z, whittakerFourierIntegrand N x (-a) z) = (starRingEnd ℂ) (∫ z, whittakerFourierIntegrand N x a z)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  simp [whittakerFourierIntegrand, ← Complex.exp_conj, Finset.sum_neg_distrib]

end
end PathLaws.Whittaker
