module

public import PathLaws.Whittaker.RankOneKernel
public import PathLaws.Whittaker.Measure
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

open MeasureTheory PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal ContDiff SchwartzMap FourierTransform

namespace PathLaws.Whittaker

noncomputable section

/-- A measure-preserving equivalence acts on complex L² by composition. -/
private def lpPullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    have hinv := he.symm e
    refine ⟨Lp.compMeasurePreserving e.symm hinv f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm hinv f) = f
    rw [← Lp.compMeasurePreserving_comp_apply f hinv he]
    simp only [e.symm_comp_self, Lp.compMeasurePreserving_id_apply])

/-- With the Sklyanin normalization, the scalar row has density 1/(2π). -/
private theorem rank_one_measure :
    sklyaninMeasure 0 =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure (TodaState 0)) := by
  -- There are no ordered pairs of distinct coordinates in rank one.
  have hrho (a : TodaState 0) : rho a = 1 := by
    unfold rho
    refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun k hk => ?_
    have hlt := (Finset.mem_filter.mp hk).2
    have heq : j = k := (Fin.eq_zero j).trans (Fin.eq_zero k).symm
    exact ((ne_of_lt hlt) heq).elim
  have hdensity (a : TodaState 0) :
      (sklyaninDensity 0 a).re = (2 * Real.pi)⁻¹ := by
    rw [sklyanin_density_pair, Complex.ofReal_re, hrho]
    simp [one_div]
  simp only [sklyaninMeasure, hdensity, withDensity_const]

/-- On the integrable domain, the scalar L² transform agrees with the Fourier integral. -/
private theorem fourier_toLp_ae {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (fun x => Lp.fourierTransformₗᵢ ℝ ℂ (h₂.toLp f) x) =ᵐ[volume] 𝓕 f := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (h₂.toLp f)
  change (F : ℝ → ℂ) =ᵐ[volume] 𝓕 f
  -- Both representatives are locally integrable, so smooth compact tests determine them.
  have hcontinuous : Continuous (𝓕 f) := by
    have hf : MemLp f 1 := memLp_one_iff_integrable.mpr h₁
    rw [← Real.fourierTransform_toLp hf]
    exact (Real.Lp.fourierTransform (hf.toLp f)).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hcontinuous.locallyIntegrable
  intro φ hφsmooth hφcompact
  have hcompact : HasCompactSupport (Complex.ofRealCLM ∘ φ) :=
    hφcompact.comp_left rfl
  have hsmooth : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hcompact.toSchwartzMap hsmooth
  -- On Schwartz tests, the distributional transform moves Fourier onto the test.
  have hpair :
      ∫ x, ψ x • F x =
        ∫ x, (𝓕 ψ) x • (h₂.toLp f) x := by
    rw [← Lp.toTemperedDistribution_apply F ψ,
      ← Lp.toTemperedDistribution_apply (h₂.toLp f) (𝓕 ψ)]
    dsimp only [F]
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
  -- The absolutely integrable Fourier pairing gives the same identity for the integral.
  have hswap :
      ∫ x, ψ x • (𝓕 f) x = ∫ x, (𝓕 ψ) x • f x := by
    have hfubini := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (ν := (volume : Measure ℝ))
      Real.continuous_fourierChar continuous_inner h₁ ψ.integrable
    rw [flip_innerₗ] at hfubini
    change (∫ x, (𝓕 f) x • ψ x) = ∫ x, f x • (𝓕 ψ) x at hfubini
    simpa only [smul_eq_mul, mul_comm] using hfubini
  change (∫ x, ψ x • F x) = ∫ x, ψ x • (𝓕 f) x
  rw [hpair, hswap]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (fun z => (𝓕 ψ) x • z) hx)

/-- Rank one is Fourier with spectral measure (da/(2π)), Kozlowski's rank-one case
of `definition fct Whittaker par Mellin-Barnes`. -/
theorem rank_one_synthesis :
    ∃ D : Lp ℂ 2 (sklyaninMeasure 0) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (TodaState 0)),
      ∀ g : TodaState 0 → ℂ, ∀ hg : MemLp g 2 (sklyaninMeasure 0),
        ∀ hi : ∀ x, Integrable (fun a => giventalIntegral 0 x a * g a) (sklyaninMeasure 0),
          (fun x => D (hg.toLp g) x) =ᵐ[volume] synthesis 0 g hi := by
  let u : TodaState 0 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hu : MeasurePreserving u volume volume := volume_preserving_funUnique (Fin 1) ℝ
  -- The substitution a = -2πr absorbs the density and sets the Fourier sign.
  have hc : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (by positivity)
  let s : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ (-(2 * Real.pi)) hc
  let e : ℝ ≃ᵐ TodaState 0 := s.trans u.symm
  have hscale : Measure.map s volume = ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume := by
    simpa [s, abs_of_pos (mul_pos two_pos Real.pi_pos)] using Real.map_volume_mul_left hc
  have he : MeasurePreserving e volume (sklyaninMeasure 0) := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map (u.symm ∘ s) volume = sklyaninMeasure 0
    rw [← Measure.map_map u.symm.measurable s.measurable, hscale,
      Measure.map_smul _ u.symm.measurable.aemeasurable,
      (hu.symm u).map_eq, rank_one_measure]
  -- Pull back the spectral input, apply Fourier Plancherel, and return to the spatial row.
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  refine ⟨(lpPullback e he).trans (F.trans (lpPullback u hu)), ?_⟩
  intro g hg hi
  let f : ℝ → ℂ := g ∘ e
  have hf₂ : MemLp f 2 := hg.comp_measurePreserving he
  -- At the spatial origin the rank-one kernel is one, so the guard gives L¹.
  have hg₁ : Integrable g (sklyaninMeasure 0) := by
    simpa [givental_rank_one] using hi 0
  have hf₁ : Integrable f := he.integrable_comp_of_integrable hg₁
  have hinput : lpPullback e he (hg.toLp g) = hf₂.toLp f :=
    Lp.toLp_compMeasurePreserving hg he
  change (fun x => lpPullback u hu (F (lpPullback e he (hg.toLp g))) x) =ᵐ[volume] _
  rw [hinput]
  -- Transport the almost-everywhere Fourier identity back to the spatial row.
  have houtput := Lp.coeFn_compMeasurePreserving (F (hf₂.toLp f)) hu
  have hfourier := hu.quasiMeasurePreserving.ae (fourier_toLp_ae hf₁ hf₂)
  -- Undo the spectral substitution in the Fourier integral with the original guard.
  have hkernel (x : TodaState 0) (r : ℝ) :
      Complex.exp (↑(-2 * Real.pi * r * u x) * Complex.I) = giventalIntegral 0 x (e r) := by
    rw [givental_rank_one]
    apply congrArg Complex.exp
    change (↑(-2 * Real.pi * r * x 0) : ℂ) * Complex.I =
      Complex.I * (↑((-(2 * Real.pi) * r) * x 0) : ℂ)
    push_cast
    ring
  have hpointwise (x : TodaState 0) : (𝓕 f) (u x) = synthesis 0 g hi x := by
    calc
      (𝓕 f) (u x) = ∫ r, giventalIntegral 0 x (e r) * g (e r) ∂volume := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        simp only [hkernel, smul_eq_mul, f, Function.comp_apply]
      _ = synthesis 0 g hi x :=
        he.integral_comp e.measurableEmbedding (fun a => giventalIntegral 0 x a * g a)
  filter_upwards [houtput, hfourier] with x hx hfx
  exact hx.trans (hfx.trans (hpointwise x))

end
end PathLaws.Whittaker
