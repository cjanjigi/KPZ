module

public import PathLaws.Polymer.OCY.OcyQIntegrandMajorant
public import PathLaws.Polymer.OCY.OcyLaplaceTransform
public import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Entrywise convergence and a common row envelope on the full BCF rays. -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology

namespace KPZErgodicity.GridTail

private theorem measurable_uncurry_integrand (F : ℝ × ℝ × ℝ → ℂ) (hF : Measurable F) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => F (p.1.1, p.1.2, p.2)) :=
  hF.comp (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurable

section

/-- Astra §2D, (8), replacing BCF `finiteSprop` for the full rays.
A common integrable envelope controls all entries at sufficiently small ε. -/
theorem bcf_q_scaled_entry_convergence (N : ℕ) (τ u : PositiveTime) :
    ∃ ε₀ > (0 : ℝ),
      ∃ hK : ∀ (ε : {e : PositiveTime // e.1 < ε₀}) r r',
        Integrable (bcfQScaledIntegrand N τ u ε.1 r r'),
      ∃ hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'),
      ∃ g : ℝ → ℝ, Integrable g ∧
        (∀ ε, Measurable (fun p : ℝ × ℝ => bcfQScaledKernel N τ u ε.1 (hK ε) p.1 p.2)) ∧
        (∀ ε r r', ‖bcfQScaledKernel N τ u ε.1 (hK ε) r r'‖ ≤ g r) ∧
        ∀ r r', Tendsto (fun ε => bcfQScaledKernel N τ u ε.1 (hK ε) r r')
          (comap (fun ε : {e : PositiveTime // e.1 < ε₀} => ε.1.1) (𝓝[>] (0 : ℝ)))
          (𝓝 (bcfOcyKernel N τ u hC r r')) := by
  -- Use the scaled contour data and the full-ray majorant of Astra §2D.
  obtain ⟨hmeas, hpoint, _⟩ := bcf_q_scaled_integrand_data N τ u
  obtain ⟨C, _, a, ha, ε₀, hε₀, hmajorant⟩ := bcf_q_scaled_integrand_majorant N τ u
  let E := {e : PositiveTime // e.1 < ε₀}
  let M (r t : ℝ) := C * Real.exp (-a * |r|) * Real.exp (-Real.pi * |t|)
  have hM (r : ℝ) : Integrable (M r) :=
    (integrable_exp_neg_mul_abs Real.pi Real.pi_pos).const_mul _
  -- Fixing the outer coordinates in the joint parameterization gives measurable slices.
  have hslice (ε : E) (r r' : ℝ) :
      AEStronglyMeasurable (bcfQScaledIntegrand N τ u ε.1 r r') :=
    ((hmeas ε.1).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hbound (ε : E) (r r' : ℝ) :
      ∀ᵐ t, ‖bcfQScaledIntegrand N τ u ε.1 r r' t‖ ≤ M r t :=
    ae_of_all _ (hmajorant ε.1 ε.2 r r')
  -- The common inner envelope gives the scaled integrability guard.
  have hK (ε : E) (r r' : ℝ) : Integrable (bcfQScaledIntegrand N τ u ε.1 r r') :=
    (hM r).mono' (hslice ε r r') (hbound ε r r')
  have hC := integrable_bcf_ocy_integrand N τ u
  -- Reflect the inner exponential onto the positive half-line to compute its mass.
  have hmass : (∫ t : ℝ, Real.exp (-Real.pi * |t|)) = 2 / Real.pi := by
    rw [integral_comp_abs (f := fun t => Real.exp (-Real.pi * t)),
      integral_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos)]
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, mul_one_div]
  -- Integrating the majorant leaves an exponential envelope in the row coordinate.
  let g (r : ℝ) := (2 * C / Real.pi) * Real.exp (-a * |r|)
  have hg : Integrable g := (integrable_exp_neg_mul_abs a ha).const_mul _
  refine ⟨ε₀, hε₀, hK, hC, g, hg, ?_, ?_, ?_⟩
  · -- Regroup the coordinates to apply measurability of a parameter integral.
    intro ε
    have hprod := measurable_uncurry_integrand _ (hmeas ε.1)
    exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · -- Bound each entry norm by the integral of the common majorant.
    intro ε r r'
    calc
      ‖bcfQScaledKernel N τ u ε.1 (hK ε) r r'‖ ≤ ∫ t, M r t := by
        rw [bcfQScaledKernel]
        exact norm_integral_le_of_norm_le (hM r) (hbound ε r r')
      _ = g r := by
        dsimp only [M, g]
        rw [integral_const_mul, hmass]
        ring
  · -- Pull the pointwise limit back to small positive ε and apply dominated convergence.
    intro r r'
    let l := comap (fun ε : E => ε.1.1) (𝓝[>] (0 : ℝ))
    have hrestrict : Tendsto (fun ε : E => ε.1) l
        (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
      rw [tendsto_comap_iff]
      exact tendsto_comap
    have hlim (t : ℝ) :
        Tendsto (fun ε : E => bcfQScaledIntegrand N τ u ε.1 r r' t)
          l (𝓝 (bcfOcyIntegrand N τ u r r' t)) :=
      (hpoint r r' t).comp hrestrict
    simp only [bcfQScaledKernel, bcfOcyKernel]
    exact tendsto_integral_filter_of_dominated_convergence (l := l)
      (F := fun ε : E => bcfQScaledIntegrand N τ u ε.1 r r')
      (f := bcfOcyIntegrand N τ u r r') (M r)
      (Eventually.of_forall (fun ε => hslice ε r r'))
      (Eventually.of_forall (fun ε => hbound ε r r')) (hM r) (ae_of_all _ hlim)

end

end KPZErgodicity.GridTail
