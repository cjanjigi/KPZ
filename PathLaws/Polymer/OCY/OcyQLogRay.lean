module

public import PathLaws.Polymer.OCY.OcyChainDefs

@[expose] public section

open Filter Set
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
noncomputable section

namespace OpenMathHelpers

/-- A smooth extension, to a neighborhood of zero, of the scaled ray on positive
parameters. -/
def bcfRayExtension (r : ℝ) (x : ℝ) : ℂ :=
  ((Real.exp (-x) + Real.cos (Real.pi / 8) * (x * |r|) : ℝ) : ℂ) -
    Complex.I * ((Real.sin (Real.pi / 8) * (x * r) : ℝ) : ℂ)

theorem bcfRayExtension_zero (r : ℝ) : bcfRayExtension r 0 = 1 := by
  simp [bcfRayExtension]

/-- The first derivative of the extended scaled ray at zero. -/
theorem hasDerivAt_bcfRayExtension (r : ℝ) :
    HasDerivAt (bcfRayExtension r)
      (-1 + ((Real.cos (Real.pi / 8) * |r| : ℝ) : ℂ) -
        Complex.I * ((Real.sin (Real.pi / 8) * r : ℝ) : ℂ)) 0 := by
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    have hneg := (hasDerivAt_id (0 : ℝ)).neg
    have hcomp :=
      (Real.hasDerivAt_exp ((-id) (0 : ℝ))).comp (0 : ℝ) hneg
    simpa [Function.comp_def] using hcomp
  have hxabs : HasDerivAt (fun x : ℝ => x * |r|) |r| 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const |r|
  have hcos : HasDerivAt
      (fun x : ℝ => Real.cos (Real.pi / 8) * (x * |r|))
      (Real.cos (Real.pi / 8) * |r|) 0 := by
    simpa using hxabs.const_mul (Real.cos (Real.pi / 8))
  have hA : HasDerivAt
      (fun x : ℝ => Real.exp (-x) + Real.cos (Real.pi / 8) * (x * |r|))
      (-1 + Real.cos (Real.pi / 8) * |r|) 0 :=
    hexp.add hcos
  have hxr : HasDerivAt (fun x : ℝ => x * r) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
  have hB : HasDerivAt
      (fun x : ℝ => Real.sin (Real.pi / 8) * (x * r))
      (Real.sin (Real.pi / 8) * r) 0 := by
    simpa using hxr.const_mul (Real.sin (Real.pi / 8))
  have hAc : HasDerivAt
      (fun x : ℝ =>
        ((Real.exp (-x) + Real.cos (Real.pi / 8) * (x * |r|) : ℝ) : ℂ))
      (((-1 + Real.cos (Real.pi / 8) * |r| : ℝ) : ℂ)) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
    simpa [Function.comp_def] using h
  have hBc : HasDerivAt
      (fun x : ℝ => ((Real.sin (Real.pi / 8) * (x * r) : ℝ) : ℂ))
      (((Real.sin (Real.pi / 8) * r : ℝ) : ℂ)) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB
    simpa [Function.comp_def] using h
  have hmain := hAc.sub (hBc.const_mul Complex.I)
  have hfun :
      bcfRayExtension r =
        (fun x : ℝ =>
          ((Real.exp (-x) + Real.cos (Real.pi / 8) * (x * |r|) : ℝ) : ℂ)) -
          (fun y : ℝ =>
            Complex.I * ((Real.sin (Real.pi / 8) * (y * r) : ℝ) : ℂ)) := by
    funext x
    rfl
  rw [hfun]
  convert hmain using 1; simp

/-- If a ray starts at one with derivative `a`, the derivative of the principal
logarithm at one gives the one-sided logarithmic difference quotient. -/
theorem tendsto_log_div_neg_of_hasDerivAt (F : ℝ → ℂ) (a : ℂ)
    (hF : HasDerivAt F a 0) (hF0 : F 0 = 1) :
    Tendsto (fun x : ℝ => Complex.log (F x) / (-(x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-a)) := by
  have hlog : HasDerivAt Complex.log (F 0)⁻¹ (F 0) := by
    rw [hF0]
    exact Complex.hasDerivAt_log (by simp)
  have hG : HasDerivAt (fun x : ℝ => Complex.log (F x)) a 0 := by
    have hcomp :=
      (hlog.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hF
    simpa [Function.comp_def, hF0] using hcomp
  have hspos := hG.tendsto_slope_zero_right
  have hneg := hspos.neg
  refine hneg.congr' ?_
  filter_upwards [] with x
  simp [hF0, Complex.real_smul, div_eq_mul_inv]; ring

end OpenMathHelpers

/-- BCF `imagedef`, lines 1082–1084: the fixed-parameter dilated ray converges
by differentiation of the principal logarithm at one. -/
theorem bcf_q_log_point_tendsto (r : ℝ) :
    Tendsto (fun ε : PositiveTime => bcfQLogPoint ε r)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (bcfOcyContour r).1) := by
  let a : ℂ :=
    -1 + ((Real.cos (Real.pi / 8) * |r| : ℝ) : ℂ) -
      Complex.I * ((Real.sin (Real.pi / 8) * r : ℝ) : ℂ)
  have h_expr (ε : PositiveTime) :
      bcfQLogPoint ε r =
        Complex.log (OpenMathHelpers.bcfRayExtension r ε.1) /
          (-(ε.1 : ℂ)) := by
    have hlog : Real.log (qWhittakerQ ε).1 = -ε.1 := by
      simp [qWhittakerQ]
    have habs : |ε.1 * r| = ε.1 * |r| := by
      rw [abs_mul, abs_of_pos ε.2]
    have hpoint :
        (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1 =
          OpenMathHelpers.bcfRayExtension r ε.1 := by
      simp only [qLaplaceContour, qWhittakerQ,
        OpenMathHelpers.bcfRayExtension, habs]
      ring
    unfold bcfQLogPoint
    rw [hpoint, hlog]
    simp
  have h_lim_real :
      Tendsto
        (fun x : ℝ =>
          Complex.log (OpenMathHelpers.bcfRayExtension r x) / (-(x : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-a)) := by
    apply OpenMathHelpers.tendsto_log_div_neg_of_hasDerivAt
      (OpenMathHelpers.bcfRayExtension r) a
    · simpa only [a] using OpenMathHelpers.hasDerivAt_bcfRayExtension r
    · exact OpenMathHelpers.bcfRayExtension_zero r
  have h_lim_sub :
      Tendsto
        (fun ε : PositiveTime =>
          Complex.log (OpenMathHelpers.bcfRayExtension r ε.1) /
            (-(ε.1 : ℂ)))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-a)) := by
    exact h_lim_real.comp Filter.tendsto_comap
  have h_end : -a = (bcfOcyContour r).1 := by
    simp only [a, bcfOcyContour]
    push_cast
    ring
  have hfun :
      (fun ε : PositiveTime => bcfQLogPoint ε r)
        =ᶠ[comap Subtype.val (𝓝[>] (0 : ℝ))]
      (fun ε : PositiveTime =>
        Complex.log (OpenMathHelpers.bcfRayExtension r ε.1) /
          (-(ε.1 : ℂ))) :=
    Filter.Eventually.of_forall h_expr
  rw [← h_end]
  exact h_lim_sub.congr' hfun.symm

end
end KPZErgodicity.GridTail
