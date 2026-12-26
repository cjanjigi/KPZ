module

public import PathLaws.Frozen.KS.BridgeReflection.G
public import PathLaws.Frozen.KS.BridgeReflection.GPlus

@[expose] public section

/-! Provider for `PathLaws.KS.GPlus_eq_reflection` from Dunlap–Sørensen, `eq:Gepslimit`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The killed heat kernel equals the difference of the free and reflected
densities with the nonnegative-endpoint indicator (`eq:Gepslimit`, lines
1760–1764). The reflection identity cited at line 1764 is represented by the
existing `killedHalfLineDensity`; this proof matches its half-duration
variance to the unit-rate free kernel and reconciles its endpoint cutoff with
the paper's indicator. -/
theorem GPlus_eq_reflection_provider (t x s y : ℝ) (hst : s < t) :
    GPlus t x s y hst =
      (G ⟨t - s, sub_pos.mpr hst⟩ (x - y) - G ⟨t - s, sub_pos.mpr hst⟩ (x + y)) *
        (if 0 ≤ x ∧ 0 ≤ y then 1 else 0) := by
  classical
  have hts : 0 < t - s := sub_pos.mpr hst
  -- Match the variance of the killed density with the free heat kernel.
  have hG (z : ℝ) :
      G ⟨t - s, sub_pos.mpr hst⟩ z =
        gaussianPDFReal 0 (((t - s) / 2).toNNReal * 2) z := by
    rw [G, GreensCDRP.heat_eq_centered_gaussianPDFReal hts]
    have hhalf : 0 < (t - s) / 2 := half_pos hts
    have hhalf_coe : (((t - s) / 2).toNNReal : ℝ) = (t - s) / 2 :=
      Real.coe_toNNReal _ hhalf.le
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, NNReal.coe_mul, hhalf_coe]
    norm_num
  -- Reconcile the strict endpoint cutoff with the nonnegative indicator.
  by_cases hy : 0 ≤ y
  · have hy_coe : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy
    by_cases hx : 0 ≤ x
    · rcases hx.eq_or_lt with hxzero | hxpos
      · subst x
        have hsym := GaussianAnalysis.gaussianPDFReal_centered_sub_comm
          (((t - s) / 2).toNNReal * 2) y 0
        simp [GPlus, killedHalfLineDensity, hG, hy, hy_coe] at hsym ⊢
        rw [hsym, sub_self]
      · simp [GPlus, killedHalfLineDensity, hG, hx, hxpos, hy, hy_coe, mul_comm]
    · have hxlt : x < 0 := lt_of_not_ge hx
      have hxnot : ¬0 < x := not_lt_of_ge hxlt.le
      simp [GPlus, killedHalfLineDensity, hG, hx, hxnot, hy, hy_coe]
  · have hy' : y.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hy)
    simp [GPlus, killedHalfLineDensity, hy, hy']

end PathLaws.KS
