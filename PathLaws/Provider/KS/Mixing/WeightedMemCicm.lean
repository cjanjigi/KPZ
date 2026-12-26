module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Nonnegative, nontrivial linear combinations preserve CICM (S `eq:tildeVdef`, lines 2103–2106). -/
theorem weighted_mem_cicm_provider (f g : ↥GreensCDRP.cicm) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (fun x => a * f.1 x + b * g.1 x) ∈ GreensCDRP.cicm := by
  refine ⟨(continuous_const.mul f.2.1).add (continuous_const.mul g.2.1), ?_, ?_⟩
  · intro x
    have hf := f.2.2.1 x
    have hg := g.2.2.1 x
    have : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      linarith
    rcases this with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hf) (mul_nonneg hb hg.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hf.le) (mul_pos h hg)
  · intro c hc
    let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(c * x ^ 2)) * f.1 x)
    let G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(c * x ^ 2)) * g.1 x)
    have hF : Measurable F := by
      dsimp [F]
      exact ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(c * x ^ 2)))).mul f.2.1).measurable
    have hG : Measurable G := by
      dsimp [G]
      exact ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(c * x ^ 2)))).mul g.2.1).measurable
    have heq : (fun x : ℝ => ENNReal.ofReal (Real.exp (-(c * x ^ 2)) *
        (a * f.1 x + b * g.1 x))) =
        fun x => ENNReal.ofReal a * F x + ENNReal.ofReal b * G x := by
      funext x
      have hf : 0 ≤ Real.exp (-(c * x ^ 2)) * f.1 x :=
        mul_nonneg (Real.exp_pos _).le (f.2.2.1 x).le
      have hg : 0 ≤ Real.exp (-(c * x ^ 2)) * g.1 x :=
        mul_nonneg (Real.exp_pos _).le (g.2.2.1 x).le
      dsimp [F, G]
      rw [show Real.exp (-(c * x ^ 2)) * (a * f.1 x + b * g.1 x) =
        a * (Real.exp (-(c * x ^ 2)) * f.1 x) +
        b * (Real.exp (-(c * x ^ 2)) * g.1 x) by ring,
        ENNReal.ofReal_add (mul_nonneg ha hf) (mul_nonneg hb hg), ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul hb]
    rw [heq]
    rw [lintegral_add_left (μ := MeasureTheory.volume) (f := fun x => ENNReal.ofReal a * F x) (measurable_const.mul hF) (fun x => ENNReal.ofReal b * G x),
      lintegral_const_mul _ hF, lintegral_const_mul _ hG]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (f.2.2.2 c hc),
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (g.2.2.2 c hc)⟩

end PathLaws.KS

end
