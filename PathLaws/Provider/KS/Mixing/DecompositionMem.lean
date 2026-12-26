module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.V
public import PathLaws.Provider.KS.Spaces.Instances

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- The decomposition height remains in the KPZ carrier (S Lemma 4.1,
`lem:A_map`, line 1921). -/
theorem decomposition_mem_provider (f : ↥GreensCDRP.ckpz) (t : ℝ) :
    (fun x : ℝ => f.1 x - Real.log ((Real.exp (t * x) + 1) / 2)) ∈ GreensCDRP.ckpz := by
  have hpos : ∀ x : ℝ, 0 < (Real.exp (t * x) + 1) / 2 := by
    intro x
    have hx : 0 < Real.exp (t * x) := Real.exp_pos _
    linarith
  have hqcont : Continuous (fun x : ℝ => (Real.exp (t * x) + 1) / 2) := by
    fun_prop
  have hlogcont : Continuous (fun x : ℝ => Real.log ((Real.exp (t * x) + 1) / 2)) := by
    exact hqcont.log (fun x => ne_of_gt (hpos x))
  refine ⟨f.2.1.sub hlogcont, ?_⟩
  intro a ha
  have hfin := f.property.right a ha
  have hreal : ∀ x : ℝ,
      Real.exp (-(a * x ^ 2)) *
          Real.exp (f.1 x - Real.log ((Real.exp (t * x) + 1) / 2)) ≤
        2 * (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) := by
    intro x
    have hrewrite :
        Real.exp (f.1 x - Real.log ((Real.exp (t * x) + 1) / 2)) =
          Real.exp (f.1 x) / ((Real.exp (t * x) + 1) / 2) := by
      rw [Real.exp_sub, Real.exp_log (hpos x)]
    rw [hrewrite]
    have hlin : (1 : ℝ) ≤ 2 * ((Real.exp (t * x) + 1) / 2) := by
      have hx : 0 < Real.exp (t * x) := Real.exp_pos _
      linarith
    have hdiv :
        Real.exp (f.1 x) / ((Real.exp (t * x) + 1) / 2) ≤
          2 * Real.exp (f.1 x) := by
      apply (div_le_iff₀ (hpos x)).2
      calc
        Real.exp (f.1 x) = Real.exp (f.1 x) * 1 := by ring
        _ ≤ Real.exp (f.1 x) * (2 * ((Real.exp (t * x) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ = (2 * Real.exp (f.1 x)) * ((Real.exp (t * x) + 1) / 2) := by ring
    calc
      Real.exp (-(a * x ^ 2)) *
          (Real.exp (f.1 x) / ((Real.exp (t * x) + 1) / 2)) ≤
          Real.exp (-(a * x ^ 2)) * (2 * Real.exp (f.1 x)) :=
        mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = 2 * (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) := by ring
  have hbound : ∀ x : ℝ,
      ENNReal.ofReal
          (Real.exp (-(a * x ^ 2)) *
            Real.exp (f.1 x - Real.log ((Real.exp (t * x) + 1) / 2))) ≤
        2 * ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) := by
    intro x
    calc
      ENNReal.ofReal
          (Real.exp (-(a * x ^ 2)) *
            Real.exp (f.1 x - Real.log ((Real.exp (t * x) + 1) / 2))) ≤
          ENNReal.ofReal
            (2 * (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) :=
        ENNReal.ofReal_le_ofReal (hreal x)
      _ = 2 * ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal
        (Real.exp (-(a * x ^ 2)) *
          Real.exp (f.1 x - Real.log ((Real.exp (t * x) + 1) / 2)))) ≤
        ∫⁻ x : ℝ,
          2 * ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) :=
      MeasureTheory.lintegral_mono hbound
    _ = 2 * (∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) := by
      simp [MeasureTheory.lintegral_const_mul']
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hfin


end PathLaws.KS

end
