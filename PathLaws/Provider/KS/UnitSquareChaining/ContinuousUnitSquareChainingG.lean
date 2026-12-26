module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingG

/-! Continuity of the modulus in Dunlap–Sørensen, equation `eq:sIbd`. -/


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

namespace OpenMathHelpers

/-- The expression for `g`, regarded as a function on the real line. -/
local notation "unitSquareRawG" => (fun x : ℝ => ite (x = 0) 0 (√x * Real.log (2 / x) ^ (2 / 3 : ℝ)))

/-- An explicit comparison function which tends to zero at the origin. -/
local notation "unitSquareBound" => (fun x : ℝ => (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) * √(√x))

/-- The logarithm grows more slowly than the fourth root. -/
private lemma log_le_four_mul_rpow_one_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_rpow_div (x := t) (ε := (1 / 4 : ℝ)) ht.le (by norm_num)
  convert h using 1; norm_num; ring

/-- A bound tailored to the logarithm occurring in `unitSquareRawG`. -/
private lemma log_two_div_le {x : ℝ} (hx : 0 < x) :
    Real.log (2 / x) ≤
      (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) / x ^ (1 / 4 : ℝ) := by
  have ht : 0 < 2 / x := div_pos (by norm_num) hx
  calc
    Real.log (2 / x) ≤ 4 * (2 / x) ^ (1 / 4 : ℝ) :=
      log_le_four_mul_rpow_one_quarter ht
    _ = (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) / x ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      ring

private lemma log_two_div_nonneg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ Real.log (2 / x) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ hx).2
  linarith

/-- The power calculation used to simplify the comparison bound. -/
private lemma sqrt_mul_div_rpow {A x : ℝ} (hA : 0 ≤ A) (hx : 0 < x) :
    √x * (A / x ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) =
      A ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by
  have hx0 : 0 ≤ x := hx.le
  have hsqrt : √x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hpow : (x ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) = x ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_mul hx0]
    congr 1
    norm_num
  have hadd : x ^ (1 / 2 : ℝ) =
      x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  have hxp : x ^ (1 / 6 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hx _)
  rw [Real.div_rpow hA (Real.rpow_nonneg hx0 _), hpow, hsqrt, hadd]
  field_simp [hxp]

/-- On the unit interval, the power occurring in the auxiliary estimate is
bounded by the iterated square root. -/
private lemma rpow_one_third_le_sqrt_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ (1 / 3 : ℝ) ≤ √(√x) := by
  have hs : √(√x) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
    norm_num
  rw [hs]
  exact Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num) (by norm_num)

private lemma unitSquareRawG_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ unitSquareRawG x := by
  by_cases h : x = 0
  · simp [h]
  · have hx : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
    have hlog : 0 ≤ Real.log (2 / x) := log_two_div_nonneg hx hx1
    simp only [ite_eq_right h]
    exact mul_nonneg (Real.sqrt_nonneg x) (Real.rpow_nonneg hlog _)

private lemma unitSquareRawG_le_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unitSquareRawG x ≤ unitSquareBound x := by
  by_cases h : x = 0
  · subst x
    simp
  · have hx : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
    have hlog0 : 0 ≤ Real.log (2 / x) := log_two_div_nonneg hx hx1
    have hlog : Real.log (2 / x) ≤
        (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) / x ^ (1 / 4 : ℝ) :=
      log_two_div_le hx
    have hp : Real.log (2 / x) ^ (2 / 3 : ℝ) ≤
        ((4 * (2 : ℝ) ^ (1 / 4 : ℝ)) / x ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hlog0 hlog (by norm_num)
    calc
      unitSquareRawG x = √x * Real.log (2 / x) ^ (2 / 3 : ℝ) := by
        simp [h]
      _ ≤ √x *
          ((4 * (2 : ℝ) ^ (1 / 4 : ℝ)) / x ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg x)
      _ = (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
        sqrt_mul_div_rpow (A := 4 * (2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity) hx
      _ ≤ (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) * √(√x) :=
        mul_le_mul_of_nonneg_left
          (rpow_one_third_le_sqrt_sqrt hx0 hx1)
          (Real.rpow_nonneg (by positivity) _)
      _ = unitSquareBound x := rfl

private lemma tendsto_unitSquareBound_zero :
    Filter.Tendsto unitSquareBound
      (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
  have hs : Continuous (fun x : ℝ => √(√x)) :=
    Real.continuous_sqrt.comp Real.continuous_sqrt
  have hcont : ContinuousAt unitSquareBound 0 := by
    exact continuousAt_const.mul hs.continuousAt
  have hzero : unitSquareBound 0 = 0 := by
    simp []
  change Filter.Tendsto unitSquareBound (nhds 0) (nhds (unitSquareBound 0)) at hcont
  rw [hzero] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- At the origin, squeeze the function in `eq:sIbd` between zero and a
comparison function tending to zero. -/
private lemma tendsto_unitSquareRawG_zero :
    Filter.Tendsto unitSquareRawG
      (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
  refine squeeze_zero' (g := unitSquareBound) ?_ ?_ tendsto_unitSquareBound_zero
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact unitSquareRawG_nonneg hx.1 hx.2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact unitSquareRawG_le_bound hx.1 hx.2

/-- For `eq:sIbd`, use the squeeze at zero and compose continuous functions
on the positive branch. -/
private lemma continuousOn_unitSquareRawG :
    ContinuousOn unitSquareRawG (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  -- Use the bound at zero and ordinary continuity at positive points.
  by_cases h0 : x = 0
  · subst x
    change Filter.Tendsto unitSquareRawG
      (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds (unitSquareRawG 0))
    have hz : unitSquareRawG 0 = 0 := by
      simp []
    rw [hz]
    exact tendsto_unitSquareRawG_zero
  · have htwo : (2 : ℝ) / x ≠ 0 := div_ne_zero (by norm_num) h0
    have hdiv : ContinuousAt (fun y : ℝ => 2 / y) x :=
      continuousAt_const.div continuousAt_id h0
    have hlog : ContinuousAt (fun y : ℝ => Real.log (2 / y)) x := by
      have h := ContinuousAt.comp (x := x) (f := fun y : ℝ => 2 / y)
        (g := Real.log) (Real.continuousAt_log htwo) hdiv
      simpa only [Function.comp_def] using h
    have hpow : ContinuousAt
        (fun y : ℝ => Real.log (2 / y) ^ (2 / 3 : ℝ)) x := by
      exact (Real.continuous_rpow_const (q := (2 / 3 : ℝ)) (by norm_num)).continuousAt.comp hlog
    have hbranch : ContinuousAt
        (fun y : ℝ => √y * Real.log (2 / y) ^ (2 / 3 : ℝ)) x :=
      Real.continuous_sqrt.continuousAt.mul hpow
    have hev : ∀ᶠ y in nhds x, y ≠ 0 := by
      exact isOpen_ne.mem_nhds h0
    have heq :
        (fun y : ℝ => √y * Real.log (2 / y) ^ (2 / 3 : ℝ)) =ᶠ[nhds x]
          unitSquareRawG := by
      filter_upwards [hev] with y hy
      simp [hy]
    exact (hbranch.congr_of_eventuallyEq heq.symm).continuousWithinAt

end OpenMathHelpers

/-- Dunlap–Sørensen assert that the function `g` in `eq:sIbd` is continuous
on the closed unit interval. The proof supplied here squeezes at zero using a
logarithmic growth bound and composes continuous functions at positive points. -/
theorem continuous_unitSquareChainingG_provider : Continuous unitSquareChainingG := by
  -- Restrict the continuous expression to the closed unit interval.
  have h := continuousOn_iff_continuous_domRestrict.mp
    OpenMathHelpers.continuousOn_unitSquareRawG
  change Continuous ((Set.Icc (0 : ℝ) 1).domRestrict (fun x : ℝ => ite (x = 0) 0 (√x * Real.log (2 / x) ^ (2 / 3 : ℝ))))
  exact h
