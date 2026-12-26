module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.10, (42) supplies the Gaussian split variance and
(43) the affine mean. The order and absolute bound of the convex combination,
the variance interval, and the calculation at the second boundary are derived here. -/
theorem ch_two_strip_split_gaussian_parameters
    (n : ℕ) {T M : ℝ} (hT : 3 ≤ T) (hM : 0 ≤ M)
    (x y : Fin (n+1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (hxM : ∀ i, |x i| ≤ M) (hyM : ∀ i, |y i| ≤ M)
    {s : ℝ} (hs : s = 1 ∨ s = T-1) :
    let a : Fin (n+1) → ℝ := fun i => x i + (s / T) * (y i - x i)
    let v : ℝ := s * (T-s) / T
    StrictAnti a ∧ (∀ i, |a i| ≤ M) ∧ (2/3 : ℝ) ≤ v ∧ v ≤ 1 := by
  have hTpos : 0 < T := by linarith
  have hspos : 0 < s := by rcases hs with rfl | rfl <;> linarith
  have hslt : s < T := by rcases hs with rfl | rfl <;> linarith
  -- Both interpolation weights are strictly positive.
  have hwpos : 0 < s / T := div_pos hspos hTpos
  have hwlt : s / T < 1 := (div_lt_one hTpos).2 hslt
  have hwcomp : 0 < 1 - s / T := by linarith
  dsimp only
  constructor
  · -- A convex combination of two strictly decreasing vectors is decreasing.
    intro i j hij
    have hxi := hx hij
    have hyi := hy hij
    have hp := mul_pos hwcomp (sub_pos.mpr hxi)
    have hq := mul_pos hwpos (sub_pos.mpr hyi)
    nlinarith
  constructor
  · -- Each coordinate remains in the common endpoint interval.
    intro i
    have hxb := abs_le.mp (hxM i)
    have hyb := abs_le.mp (hyM i)
    have h₁ := mul_nonneg hwcomp.le (sub_nonneg.mpr hxb.1)
    have h₂ := mul_nonneg hwpos.le (sub_nonneg.mpr hyb.1)
    have h₃ := mul_nonneg hwcomp.le (sub_nonneg.mpr hxb.2)
    have h₄ := mul_nonneg hwpos.le (sub_nonneg.mpr hyb.2)
    have hMabs : |M| = M := abs_of_nonneg hM
    apply le_trans (b := |M|) _ (le_of_eq hMabs)
    rw [hMabs]
    apply abs_le.mpr
    constructor <;> nlinarith
  · -- At either split, the variance reduces to `(T - 1) / T`.
    have hv : s * (T - s) / T = (T - 1) / T := by
      rcases hs with rfl | rfl <;> ring
    rw [hv]
    constructor
    · apply (le_div_iff₀ hTpos).2
      linarith
    · apply (div_le_one hTpos).2
      linarith

end PathLaws.DL
