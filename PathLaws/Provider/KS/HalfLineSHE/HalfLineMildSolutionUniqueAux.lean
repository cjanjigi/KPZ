module

public import GreensCDRP.GaussianAdapters.HeatKernel
import KPZInvariance.Chaos.KernelGapIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private theorem heat_sq_mul_exp_integral (u x a : ℝ) (hu : 0 < u) :
    Integrable (fun y => heat u (x - y) ^ 2 * Real.exp (a * y)) ∧
    (∫ y, heat u (x - y) ^ 2 * Real.exp (a * y)) =
      (2 * Real.sqrt Real.pi * Real.sqrt u)⁻¹ * Real.exp (u * a ^ 2 / 4 + a * x) := by
  obtain ⟨hi, hv⟩ := KPZInvariance.heat_sq_integral_exp u x a hu
  refine ⟨hi, hv.trans ?_⟩
  rw [Real.sqrt_mul Real.pi_pos.le]
  congr 2 <;> ring

private theorem half_kernel_mass (t : ℝ) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ * Real.exp (-(t - s)))) ≤ 1 / 2 := by
  let k : ℝ → ℝ := fun u => (2 * Real.sqrt Real.pi)⁻¹ *
    (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))
  have hk (u : ℝ) (hu : 0 < u) :
      (2 * Real.sqrt Real.pi * Real.sqrt u)⁻¹ * Real.exp (-u) = k u := by
    simp only [k, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, mul_inv, mul_assoc]
  have hi : IntegrableOn k (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := -(1 / 2 : ℝ)) (p := 1) (b := 1) (by norm_num) one_pos one_pos
    simp only [Real.rpow_one, neg_one_mul] at h
    exact h.const_mul _
  have hv : (∫ u in Ioi (0 : ℝ), k u) = 1 / 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1)
      (by norm_num) one_pos
    norm_num [Real.Gamma_one_half_eq] at h
    change (∫ u in Ioi (0 : ℝ), (2 * Real.sqrt Real.pi)⁻¹ *
      (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) = 1 / 2
    rw [integral_const_mul, h]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
  have hmp := volume.measurePreserving_sub_left t
  have he : MeasurableEmbedding (fun s : ℝ => t - s) := (Homeomorph.subLeft t).measurableEmbedding
  calc
    _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (k (t - s)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs => congrArg ENNReal.ofReal
        (hk _ (sub_pos.mpr hs.2))
    _ ≤ ∫⁻ s in (fun s : ℝ => t - s) ⁻¹' Ioi 0, ENNReal.ofReal (k (t - s)) :=
      lintegral_mono_set fun s hs => sub_pos.mpr hs.2
    _ = ∫⁻ u in Ioi 0, ENNReal.ofReal (k u) :=
      hmp.setLIntegral_comp_preimage_emb he (fun u => ENNReal.ofReal (k u)) (Ioi 0)
    _ = 1 / 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi, hv]
      · rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)

/-- The homogeneous Volterra estimate for the difference of two mild solutions,
Dunlap–Sørensen lines 1714–1716 invoke well-posedness without an argument.
This formalization supplies uniqueness in the controller-chosen solution class by a weighted
Volterra iteration, whose time kernel has mass at most one half. -/
theorem halfLineDifferenceMoment_eq_zero (a T C : ℝ) (hC : 0 ≤ C)
    (f : ℝ × ℝ → ℝ≥0∞)
    (hb : ∀ s ∈ Ioc 0 T, ∀ y, f (s, y) ≤ ENNReal.ofReal (C * Real.exp (a * y)))
    (hvol : ∀ t ∈ Ioc 0 T, ∀ x,
      f (t, x) ≤ ∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * f (s, y)) :
    ∀ t ∈ Ioc 0 T, ∀ x, f (t, x) = 0 := by
  let rate := a ^ 2 / 4 + 1
  let weight (t x : ℝ) := ENNReal.ofReal (Real.exp (rate * t + a * x))
  have hbase : ∀ t ∈ Ioc 0 T, ∀ x, f (t, x) ≤ ENNReal.ofReal C * weight t x := by
    intro t ht x
    rw [← ENNReal.ofReal_mul hC]
    refine (hb t ht x).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    exact le_add_of_nonneg_left (mul_nonneg (by dsimp [rate]; positivity) ht.1.le)
  -- One inverse-square-root convolution halves any uniform bound in the weighted norm.
  have hstep (n : ℕ) (ih : ∀ t ∈ Ioc 0 T, ∀ x,
      f (t, x) ≤ ENNReal.ofReal C * (1 / 2) ^ n * weight t x)
      (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) :
      (∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * f (s, y)) ≤
        ENNReal.ofReal C * (1 / 2) ^ (n + 1) * weight t x := by
    let c : ℝ≥0∞ := ENNReal.ofReal C * (1 / 2) ^ n * weight t x
    have hspace (s : ℝ) (hs : s ∈ Ioo 0 t) :
        (∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * f (s, y)) ≤
          c * ENNReal.ofReal
            ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ * Real.exp (-(t - s))) := by
      have hst := sub_pos.mpr hs.2
      obtain ⟨hi, hv⟩ := heat_sq_mul_exp_integral (t - s) x a hst
      have hgauss : (∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2 *
          Real.exp (a * y))) = ENNReal.ofReal
            ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ *
              Real.exp ((t - s) * a ^ 2 / 4 + a * x)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity), hv]
      have hconst : ENNReal.ofReal C * (1 / 2 : ℝ≥0∞) ^ n *
          ENNReal.ofReal (Real.exp (rate * s)) ≠ ⊤ := by finiteness
      calc
        _ ≤ ∫⁻ y, (ENNReal.ofReal C * (1 / 2) ^ n *
              ENNReal.ofReal (Real.exp (rate * s))) *
            ENNReal.ofReal (heat (t - s) (x - y) ^ 2 * Real.exp (a * y)) := by
          apply lintegral_mono
          intro y
          refine (mul_le_mul' le_rfl (ih s ⟨hs.1, hs.2.le.trans ht.2⟩ y)).trans_eq ?_
          simp only [weight, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul (sq_nonneg _)]
          ac_rfl
        _ = _ := by
          rw [lintegral_const_mul' _ _ hconst, hgauss]
          dsimp only [c, weight]
          simp only [mul_assoc]
          congr 2
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [mul_left_comm, mul_left_comm (Real.exp (rate * t + a * x)), ← Real.exp_add,
            ← Real.exp_add]
          congr 2
          dsimp [rate]
          ring
    calc
      _ ≤ ∫⁻ s in Ioo 0 t, c * ENNReal.ofReal
          ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ * Real.exp (-(t - s))) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hspace)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by dsimp [c, weight]; finiteness), pow_succ]
        exact (mul_le_mul' (le_refl c) (half_kernel_mass t)).trans_eq (by dsimp [c]; ac_rfl)
  -- Iterate the bound on the weighted spatial supremum, uniformly up to time T.
  have hiter (n : ℕ) : ∀ t ∈ Ioc 0 T, ∀ x,
      f (t, x) ≤ ENNReal.ofReal C * (1 / 2) ^ n * weight t x := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hbase
    | succ n ih => exact fun t ht x => (hvol t ht x).trans (hstep n ih t ht x)
  intro t ht x
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal C * (1 / 2) ^ n * weight t x) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hp (Or.inr ENNReal.ofReal_ne_top))
      (b := weight t x) (Or.inr ENNReal.ofReal_ne_top)
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    fun n => hiter n t ht x)

end PathLaws.KS

end
