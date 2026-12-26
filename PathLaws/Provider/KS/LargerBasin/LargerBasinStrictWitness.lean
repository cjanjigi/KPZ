module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import PathLaws.Provider.KS.LargerBasin.LargerBasinStrictWitnessAux
public import KPZInvariance.SettingAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity Set
open scoped Topology

/-- S, Remark 2.12: the negative- and positive-side linear heights belong to the
larger basin, while the first height has zero slope at positive infinity and
therefore the pair lies outside 𝒴(θ). -/
theorem larger_basin_strict_witness_provider (θ : Ioi (0 : ℝ)) :
    ∃ p : HeightProfile × HeightProfile,
      (∀ x : ℝ, p.1.1 x = θ.1 * max (-x) 0) ∧
      (∀ x : ℝ, p.2.1 x = θ.1 * max x 0) ∧
      p ∈ pairAttractionBasin θ ∧ p ∉ Y θ := by
  -- Both height profiles are continuous, with a common linear envelope.
  let fleft : C(ℝ, ℝ) :=
    ⟨fun x => θ.1 * max (-x) 0, continuous_const.mul (continuous_id.neg.max continuous_const)⟩
  let fright : C(ℝ, ℝ) :=
    ⟨fun x => θ.1 * max x 0, continuous_const.mul (continuous_id.max continuous_const)⟩
  have hleft (x : ℝ) : fleft x ≤ 0 + θ.1 * |x| := by
    change θ.1 * max (-x) 0 ≤ 0 + θ.1 * |x|
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs x) (abs_nonneg x)) θ.2.le
  have hright (x : ℝ) : fright x ≤ 0 + θ.1 * |x| := by
    change θ.1 * max x 0 ≤ 0 + θ.1 * |x|
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self x) (abs_nonneg x)) θ.2.le
  -- Gaussian integrability puts both heights in the KPZ state space.
  have hckpz (f : C(ℝ, ℝ)) (hf : ∀ x, f x ≤ 0 + θ.1 * |x|) : (⇑f) ∈ ckpz :=
    ⟨f.continuous, fun a ha =>
      (KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 θ.1 hf a ha).lintegral_lt_top⟩
  let p : HeightProfile × HeightProfile :=
    (⟨fleft, hckpz fleft hleft⟩, ⟨fright, hckpz fright hright⟩)
  -- The two signed tail conditions give membership in the larger basin.
  have hbasin : p ∈ pairAttractionBasin θ := one_sided_pair_mem_basin θ p
    (fun _ => rfl) (fun _ => rfl)
  -- The first height is zero on the right ray, contradicting the required slope −θ.
  have hzero : Tendsto (fun x : ℝ => p.1.1 x / x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change 0 = θ.1 * max (-x) 0 / x
    rw [max_eq_right (neg_nonpos.mpr hx), mul_zero, zero_div]
  have houtside : p ∉ Y θ := by
    intro hy
    have heq : (0 : ℝ) = -θ.1 := tendsto_nhds_unique hzero hy.1
    exact (neg_lt_zero.mpr θ.2).ne heq.symm
  exact ⟨p, fun _ => rfl, fun _ => rfl, hbasin, houtside⟩

end PathLaws.KS

end
