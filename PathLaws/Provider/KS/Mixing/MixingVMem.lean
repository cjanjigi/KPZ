module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight
public import PathLaws.Provider.KS.Mixing.MixingVMemAux

@[expose] public section

open Filter
open scoped Topology PathLaws.KS.SpaceInstances
namespace PathLaws.KS
private theorem logsum_limit {l : Filter ℝ} {a b : ℝ → ℝ} {t : ℝ}
    (hab : Tendsto (fun x => max (a x / |x|) (b x / |x|)) l (𝓝 t))
    (hx : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x => Real.log ((Real.exp (a x) + Real.exp (b x)) / 2) / |x|) l (𝓝 t) := by
  -- The factor-two error vanishes after division by the distance from zero.
  have hz : Tendsto (fun x : ℝ => Real.log 2 / |x|) l (𝓝 0) := tendsto_const_nhds.div_atTop hx
  have hlo := hab.sub hz
  have he : ∀ᶠ x : ℝ in l, 0 < |x| := hx.eventually_gt_atTop 0
  have hbounds : ∀ᶠ x : ℝ in l,
      max (a x / |x|) (b x / |x|) - Real.log 2 / |x| ≤
        Real.log ((Real.exp (a x) + Real.exp (b x)) / 2) / |x| ∧
      Real.log ((Real.exp (a x) + Real.exp (b x)) / 2) / |x| ≤
        max (a x / |x|) (b x / |x|) := by
    filter_upwards [he] with x hx
    have h := PathLaws.KS.mixing_log_sum_bounds (a x) (b x)
    rw [max_div_div_right (le_of_lt hx)]
    constructor
    · rw [← sub_div]; exact (div_le_div_iff_of_pos_right hx).2 h.1
    · exact (div_le_div_iff_of_pos_right hx).2 h.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlo) hab
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- S `eq:Vdef`: the log-sum of a pair with opposite slopes is V-shaped. -/
theorem mixingV_mem_provider (θ : Set.Ioi (0 : ℝ))
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) (hp : p ∈ Y θ) :
    mixingV p.1 p.2 ∈ V θ := by
  -- The positive-end maximum has slope θ.
  have htop : Tendsto (fun x : ℝ => max (p.1.1 x / |x|) (p.2.1 x / |x|)) atTop (𝓝 θ.1) := by
    have h := hp.1.max hp.2.2.1
    have he : ∀ᶠ x : ℝ in atTop, 0 ≤ x := eventually_ge_atTop 0
    apply Tendsto.congr' ?_ (by simpa [max_eq_right (le_of_lt (neg_lt_self (show 0 < θ.1 from θ.2)))] using h)
    filter_upwards [he] with x hx
    simp [abs_of_nonneg hx]
  -- At the negative end, division by |x| reverses the component slopes.
  have hbot : Tendsto (fun x : ℝ => max (p.1.1 x / |x|) (p.2.1 x / |x|)) atBot (𝓝 θ.1) := by
    have h := hp.2.1.neg.max hp.2.2.2.neg
    have heq : (fun x : ℝ => max (p.1.1 x / |x|) (p.2.1 x / |x|)) =ᶠ[atBot]
        (fun x : ℝ => max (-(p.1.1 x / x)) (-(p.2.1 x / x))) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      simp [abs_of_neg hx, div_neg]
    apply Tendsto.congr' heq.symm
    simpa [max_eq_left (le_of_lt (neg_lt_self (show 0 < θ.1 from θ.2)))] using h
  -- Apply the log-sum squeeze at both ends and unfold the mixing map.
  have ht := logsum_limit htop tendsto_abs_atTop_atTop
  have hb := logsum_limit hbot tendsto_abs_atBot_atTop
  constructor
  · simpa [mixingV, weightedV, GreensCDRP.logCICM, div_eq_mul_inv, add_mul, mul_add, mul_comm, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using ht
  · simpa [mixingV, weightedV, GreensCDRP.logCICM, div_eq_mul_inv, add_mul, mul_add, mul_comm, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hb

end PathLaws.KS
end
