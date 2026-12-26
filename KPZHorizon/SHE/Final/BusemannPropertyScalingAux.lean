module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannRecoveryIntegrand
public import KPZHorizon.Frozen.SHE.Busemann.IsShePointLogRatio
public import KPZHorizon.Frozen.SHE.Busemann.IsShePointBusemannLimit
public import KPZErgodicity.Frozen.Main.PointLimit.IsPointBusemannLimit
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZHorizon.SHE.BusemannStaticRatioScaling
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

open Filter
open MeasureTheory KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- H `eqn:buselim` and `Zbeq`: positive space-time dilation changes the
asymptotic direction of a source path by the ratio of its spatial and temporal
scale factors. -/
theorem she_scaled_source_direction (z : ℝ → ℝ) (lam a c : ℝ)
    (hc : 0 < c)
    (hz : Tendsto (fun r => z r / |r|) atBot (𝓝 lam)) :
    Tendsto (fun u => (a * z (u / c)) / |u|) atBot (𝓝 (a / c * lam)) := by
  -- Reparameterize time and use positivity to scale the absolute value.
  have ht : Tendsto (fun u : ℝ => u / c) atBot atBot :=
    (tendsto_div_const_atBot_of_pos hc).2 tendsto_id
  have h := (hz.comp ht).const_mul (a / c)
  apply h.congr'
  filter_upwards [] with u
  simp only [Function.comp_apply] at *
  rw [abs_div, abs_of_pos hc]
  field_simp

/-- H `eqn:buselim` and `Zbeq` (KH-E3): a positive terminal-over-initial point ratio
becomes the logarithmic point ratio for the scaled Green kernel, retaining
both strict-time and positivity guards. -/
theorem she_scaled_point_log_ratio
    (z : GreensCDRP.NormalizedGreenFunction) (β : PathLaws.Queues.PositiveTemperature)
    (r w s x t y v : ℝ) (hv : 0 < v)
    (hratio : is_point_source_ratio z (β.1 ^ 4 * r) (β.1 ^ 2 * w)
      (β.1 ^ 4 * s) (β.1 ^ 2 * x) (β.1 ^ 4 * t) (β.1 ^ 2 * y) v) :
    is_she_point_log_ratio (sheUnitTemperatureGreen z β.1 β.2) r w ((s,x),(t,y))
      (Real.log v) := by
  obtain ⟨hrs', hrt', hden, heq⟩ := hratio
  have hc : 0 < β.1 ^ 4 := pow_pos β.2 4
  have ha : 0 < β.1 ^ 2 := pow_pos β.2 2
  have hrs : r < s := (mul_lt_mul_iff_right₀ hc).mp hrs'
  have hrt : r < t := (mul_lt_mul_iff_right₀ hc).mp hrt'
  have hnum : 0 < AppendixC.green z (β.1 ^ 4 * r) (β.1 ^ 2 * w)
      (β.1 ^ 4 * t) (β.1 ^ 2 * y) hrt' := by
    have hp := mul_pos hv hden
    rw [heq, div_mul_cancel₀ _ hden.ne'] at hp
    exact hp
  refine ⟨hrs, hrt, ?_, ?_, ?_⟩
  · simpa only [sheUnitTemperatureGreen, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
      GreensCDRP.sheGreen, AppendixC.green] using mul_pos ha hden
  · simpa only [sheUnitTemperatureGreen, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
      GreensCDRP.sheGreen, AppendixC.green] using mul_pos ha hnum
  · simp only [sheUnitTemperatureGreen, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
      GreensCDRP.sheGreen]
    dsimp only [AppendixC.green] at heq
    rw [mul_div_mul_left _ _ ha.ne', ← heq]

/-- H `eqn:buselim`: on a family bounded away from zero, a uniform positive
ratio estimate gives a uniform logarithmic estimate. -/
theorem she_log_ratio_uniform (k eps : ℝ) (hk : 0 < k) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ m v : ℝ, k ≤ m → |v - m| < delta →
      0 < v ∧ |Real.log v - Real.log m| < eps := by
  have hc := (Metric.continuousAt_iff.mp (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0))) eps heps
  obtain ⟨eta, heta, hlog⟩ := hc
  let d := min eta (1 / 2)
  have hd : 0 < d := lt_min heta (by norm_num)
  refine ⟨k * d, mul_pos hk hd, ?_⟩
  intro m v hm hv
  have hmp : 0 < m := lt_of_lt_of_le hk hm
  have hdle : d ≤ 1 / 2 := min_le_right _ _
  have hde : d ≤ eta := min_le_left _ _
  have hvm : |v - m| < m * d := lt_of_lt_of_le hv (mul_le_mul_of_nonneg_right hm hd.le)
  have hpos : 0 < v := by
    have hb := (abs_lt.mp hvm).1
    nlinarith
  have hdist : dist (v / m) 1 < eta := by
    rw [Real.dist_eq, div_sub_one hmp.ne', abs_div, abs_of_pos hmp]
    apply lt_of_lt_of_le _ hde
    exact (div_lt_iff₀ hmp).2 (by simpa only [mul_comm] using hvm)
  have h := hlog hdist
  rw [Real.dist_eq, Real.log_one, sub_zero, Real.log_div hpos.ne' hmp.ne'] at h
  exact ⟨hpos, h⟩

/-- H `eqn:buselim` and `Zbeq`: the compact-uniform point limit at unit
temperature transfers to the scaled Green field and source direction. -/
theorem she_scaled_point_limit
    (z : GreensCDRP.NormalizedGreenFunction) (β : PathLaws.Queues.PositiveTemperature)
    (b : SignedCocycle) (lam : ℝ) (hlam : lam / β.1 ^ 2 ∈ equalSignDomain b)
    (hunit : is_point_busemann_limit z b ⟨lam / β.1 ^ 2, hlam⟩) :
    is_she_point_busemann_limit (sheUnitTemperatureGreen z β.1 β.2)
      (sheScaledBusemann β b lam .plus) lam := by
  let a := β.1 ^ 2
  let c := β.1 ^ 4
  have hc : 0 < c := pow_pos β.2 4
  let E : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => ((c * q.1.1, a * q.1.2), (c * q.2.1, a * q.2.2))
  have hE : Continuous E := by fun_prop
  intro path hp K hK eps heps
  -- Compactness bounds the exponent uniformly away from zero.
  obtain ⟨M, _, hbound⟩ := ((hK.image hE).image (b (lam / β.1 ^ 2) .plus).continuous).isBounded.exists_pos_norm_le
  obtain ⟨delta, hdelta, hlog⟩ := she_log_ratio_uniform (Real.exp (-M)) eps (Real.exp_pos _) heps
  obtain ⟨C, hC, hbox⟩ := (hK.image hE).isBounded.exists_pos_norm_le
  obtain ⟨R, d, hR, hd, hratio⟩ := hunit C delta hC hdelta
  -- A dilated path has direction lambda / beta^2 at unit temperature.
  have hp' := she_scaled_source_direction path lam a c hc hp
  have hdir : a / c * lam = lam / β.1 ^ 2 := by
    dsimp [a, c]
    have hb : β.1 ≠ 0 := β.2.ne'
    field_simp
  rw [hdir] at hp'
  have hnear := (Metric.tendsto_nhds.mp hp') d hd
  obtain ⟨Rpath, hpath⟩ := eventually_atBot.mp hnear
  refine ⟨min (R / c) (Rpath / c), ?_⟩
  intro r hr q hq
  have hcr : c * r ≤ R := by
    have := (le_div_iff₀ hc).mp (le_trans hr (min_le_left _ _))
    simpa only [mul_comm] using this
  have hcpath : c * r ≤ Rpath := by
    have := (le_div_iff₀ hc).mp (le_trans hr (min_le_right _ _))
    simpa only [mul_comm] using this
  have hcrneg : c * r < 0 := lt_of_le_of_lt hcr hR
  have hnear' := hpath (c * r) hcpath
  have hpatharg : c * r / c = r := mul_div_cancel_left₀ r hc.ne'
  have hcone : |(a * path r) / (c * r) + lam / β.1 ^ 2| < d := by
    rw [Real.dist_eq, hpatharg, abs_of_neg hcrneg] at hnear'
    rw [div_neg] at hnear'
    have heq : -(a * path r / (c * r)) - lam / β.1 ^ 2 =
        -(a * path r / (c * r) + lam / β.1 ^ 2) := by ring
    rw [heq, abs_neg] at hnear'
    exact hnear'
  have hqbox : E q ∈ ratioEndpointBox C := by
    simpa only [ratioEndpointBox, Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, and_assoc] using hbox (E q) ⟨q, hq, rfl⟩
  obtain ⟨v, hv, hvclose⟩ := hratio (c * r) hcr (a * path r) hcone (E q) hqbox
  have hM' : -M ≤ b (lam / β.1 ^ 2) .plus (E q) := by
    have := hbound _ ⟨E q, ⟨q, hq, rfl⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_le] at this
    exact this.1
  have hmin : Real.exp (-M) ≤ Real.exp (b (lam / β.1 ^ 2) .plus (E q)) :=
    Real.exp_le_exp.mpr hM'
  have hs : b (lam / β.1 ^ 2) .minus = b (lam / β.1 ^ 2) .plus := hlam
  have hvclose' : |v - Real.exp (b (lam / β.1 ^ 2) .plus (E q))| < delta := by
    simpa only [unsignedBusemann, ContinuousMap.coe_mk, Function.comp_apply, hs] using hvclose
  obtain ⟨hvpos, hvlog⟩ := hlog _ _ hmin hvclose'
  refine ⟨Real.log v, ?_, ?_⟩
  · exact she_scaled_point_log_ratio z β r (path r) q.1.1 q.1.2 q.2.1 q.2.2 v hvpos hv
  · simpa only [Real.log_exp, sheScaledBusemann, ContinuousMap.coe_mk, E, a, c] using hvlog

/-- H `itm:SHEBuseevolve` and `Zbeq`: recovery at unit temperature transfers
to the dilated kernel, with integrability and the spatial Jacobian included.
The unit recovery identity is the one in `original_busemann_properties_provider`. -/
theorem she_scaled_busemann_recovery
    (z : GreensCDRP.NormalizedGreenFunction) (β : PathLaws.Queues.PositiveTemperature)
    (b : SignedCocycle) (s x r t y lam : ℝ) (sig : BusemannSign) (hrt : r < t)
    (hunit : let h := mul_lt_mul_of_pos_left hrt (pow_pos β.2 4)
      let f := signedRecoveryIntegrand z (b (lam / β.1 ^ 2) sig)
        (β.1 ^ 4 * s) (β.1 ^ 2 * x) (β.1 ^ 4 * r)
        (β.1 ^ 4 * t) (β.1 ^ 2 * y) h
      Integrable f ∧ Real.exp (b (lam / β.1 ^ 2) sig
        ((β.1 ^ 4 * s, β.1 ^ 2 * x), (β.1 ^ 4 * t, β.1 ^ 2 * y))) = ∫ u, f u) :
    let f := sheBusemannRecoveryIntegrand (sheUnitTemperatureGreen z β.1 β.2)
      (sheScaledBusemann β b lam sig) s x r t y hrt
    Integrable f ∧ Real.exp (sheScaledBusemann β b lam sig ((s,x),(t,y))) = ∫ u, f u := by
  let a := β.1 ^ 2
  have ha : 0 < a := pow_pos β.2 2
  have hane : a ≠ 0 := ha.ne'
  let h := mul_lt_mul_of_pos_left hrt (pow_pos β.2 4)
  let F := signedRecoveryIntegrand z (b (lam / β.1 ^ 2) sig)
    (β.1 ^ 4 * s) (β.1 ^ 2 * x) (β.1 ^ 4 * r)
    (β.1 ^ 4 * t) (β.1 ^ 2 * y) h
  -- The Green multiplier is exactly the Jacobian of spatial dilation.
  have hf : (fun u => sheBusemannRecoveryIntegrand (sheUnitTemperatureGreen z β.1 β.2)
      (sheScaledBusemann β b lam sig) s x r t y hrt u) =
      (fun u => a * F (a * u)) := by
    funext u
    simp only [sheBusemannRecoveryIntegrand, sheUnitTemperatureGreen,
      ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      smul_eq_mul, sheScaledBusemann, signedRecoveryIntegrand, F, a]
    ring
  dsimp only
  change Integrable (fun u => sheBusemannRecoveryIntegrand
      (sheUnitTemperatureGreen z β.1 β.2) (sheScaledBusemann β b lam sig)
      s x r t y hrt u) ∧ _
  rw [hf]
  constructor
  · exact ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hane) _).trans
      (integrable_comp_mul_left_iff F hane)).mpr hunit.1
  · change Real.exp (b (lam / β.1 ^ 2) sig
      ((β.1 ^ 4 * s, β.1 ^ 2 * x), (β.1 ^ 4 * t, β.1 ^ 2 * y))) = _
    rw [hunit.2, integral_const_mul, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hane,
      one_mul]

end KPZHorizon

end
