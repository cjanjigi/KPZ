module

public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.HeightClassification.HasHeightSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts
import PathLaws.Brownian.MaximalTail

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory Filter AppendixCExtension
open scoped Topology

-- The two slope filters in inv-n.9 and KPZinv-n.9 see arbitrarily large distances.
private theorem identify_slopes {f : ℝ → ℝ} {am ap lam : ℝ}
    (hm : Tendsto (fun x : Set.Iio (0 : ℝ) => (x : ℝ)⁻¹ * f x)
      (comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) (𝓝 am))
    (hp : Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)⁻¹ * f x)
      (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) (𝓝 ap))
    (h : Tendsto (fun x => x⁻¹ * f x) (comap (fun x : ℝ => |x|) atTop) (𝓝 lam)) :
    am = lam ∧ ap = lam := by
  let : (comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.mpr (eventually_lt_atBot 0))
  let : (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.mpr (eventually_gt_atTop 0))
  exact ⟨tendsto_nhds_unique hm (h.comp (tendsto_comap_iff.mpr
    (tendsto_abs_atBot_atTop.comp tendsto_comap))),
    tendsto_nhds_unique hp (h.comp (tendsto_comap_iff.mpr
    (tendsto_abs_atTop_atTop.comp tendsto_comap)))⟩

variable (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)

include hQ in
private theorem domain_probability (lam : ℝ) :
    IsProbabilityMeasure (Measure.comap
      (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q) := by
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
  filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
  exact ⟨⟨b, hb⟩, rfl⟩

include hQ in
private theorem brownian_log_growth (lam : ℝ) :
    ∀ᵐ b ∂Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q,
      Tendsto (fun x : ℝ => x⁻¹ * Real.log (Real.exp (b.1 x + lam * x)))
        (comap (fun x : ℝ => |x|) atTop) (𝓝 lam) ∧ b.1 0 = 0 := by
  -- Restrict the two-sided sublinear growth and pinning events to the profile domain.
  have hg := PathLaws.brownian_two_sided_ae_linear_growth_provider Q
    (fun _ : Fin 1 => id) (fun _ => hQ.1) (fun _ => hQ.2.1)
  have he := (ae_restrict_iff_subtype (measurableSet_brownian_profile_domain lam)).mp
    ((hg.and hQ.aemeasurable_and_zero_provider.2).filter_mono ae_restrict_le)
  filter_upwards [he] with b hb
  refine ⟨?_, hb.2⟩
  have ht : Tendsto (fun x : ℝ => |x|) (comap (fun x : ℝ => |x|) atTop) atTop :=
    tendsto_comap
  -- Divide the Brownian bound by distance, then restore the deterministic drift.
  have hz : Tendsto (fun x : ℝ => b.1 x / x) (comap (fun x : ℝ => |x|) atTop) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := (hb.1 (ε / 2) (half_pos hε)).1
    filter_upwards [ht.eventually_ge_atTop R, ht.eventually_gt_atTop 0] with x hx hx0
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ hx0).mpr (hR 0 x hx)).trans_lt (half_lt_self hε)
  have hd := hz.add_const lam
  rw [zero_add] at hd
  apply hd.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with x hx
  rw [Real.log_exp, mul_add, mul_comm x⁻¹, ← div_eq_mul_inv,
    mul_left_comm x⁻¹ lam, inv_mul_cancel₀ (abs_pos.mp hx), mul_one]

include hQ in
/-- In the coupling consequence of `thm:inv-n` (1218–1243), a prescribed Brownian
class marginal determines both deterministic slopes in `inv-n.9`. -/
theorem brownian_class_determines_slopes (lam am ap : ℝ)
    (h : ∀ᵐ q ∂brownianClassLaw Q lam, has_class_log_slopes q am ap) :
    am = lam ∧ ap = lam := by
  -- Test the class limits on the unnormalized exponential representative.
  have hs := ae_of_ae_map continuous_continuousStateClass.measurable.aemeasurable h
  have hb := ae_of_ae_map (measurable_brownian_normalized_profile lam).aemeasurable hs
  let := domain_probability Q hQ lam
  obtain ⟨b, hclass, hg, _⟩ := (hb.and (brownian_log_growth Q hQ lam)).exists
  obtain ⟨hm, hp⟩ := hclass.2 ⟨_, b.2⟩ rfl
  exact identify_slopes (f := fun x => Real.log (Real.exp (b.1 x + lam * x))) hm hp hg

include hQ in
/-- For `thm:KPZinv-n` (1321–1345), the prescribed Brownian drift fixes both
limits in `KPZinv-n.9` on pinned height representatives. -/
theorem brownian_height_determines_slopes (lam am ap : ℝ)
    (h : ∀ᵐ q ∂brownianHeightLaw Q lam, has_height_slopes q am ap) :
    am = lam ∧ ap = lam := by
  -- Pull the height event through logarithm and normalization.
  have hlog := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have hs := ae_of_ae_map hlog.aemeasurable h
  have hb := ae_of_ae_map (measurable_brownian_normalized_profile lam).aemeasurable hs
  let := domain_probability Q hQ lam
  obtain ⟨b, hheight, hg, hzero⟩ := (hb.and (brownian_log_growth Q hQ lam)).exists
  let f : State := normalize ⟨fun x => KPZInvariance.initialProfile b.1 lam x, b.2⟩
  have hn : normalize f.1 = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change f.1.1 x / f.1.1 0 = f.1.1 x
    rw [f.2, div_one]
  -- Pinning removes the additive constant in the representative.
  have hrep : normalizeHeight (logDensityState f).1 = logDensityState f := by
    change logDensityState (normalize (expHeightState (logDensityState f)).1) = _
    rw [exp_log_homeomorphisms_provider.2.2.2.2.2.1 f, hn]
  obtain ⟨hm, hp⟩ := hheight _ hrep
  have hv (x : ℝ) : (logDensityState f).1.1 x = Real.log (Real.exp (b.1 x + lam * x)) := by
    change Real.log (f.1.1 x) = _
    rw [show f.1.1 x = _ from brownian_initial_state_pointwise lam b x, hzero, sub_zero]
  exact identify_slopes (f := (logDensityState f).1.1) hm hp (by simpa only [hv] using hg)

end KPZErgodicity.RealizationTransfer

end
