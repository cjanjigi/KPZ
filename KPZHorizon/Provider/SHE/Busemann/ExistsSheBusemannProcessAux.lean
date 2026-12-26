module

public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
public import KPZHorizon.Frozen.SHE.Busemann.IsShePointBusemannLimit
public import KPZHorizon.OCY.ScalingReadouts
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace KPZHorizon

open Filter KPZErgodicity
open scoped Topology

/-- The continuous Green-field readout in H `Zbeq` is measurable at each
temperature by the joint evaluation theorem `measurable_she_green_readout`. -/
theorem measurable_she_green (β : ℝ) :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction => GreensCDRP.sheGreen z β) := by
  -- Restrict the jointly measurable readout to each fixed endpoint quadruple.
  let _ : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt (continuous_fst : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.1))
      continuous_snd.snd.fst).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact (measurable_she_green_readout id measurable_id β).comp
    (f := fun z : GreensCDRP.NormalizedGreenFunction => (q, z))
    (measurable_const.prodMk measurable_id)

/-- The scaled reference Green field in H `Zbeq` is a measurable readout. -/
theorem measurable_she_unit_temperature_green (β : ℝ) (hβ : 0 < β) :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction =>
      sheUnitTemperatureGreen z β hβ) := by
  -- At a fixed point, scaling is multiplication of one Green coordinate.
  let _ : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt (continuous_fst : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.1))
      continuous_snd.snd.fst).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact ((ContinuousMap.measurable_eval _).comp (measurable_she_green 1)).const_mul _

/-- The one-sided slope limits in H `itm:SHEBusemontlim` give the dense
signed limits used in the strict-past argument of `original_busemann_past_noise`. -/
theorem dense_signed_limit_of_one_sided_limits (b : SignedCocycle)
    (h : ∀ (s x t y lam : ℝ),
      Tendsto (fun alpha : ℝ => b alpha .minus ((s,x),(t,y))) (𝓝[<] lam)
        (𝓝 (b lam .minus ((s,x),(t,y)))) ∧
      Tendsto (fun alpha : ℝ => b alpha .minus ((s,x),(t,y))) (𝓝[>] lam)
        (𝓝 (b lam .plus ((s,x),(t,y))))) :
    ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus)
        lam sig q (b lam sig q) := by
  intro lam sig ⟨⟨s, x⟩, ⟨t, y⟩⟩
  -- Restrict each one-sided real limit to the rational slope subtype.
  cases sig with
  | minus => exact (h s x t y lam).1.comp tendsto_comap
  | plus => exact (h s x t y lam).2.comp tendsto_comap

/-- The locally uniform limit in H `eqn:buselim` gives the rational-ray
ratio required by the strict-past proof of `original_busemann_past_noise`. -/
theorem she_point_ratio_limit_on_rational_ray
    (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (b : ContinuousCocycle)
    (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) (h : is_she_point_busemann_limit G b lam) :
    ∃ v : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop,
        let r := -((n : ℝ) + 1)
        let z := (lam : ℝ) * ((n : ℝ) + 1)
        ∃ (hrs : r < (q.1.1 : ℝ)) (hrt : r < (q.2.1 : ℝ)),
          0 < G ⟨(r, z, q.1.1, q.1.2), hrs⟩ ∧
          v n = G ⟨(r, z, q.2.1, q.2.2), hrt⟩ / G ⟨(r, z, q.1.1, q.1.2), hrs⟩) ∧
      Tendsto v atTop (𝓝 (Real.exp (b (rationalCocycleEndpoint q)))) := by
  classical
  let r : ℕ → ℝ := fun n => -((n : ℝ) + 1)
  let z : ℝ → ℝ := fun s => (lam : ℝ) * |s|
  let Q := rationalCocycleEndpoint q
  -- The ray has direction lam, and the sampled source times go to minus infinity.
  have hz : Tendsto (fun s => z s / |s|) atBot (𝓝 (lam : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    exact (mul_div_cancel_right₀ _ (abs_pos.mpr hs.ne).ne').symm
  have hr : Tendsto r atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have happrox (eps : ℝ) (heps : 0 < eps) : ∀ᶠ n in atTop,
      ∃ u, is_she_point_log_ratio G (r n) (z (r n)) Q u ∧ |u - b Q| < eps := by
    obtain ⟨R, hR⟩ := h z hz {Q} isCompact_singleton eps heps
    filter_upwards [hr.eventually (eventually_le_atBot R)] with n hn
    exact hR (r n) hn Q (Set.mem_singleton Q)
  -- A guarded logarithmic ratio is unique at each sample time.
  let L : ℕ → ℝ := fun n =>
    if hn : ∃ u, is_she_point_log_ratio G (r n) (z (r n)) Q u then Classical.choose hn else 0
  have hL : ∀ᶠ n in atTop, is_she_point_log_ratio G (r n) (z (r n)) Q (L n) := by
    filter_upwards [happrox 1 zero_lt_one] with n hn
    obtain ⟨u, hu, _⟩ := hn
    have he : ∃ u, is_she_point_log_ratio G (r n) (z (r n)) Q u := ⟨u, hu⟩
    simpa only [L, dite_eq_left he] using Classical.choose_spec he
  have hlim : Tendsto L atTop (𝓝 (b Q)) := by
    refine Metric.tendsto_nhds.mpr fun eps heps => ?_
    filter_upwards [hL, happrox eps heps] with n hn hε
    obtain ⟨u, hu, hε⟩ := hε
    obtain ⟨_, _, _, _, hlog⟩ := hn
    obtain ⟨_, _, _, _, hlog'⟩ := hu
    have heq : L n = u := hlog.trans hlog'.symm
    simpa only [Real.dist_eq, heq] using hε
  -- Exponentiation recovers the positive terminal-over-initial Green ratio.
  refine ⟨fun n => Real.exp (L n), ?_, Real.continuous_exp.continuousAt.tendsto.comp hlim⟩
  filter_upwards [hL] with n hn
  obtain ⟨hrs, hrt, hden, hnum, hl⟩ := hn
  have hz' : z (r n) = (lam : ℝ) * ((n : ℝ) + 1) := by
    dsimp [z, r]
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [hz'] at hden hnum hl
  refine ⟨hrs, hrt, hden, ?_⟩
  rw [hl]
  exact Real.exp_log (div_pos hnum hden)

end KPZHorizon

end
