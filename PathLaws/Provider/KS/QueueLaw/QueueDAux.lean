module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput
public import PathLaws.Frozen.KS.Spaces.X0
public import GreensCDRP.KPZ.AsymptoticSlopeData

@[expose] public section

namespace PathLaws.KS.QueueLawAux

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

private theorem log_queueIntegral_right_slope {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun x : ℝ => f x / x) atTop (𝓝 c))
    (hI : ∀ y : ℝ, IntegrableOn (fun x => Real.exp (f x)) (Iic y)) :
    Tendsto (fun y : ℝ => Real.log (∫ x in Iic y, Real.exp (f x)) / y) atTop (𝓝 c) := by
  have hpos (y : ℝ) : 0 < ∫ x in Iic y, Real.exp (f x) := by
    have : NeZero (volume (Iic y)) := ⟨by simp⟩
    exact integral_exp_pos (hI y)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a, ha, hac⟩ := exists_between (max_lt hc hl)
    have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
    have hla : l < a := (le_max_right _ _).trans_lt ha
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hf.eventually (lt_mem_nhds hac)).and (eventually_gt_atTop (0 : ℝ)))
    have hlim : Tendsto (fun y : ℝ => a - a / y) atTop (𝓝 a) := by
      simpa only [id_eq, sub_zero] using tendsto_const_nhds.sub (tendsto_id.const_div_atTop a)
    -- Integrating on the final unit interval gives the lower exponential bound.
    filter_upwards [eventually_ge_atTop (T + 1), eventually_gt_atTop (0 : ℝ),
      hlim.eventually (lt_mem_nhds hla)] with y hy hy0 hly
    have hsub : Ioc (y - 1) y ⊆ Iic y := fun _ hx => hx.2
    have hlow : Real.exp (a * (y - 1)) ≤ ∫ x in Iic y, Real.exp (f x) := by
      calc
        Real.exp (a * (y - 1)) = ∫ _ in Ioc (y - 1) y, Real.exp (a * (y - 1)) := by
          rw [setIntegral_const, Real.volume_real_Ioc]
          simp
        _ ≤ ∫ x in Ioc (y - 1) y, Real.exp (f x) :=
          setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            ((hI y).mono_set hsub) measurableSet_Ioc (fun x hx => by
              have ⟨hax, hx0⟩ := hT x (by linarith [hx.1])
              exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hx.1.le ha0.le).trans
                ((lt_div_iff₀ hx0).mp hax).le))
        _ ≤ ∫ x in Iic y, Real.exp (f x) :=
          setIntegral_mono_set (hI y) (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall hsub)
    have hlog := Real.log_le_log (Real.exp_pos _) hlow
    rw [Real.log_exp] at hlog
    apply hly.trans_le
    apply (le_div_iff₀ hy0).mpr
    convert hlog using 1
    field_simp
  · intro u hu
    obtain ⟨b, hcb, hbu⟩ := exists_between hu
    have hb : 0 < b := hc.trans hcb
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hf.eventually (gt_mem_nhds hcb)).and (eventually_gt_atTop (0 : ℝ)))
    let C := (∫ x in Iic T, Real.exp (f x)) + b⁻¹
    have hC : 0 < C := add_pos (hpos T) (inv_pos.mpr hb)
    have hlim : Tendsto (fun y : ℝ => b + Real.log C / y) atTop (𝓝 b) := by
      simpa only [id_eq, add_zero] using tendsto_const_nhds.add
        (tendsto_id.const_div_atTop (Real.log C))
    -- Separate the fixed past at T from the right tail and bound that tail by an exponential.
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds hbu)] with y hy hy0 hyu
    have hsplit : ∫ x in Ioc T y, Real.exp (f x) =
        (∫ x in Iic y, Real.exp (f x)) - (∫ x in Iic T, Real.exp (f x)) := by
      rw [← intervalIntegral.integral_of_le hy, intervalIntegral.integral_Iic_sub_Iic (hI T) (hI y)]
    have hsub : Ioc T y ⊆ Iic y := fun _ hx => hx.2
    have htail : (∫ x in Ioc T y, Real.exp (f x)) ≤ Real.exp (b * y) / b := calc
      _ ≤ ∫ x in Ioc T y, Real.exp (b * x) :=
        setIntegral_mono_on ((hI y).mono_set hsub)
          ((integrableOn_exp_mul_Iic hb y).mono_set hsub) measurableSet_Ioc (fun x hx => by
            have ⟨hxb, hx0⟩ := hT x hx.1.le
            exact Real.exp_le_exp.mpr ((div_lt_iff₀ hx0).mp hxb).le)
      _ ≤ ∫ x in Iic y, Real.exp (b * x) :=
        setIntegral_mono_set (integrableOn_exp_mul_Iic hb y)
          (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall hsub)
      _ = _ := integral_exp_mul_Iic hb y
    have hupper : (∫ x in Iic y, Real.exp (f x)) ≤ C * Real.exp (b * y) := by
      have he : 1 ≤ Real.exp (b * y) := Real.one_le_exp_iff.mpr (mul_nonneg hb.le hy0.le)
      have hcore := mul_le_mul_of_nonneg_left he (hpos T).le
      rw [hsplit] at htail
      dsimp [C]
      rw [add_mul]
      simp only [mul_one, div_eq_mul_inv, mul_comm b⁻¹] at hcore htail ⊢
      linarith
    have hlog := Real.log_le_log (hpos y) hupper
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    apply lt_of_le_of_lt _ hyu
    apply (div_le_iff₀ hy0).mpr
    convert hlog using 1
    field_simp
    ring

private theorem queue_departure_eq {θ : Ioi (0 : ℝ)} (f : Y0 θ) (x : ℝ) :
    d unitTemperature (queueInput f) x =
      f.1.1.1 x + Real.log (queueWeightIntegral unitTemperature (queueInput f) x) -
        Real.log (queueWeightIntegral unitTemperature (queueInput f) 0) := by
  have hB := (mem_pinned_iff_provider _).mp f.2.2.1
  have hY := (mem_pinned_iff_provider _).mp f.2.2.2
  rw [d, q_eq_log_weightIntegral, q_eq_log_weightIntegral]
  change f.1.2.1 x + (f.1.1.1 x - f.1.2.1 x +
    (1 : ℝ)⁻¹ * Real.log (queueWeightIntegral unitTemperature (queueInput f) x)) -
    (f.1.1.1 0 - f.1.2.1 0 +
      (1 : ℝ)⁻¹ * Real.log (queueWeightIntegral unitTemperature (queueInput f) 0)) = _
  rw [hB, hY, inv_one]
  ring

private theorem queue_departure_right_slope {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    Tendsto (fun x : ℝ => d unitTemperature (queueInput f) x / x) atTop (𝓝 θ.1) := by
  have hm : Tendsto (fun x : ℝ => f.1.1.1 x / x) atTop (𝓝 (-θ.1)) := f.2.1.1
  have hp : Tendsto (fun x : ℝ => f.1.2.1 x / x) atTop (𝓝 θ.1) := f.2.1.2.2.1
  have hgap : Tendsto (fun x : ℝ => (f.1.2.1 x - f.1.1.1 x) / x) atTop (𝓝 (2 * θ.1)) := by
    simpa only [sub_div, sub_neg_eq_add, two_mul] using hp.sub hm
  have hi (x : ℝ) : IntegrableOn (fun y => Real.exp (f.1.2.1 y - f.1.1.1 y)) (Iic x) := by
    have hs := ((queueInput f).2.2 x).2.1
    change IntegrableOn (fun y => Real.exp (1 * (f.1.2.1 y - f.1.1.1 y))) (Iic x) at hs
    simpa only [one_mul] using hs
  have hlog := log_queueIntegral_right_slope (mul_pos two_pos θ.2) hgap hi
  have hsum := (hm.add hlog).sub (tendsto_id.const_div_atTop
    (Real.log (queueWeightIntegral unitTemperature (queueInput f) 0)))
  have he : -θ.1 + 2 * θ.1 - 0 = θ.1 := by ring
  rw [he] at hsum
  simp only [queue_departure_eq, sub_div, add_div, queueWeightIntegral, queueWeight]
  change Tendsto (fun x : ℝ => f.1.1.1 x / x +
    Real.log (∫ y in Iic x, Real.exp (1 * (f.1.2.1 y - f.1.1.1 y))) / x -
    Real.log (queueWeightIntegral unitTemperature (queueInput f) 0) / x) atTop (𝓝 θ.1)
  simpa only [one_mul, id_eq] using hsum

private theorem queue_departure_left_slope {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    has_left_slope (d unitTemperature (queueInput f)) θ.1 := by
  let p := queueInput f
  obtain ⟨_, p', hp', _, hd⟩ := queue_preserves_left_slopes_provider unitTemperature
    p.1.1 p.1.2 (-θ.1) θ.1 f.2.1.2.1 f.2.1.2.2.2 (neg_lt_self θ.2)
  have : p' = p := Subtype.ext hp'
  rw [this] at hd
  exact hd

/-- The departure in S, `eq:Ddef`, belongs to the KPZ height space. -/
theorem queue_departure_mem_ckpz {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    d unitTemperature (queueInput f) ∈ ckpz := by
  let g := d unitTemperature (queueInput f)
  have hg : Continuous g := (queue_outputs_continuous_provider _ _).2.1
  have hloc (R : ℝ) : ∃ C : ℝ, ∀ x ∈ Icc (-R) R, |g x| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.abs.continuousOn
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  have hs : g ∈ asymptoticSlopeClass θ.1 θ.1 :=
    ⟨hg.measurable, hloc, queue_departure_left_slope f, queue_departure_right_slope f⟩
  refine ⟨hg, fun a ha => ?_⟩
  have hgauss := (withDensity_exp_mem_icm_of_mem_hoa hs).2 a ha
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at hgauss
  change (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (g x)) *
    ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) < ∞ at hgauss
  simpa only [mul_comm (Real.exp (g _)), ← ENNReal.ofReal_mul (Real.exp_pos _).le] using hgauss

/-- The output pair in S, `eq:Ddef`, belongs to the pinned space of `eq:X0thetadef`. -/
theorem queuePair_mem_X0 {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    (f.1.1, ⟨d unitTemperature (queueInput f), queue_departure_mem_ckpz f⟩) ∈ X0 θ := by
  refine ⟨⟨⟨f.2.1.1, f.2.1.2.1, queue_departure_right_slope f, queue_departure_left_slope f⟩,
    ?_⟩, f.2.2.1, (mem_pinned_iff_provider _).mpr (queue_outputs_continuous_provider _ _).2.2.2.1⟩
  -- The positive integrand gives a strictly increasing cumulative weight.
  have hd (x : ℝ) : HasDerivAt
      (queueWeightIntegral unitTemperature (queueInput f))
      (queueWeight unitTemperature (queueInput f).1.1 (queueInput f).1.2 x) x :=
    hasDerivAt_integral_Iic (continuous_queueWeight _ _ _) (fun y => ((queueInput f).2.2 y).2.1) x
  have hmono : StrictMono (queueWeightIntegral unitTemperature (queueInput f)) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    exact Real.exp_pos _
  intro x y hxy
  change d unitTemperature (queueInput f) x - f.1.1.1 x <
    d unitTemperature (queueInput f) y - f.1.1.1 y
  rw [queue_departure_eq, queue_departure_eq]
  have hpos : 0 < queueWeightIntegral unitTemperature (queueInput f) x :=
    ((queueInput f).2.2 x).2.2
  have hlog := Real.log_lt_log hpos (hmono hxy)
  linarith

end PathLaws.KS.QueueLawAux

end
