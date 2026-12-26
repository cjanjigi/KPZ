module

public import KPZErgodicity.Main.Shape.CghOriginTailWire
public import KPZErgodicity.Main.Shape.GreenGridOscillationTransfer
public import KPZErgodicity.Main.Provider.CGHLocalRegularity.CghLocalRegularity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal ENNReal

-- Stationarity transfers each closed one-point event to the origin.
private theorem point_tail_stationary
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (q x : ℝ) :
    P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d x|} =
    P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} := by
  let E : Set C(ℝ, ℝ) := {f | q ≤ |f 0|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (measurable_abs.comp (ContinuousMap.measurable_eval 0))
  -- Identify each profile event on the common positive carrier.
  have he (a : ℝ) : {ω | ∃ hz : green_positive (Z ω),
      q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d a|} =ᵐ[P]
      cghParabolicProfileVersion Z d a ⁻¹' E := by
    filter_upwards [cgh_green_positive_ae P W hW Z hZ] with ω hz
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    rw [cghParabolicProfileVersion_apply Z d a ω hz 0, add_zero]
    apply propext
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz, h⟩⟩
  -- Transfer the closed evaluation event using equality of profile laws.
  rw [measure_congr (he x), measure_congr (he 0)]
  exact (cghParabolicProfileVersion_identDistrib P W hW Z hZ d x).measure_mem_eq hE

-- A failed guard forces a closed tail event at one of its four points.
private theorem guard_fail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (ε : Set.Ioc (0 : ℝ) 1) (s : ℝ≥0) :
    P {ω | ∃ hz : green_positive (Z ω),
      ⟨Z ω, hz⟩ ∉ cghGoodEvent d ε s 0} ≤
      4 * P {ω | ∃ hz : green_positive (Z ω),
        (s : ℝ) / 4 ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} := by
  classical
  let E : ℝ → Set Ω := fun x => {ω | ∃ hz : green_positive (Z ω),
    (s : ℝ) / 4 ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d x|}
  -- Every failed interval constraint yields a one-point absolute tail.
  have hsubset : {ω | ∃ hz : green_positive (Z ω),
      ⟨Z ω, hz⟩ ∉ cghGoodEvent d ε s 0} ⊆
      E ((ε : ℝ) - 2) ∪ (E 0 ∪ (E ε ∪ E 2)) := by
    rintro ω ⟨hz, hbad⟩
    simp only [cghGoodEvent, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_le, Set.mem_insert_iff, Set.mem_singleton_iff, zero_add] at hbad
    obtain ⟨y, hy, hbad⟩ := hbad
    have hh : (s : ℝ) / 4 ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d y| := by
      rcases hbad with h | h
      · have := neg_le_abs (cghParabolicHeight ⟨Z ω, hz⟩ d y)
        linarith
      · exact (le_of_lt h).trans (le_abs_self _)
    have he : ω ∈ E y := ⟨hz, hh⟩
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
  -- Stationarity bounds the union without an independence assumption.
  have hs (x : ℝ) : P (E x) = P (E 0) := point_tail_stationary P W hW Z hZ d _ x
  calc
    _ ≤ P (E ((ε : ℝ) - 2) ∪ (E 0 ∪ (E ε ∪ E 2))) := measure_mono hsubset
    _ ≤ P (E ((ε : ℝ) - 2)) + (P (E 0) + (P (E ε) + P (E 2))) :=
      (measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _ = 4 * P (E 0) := by rw [hs ((ε : ℝ) - 2), hs ε, hs 2]; ring

/-- The oscillation estimate of `lm:Z-grid`, assuming `cgh_origin_tail` from
`KM-PROVE-GT-ORIGIN-TAIL`. The CGH `p.locreg` guard is removed using four
stationary one-point tails. -/
theorem green_grid_spatial_oscillation_tail_provider_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (h_cgh_origin_tail : ∃ d₀ q₀ B b : ℝ, 0 < d₀ ∧ 0 < q₀ ∧ 0 < B ∧ 0 < b ∧
      ∀ (d : Set.Ioi (0 : ℝ)) (q : ℝ), d₀ ≤ (d : ℝ) → q₀ ≤ q →
        P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} ≤
          ENNReal.ofReal (B * Real.exp (-b * q))) :
    ∃ dStar uStar A c : ℝ,
      0 < dStar ∧ 0 < uStar ∧ 0 < A ∧ 0 < c ∧
        ∀ (d : Set.Ioi (0 : ℝ)) (u : ℝ), dStar ≤ (d : ℝ) → uStar ≤ u →
          P {ω | ∃ hz : green_positive (Z ω), u ≤ greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-c * u)) := by
  -- Fix both sets of constants before choosing duration or threshold.
  obtain ⟨d₀, q₀, B, b, hd₀, hq₀, hB, hb, htail⟩ := h_cgh_origin_tail
  obtain ⟨c₁, c₂, hc₁, hc₂, hreg⟩ := cgh_local_regularity_provider P W hW Z hZ
  let c := min c₂ (b / 4)
  refine ⟨max 1 d₀, max 4 (4 * q₀), c₁ + 4 * B, c, by positivity,
    by positivity, by positivity, lt_min hc₂ (by positivity), ?_⟩
  intro d u hd hu
  have hd1 : 1 ≤ (d : ℝ) := (le_max_left _ _).trans hd
  have hd0 : d₀ ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have huq : q₀ ≤ u / 4 := by
    have := (le_max_right (4 : ℝ) (4 * q₀)).trans hu
    linarith
  let s : ℝ≥0 := ⟨u, by linarith⟩
  let ε := cghGridEpsilon d hd1
  have hgauss := hreg ε d s (by exact hu4) 0
  have hpoint := htail d (u / 4) hd0 huq
  have hguard := guard_fail_le P W hW Z hZ d ε s
  have hsplit := measure_mono (μ := P) (greenGridSpatialOscillation_event_subset Z d hd1 s)
  -- Absorb the Gaussian and the four one-point tails at one linear rate.
  have hquad : -c₂ * u ^ 2 ≤ -c * u := by
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right (min_le_left c₂ (b / 4)) (show 0 ≤ u by linarith)
    have hn := mul_le_mul_of_nonneg_left hu2 hc₂.le
    dsimp [c]
    nlinarith
  have hlinear : -b * (u / 4) ≤ -c * u := by
    have hm := mul_le_mul_of_nonneg_right (min_le_right c₂ (b / 4)) (show 0 ≤ u by linarith)
    dsimp [c]
    nlinarith
  -- Split the event into the guarded fluctuation and guard failure.
  calc
    _ ≤ P (cghLocalFluctuationEvent Z d ε s 0) +
        P {ω | ∃ hz : green_positive (Z ω), ⟨Z ω, hz⟩ ∉ cghGoodEvent d ε s 0} :=
      hsplit.trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (c₁ * Real.exp (-c₂ * u ^ 2)) +
        4 * ENNReal.ofReal (B * Real.exp (-b * (u / 4))) := by
      exact add_le_add hgauss (hguard.trans (by gcongr; exact hpoint))
    _ ≤ ENNReal.ofReal ((c₁ + 4 * B) * Real.exp (-c * u)) := by
      have ha : ENNReal.ofReal (c₁ * Real.exp (-c₂ * u ^ 2)) ≤
          ENNReal.ofReal (c₁ * Real.exp (-c * u)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hc₁.le)
      have hb' : ENNReal.ofReal (B * Real.exp (-b * (u / 4))) ≤
          ENNReal.ofReal (B * Real.exp (-c * u)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlinear) hB.le)
      calc
        _ ≤ ENNReal.ofReal (c₁ * Real.exp (-c * u)) +
            4 * ENNReal.ofReal (B * Real.exp (-c * u)) := by gcongr
        _ = _ := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-- The oscillation estimate of lm:Z-grid follows from the CGH p.locreg guard and the origin tail. -/
theorem green_grid_spatial_oscillation_tail_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ dStar uStar A c : ℝ,
      0 < dStar ∧ 0 < uStar ∧ 0 < A ∧ 0 < c ∧
        ∀ (d : Set.Ioi (0 : ℝ)) (u : ℝ), dStar ≤ (d : ℝ) → uStar ≤ u →
          P {ω | ∃ hz : green_positive (Z ω), u ≤ greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-c * u)) := by
  exact green_grid_spatial_oscillation_tail_provider_of_deps P W hW Z hZ
    (GridTail.cgh_origin_tail P W hW Z hZ)

end KPZErgodicity

end
