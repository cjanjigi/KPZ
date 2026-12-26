module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Integrable.NarrowWedgeLaplaceTransformDefs
public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.Main.CGHLocalRegularity.CghParabolicHeight
public import PathLaws.LastPassage.AiryWeightedDeterminantDefs
public import PathLaws.Measure.ComplexFredholmSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

/-- BCF `2.18def`, Duke `MomentMatch`, and EJP `ppn:PropConnection`: the
half-duration scale and rescaled threshold meet the weighted trace cutoffs. -/
private theorem cgh_origin_airy_cutoffs (s₀ : ℝ) (hs₀ : 0 < s₀) :
    let q₀ := s₀ / (2 : ℝ) ^ (1 / 3 : ℝ)
    0 < q₀ ∧ ∀ (d : Set.Ioi (0 : ℝ)) (q : ℝ), 2 ≤ d.1 → q₀ ≤ q →
      1 ≤ (d.1 / 2) ^ (1 / 3 : ℝ) ∧ s₀ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * q := by
  dsimp only
  have htwo : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos two_pos _
  refine ⟨div_pos hs₀ htwo, fun d q hd hq => ⟨?_, ?_⟩⟩
  · have hd' : 1 ≤ d.1 / 2 := (le_div_iff₀ two_pos).2 (by simpa only [one_mul] using hd)
    exact Real.one_le_rpow hd' (by norm_num)
  · rw [mul_comm]
    exact (div_le_iff₀ htwo).1 hq

/-- Duke `MomentMatch` and EJP `ppn:PropConnection`: the height in the
Laplace test at half the physical duration has scale factor `2^(1/3)`. -/
private theorem cgh_origin_height_scale (d : Set.Ioi (0 : ℝ)) (x : ℝ) :
    d.1 ^ (1 / 3 : ℝ) * x / (d.1 / 2) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * x := by
  have hd : 0 < (d.1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos d.2 _
  rw [Real.div_rpow d.2.le zero_le_two, div_div_eq_mul_div]
  exact (div_eq_iff hd.ne').2 (by ring)

/-- The Markov step in Duke `MainResult` and EJP `thm:UpTail`, allowing
the threshold comparison to hold almost everywhere. -/
private theorem measure_le_integral_div_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {f : Ω → ℝ} {c : ℝ}
    (hf : Integrable f P) (hnonneg : ∀ᵐ ω ∂P, 0 ≤ f ω) (hc : 0 < c)
    (hE : ∀ᵐ ω ∂P, ω ∈ E → c ≤ f ω) :
    P E ≤ ENNReal.ofReal ((∫ ω, f ω ∂P) / c) := by
  have hsubset : P E ≤ P {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (f ω)} :=
    measure_mono_ae (hE.mono fun _ hω hmem => ENNReal.ofReal_le_ofReal (hω hmem))
  have hmarkov := meas_ge_le_lintegral_div hf.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  refine hsubset.trans ?_
  rw [ENNReal.ofReal_div_of_pos hc, ofReal_integral_eq_lintegral_ofReal hf hnonneg]
  exact hmarkov

/-- Duke `MainResult` and EJP `thm:UpTail`: the two closed signed events
are controlled by the test at the negative threshold and the complement
of the test at the positive threshold. -/
private theorem cgh_origin_abs_tail_le_laplace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : GreensCDRP.NormalizedGreenField Ω) (d : Set.Ioi (0 : ℝ)) (q : ℝ)
    (fminus fplus : Ω → ℝ) (hfminus : Integrable fminus P) (hfplus : Integrable fplus P) :
    let α := (d.1 / 2) ^ (1 / 3 : ℝ)
    let s := (2 : ℝ) ^ (1 / 3 : ℝ) * q
    (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      fminus ω = Real.exp (-Real.exp (α *
        (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α - (-s))))) →
    (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      fplus ω = Real.exp (-Real.exp (α *
        (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α - s)))) →
    P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} ≤
      ENNReal.ofReal ((∫ ω, fminus ω ∂P) / Real.exp (-1)) +
      ENNReal.ofReal ((1 - ∫ ω, fplus ω ∂P) / (1 - Real.exp (-1))) := by
  dsimp only
  intro hfminus_ae hfplus_ae
  let Eminus : Set Ω := {ω | ∃ hz : green_positive (Z ω),
    cghParabolicHeight ⟨Z ω, hz⟩ d 0 ≤ -q}
  let Eplus : Set Ω := {ω | ∃ hz : green_positive (Z ω),
    q ≤ cghParabolicHeight ⟨Z ω, hz⟩ d 0}
  have hα : 0 ≤ (d.1 / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (div_nonneg d.2.le zero_le_two) _
  have hscale : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg zero_le_two _
  -- The lower event makes the exponent inside the inner exponential nonpositive.
  have hminus_nonneg : ∀ᵐ ω ∂P, 0 ≤ fminus ω := hfminus_ae.mono fun _ ⟨_, hω⟩ =>
    hω ▸ (Real.exp_pos _).le
  have hminus_threshold : ∀ᵐ ω ∂P, ω ∈ Eminus → Real.exp (-1) ≤ fminus ω := by
    filter_upwards [hfminus_ae] with ω hω
    obtain ⟨hz, hω⟩ := hω
    -- Proof irrelevance identifies the positivity witnesses in the event and the test.
    rintro ⟨_, htail⟩
    have harg := mul_le_mul_of_nonneg_left htail hscale
    rw [hω, cgh_origin_height_scale, Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr (by simpa only [mul_neg] using harg))
  have hminus := measure_le_integral_div_of_ae hfminus hminus_nonneg (Real.exp_pos _)
    hminus_threshold
  -- On the upper event test the nonnegative complement.
  have hcompl : Integrable (fun ω => 1 - fplus ω) P := (integrable_const (1 : ℝ)).sub hfplus
  have hcompl_nonneg : ∀ᵐ ω ∂P, 0 ≤ 1 - fplus ω := by
    filter_upwards [hfplus_ae] with ω hω
    obtain ⟨_, hω⟩ := hω
    rw [hω, sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have hplus_threshold : ∀ᵐ ω ∂P, ω ∈ Eplus → 1 - Real.exp (-1) ≤ 1 - fplus ω := by
    filter_upwards [hfplus_ae] with ω hω
    obtain ⟨hz, hω⟩ := hω
    rintro ⟨_, htail⟩
    have harg := mul_le_mul_of_nonneg_left htail hscale
    rw [hω, sub_le_sub_iff_left, cgh_origin_height_scale, Real.exp_le_exp, neg_le_neg_iff,
      Real.one_le_exp_iff]
    exact mul_nonneg hα (sub_nonneg.mpr harg)
  have hc : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hplus := measure_le_integral_div_of_ae hcompl hcompl_nonneg hc hplus_threshold
  rw [integral_sub (integrable_const (1 : ℝ)) hfplus] at hplus
  simp only [integral_const, probReal_univ, one_smul] at hplus
  -- The same positivity witness gives one of the two signed events.
  have hunion : {ω | ∃ hz : green_positive (Z ω),
      q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} ⊆ Eminus ∪ Eplus := by
    rintro ω ⟨hz, htail⟩
    rcases le_abs.mp htail with htail | htail
    · exact Or.inr ⟨hz, htail⟩
    · exact Or.inl ⟨hz, by simpa only [le_neg] using htail⟩
  exact (measure_mono hunion).trans ((measure_union_le Eminus Eplus).trans (add_le_add hminus hplus))

set_option linter.unusedVariables false in
/-- The closed one-point tails at the CGH scale follow from Duke `MainResult` and
EJP `thm:UpTail` using the approved weighted Airy trace estimates. This assumes
`she_laplace_fredholm` from `KM-PROVE-GT-SHE-LAPLACE` and
`weighted_airy_trace_bounds` and `weighted_airy_trace_rates` from
`KM-PROVE-GT-AIRY-TRACE`. -/
theorem cgh_origin_tail_of_deps
    (h_she_laplace_fredholm :
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (d : PositiveTime) (b : ℝ),
      let α := bcfAiryScale d
      let S := airyLaplaceArgument d b
      let f := fun ω => Real.exp (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))
      ∃ h : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y),
        Integrable f P ∧
        Complex.ofReal (∫ ω, f ω ∂P) =
          fredholmDet volume (fun x y => -weightedAiryKernel α b x y) h ∧
        ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
          f ω = Real.exp (-Real.exp (α.1 *
            (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α.1 - b))))
    (h_weighted_airy_trace_bounds :
      ∀ (α : PositiveTime) (b : ℝ),
      ∃ h : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y),
        let D := fredholmDet volume (fun x y => -weightedAiryKernel α b x y) h
        let ρ := weightedAiryDiagonal α b
        Integrable ρ ∧ D.im = 0 ∧ 0 ≤ D.re ∧
        D.re ≤ Real.exp (-(∫ x, ρ x)) ∧ 1 - D.re ≤ ∫ x, ρ x)
    (h_weighted_airy_trace_rates :
      ∃ s₀ k C : ℝ, 0 < s₀ ∧ 0 < k ∧ 0 < C ∧
        ∀ (α : PositiveTime) (s : ℝ), 1 ≤ α.1 → s₀ ≤ s →
          Integrable (weightedAiryDiagonal α (-s)) ∧ Integrable (weightedAiryDiagonal α s) ∧
          k * s ≤ (∫ x, weightedAiryDiagonal α (-s) x) ∧
          (∫ x, weightedAiryDiagonal α s x) ≤ C * Real.exp (-k * s))
    {Ω : Type u_1} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ d₀ q₀ B b : ℝ, 0 < d₀ ∧ 0 < q₀ ∧ 0 < B ∧ 0 < b ∧
      ∀ (d : PositiveTime) (q : ℝ), d₀ ≤ (d : ℝ) → q₀ ≤ q →
        P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} ≤
          ENNReal.ofReal (B * Real.exp (-b * q)) := by
  -- Choose the duration and threshold cutoffs from the uniform trace rates.
  obtain ⟨s₀, k, C, hs₀, hk, hC, hrates⟩ := h_weighted_airy_trace_rates
  obtain ⟨hq₀, hcutoffs⟩ := cgh_origin_airy_cutoffs s₀ hs₀
  have hcminus : 0 < Real.exp (-1) := Real.exp_pos _
  have hcplus : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let B := 1 / Real.exp (-1) + C / (1 - Real.exp (-1))
  let b := k * (2 : ℝ) ^ (1 / 3 : ℝ)
  refine ⟨2, s₀ / (2 : ℝ) ^ (1 / 3 : ℝ), B, b, by norm_num, hq₀,
    add_pos (div_pos one_pos hcminus) (div_pos hC hcplus), mul_pos hk (by positivity), ?_⟩
  intro d q hd hq
  let α := bcfAiryScale d
  let s := (2 : ℝ) ^ (1 / 3 : ℝ) * q
  obtain ⟨hα, hs⟩ := hcutoffs d q hd hq
  obtain ⟨_, _, hnegTrace, hposTrace⟩ := hrates α s hα hs
  -- Apply the same SHE identity at the two thresholds with opposite signs.
  let f (r : ℝ) (ω : Ω) := Real.exp
    (-(airyLaplaceArgument d r).1 * Real.exp (d.1 / 24) * originShe d (Z ω))
  obtain ⟨_, hIminus, hEqMinus, hAEminus⟩ := h_she_laplace_fredholm P W hW Z hZ d (-s)
  obtain ⟨_, hIplus, hEqPlus, hAEplus⟩ := h_she_laplace_fredholm P W hW Z hZ d s
  obtain ⟨_, _, _, _, hdetMinus, _⟩ := h_weighted_airy_trace_bounds α (-s)
  obtain ⟨_, _, _, _, _, hdetPlus⟩ := h_weighted_airy_trace_bounds α s
  -- Take real parts. Proof irrelevance identifies the series witnesses for each kernel.
  have hminus : (∫ ω, f (-s) ω ∂P) ≤ Real.exp (-k * s) := by
    have hre : (∫ ω, f (-s) ω ∂P) = _ := congrArg Complex.re hEqMinus
    rw [hre]
    exact hdetMinus.trans (Real.exp_le_exp.mpr (by linarith only [hnegTrace]))
  have hplus : 1 - (∫ ω, f s ω ∂P) ≤ C * Real.exp (-k * s) := by
    have hre : (∫ ω, f s ω ∂P) = _ := congrArg Complex.re hEqPlus
    rw [hre]
    exact hdetPlus.trans hposTrace
  -- Use the two smoothing inequalities and collect both prefactors at the CGH rate.
  have htail := cgh_origin_abs_tail_le_laplace P Z d q (f (-s)) (f s)
    hIminus hIplus hAEminus hAEplus
  have hexp : -k * s = -b * q := by
    dsimp [s, b]
    ring
  calc
    _ ≤ _ := htail
    _ ≤ ENNReal.ofReal (Real.exp (-k * s) / Real.exp (-1)) +
        ENNReal.ofReal (C * Real.exp (-k * s) / (1 - Real.exp (-1))) :=
      add_le_add
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hminus hcminus.le))
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hplus hcplus.le))
    _ = ENNReal.ofReal (B * Real.exp (-b * q)) := by
      rw [hexp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [B]
      ring

end KPZErgodicity.GridTail

end
