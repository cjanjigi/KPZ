module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericUpperSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.GenericSpeed.SpeedBetweenStationarySlopesAux
import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Setting.Provider.RnFieldRegular
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import HermiteSobolev.Space.Inclusion

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

private theorem realized_speeds_between_of_rational_cuts
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ] {lamMinus lamPlus : EReal}
    (hspeed : μ {X | ∃ v : EReal, is_realized_generic_speed X v} = 1)
    (hupper : ∀ q : ℚ, lamPlus < ((q : ℝ) : EReal) → μ (genericUpperSpeedEvent q) = 0)
    (hlower : ∀ q : ℚ, ((q : ℝ) : EReal) < lamMinus → μ (genericLowerSpeedEvent q) = 0) :
    μ {X | ∃ v : EReal, is_realized_generic_speed X v ∧ -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1 := by
  let : NeBot (backwardPolymerTimeFilter 0) := by
    apply NeBot.comap_of_range_mem atBot_neBot
    rw [Subtype.range_coe_subtype]
    exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hr => ⟨hr.le, hr⟩
  have hUpper (q : ℚ) : ∀ᵐ X ∂μ, lamPlus < ((q : ℝ) : EReal) → X ∉ genericUpperSpeedEvent q := by
    by_cases hq : lamPlus < ((q : ℝ) : EReal)
    · exact (measure_eq_zero_iff_ae_notMem.mp (hupper q hq)).mono fun _ hX _ => hX
    · exact ae_of_all _ fun _ h => (hq h).elim
  have hLower (q : ℚ) : ∀ᵐ X ∂μ, ((q : ℝ) : EReal) < lamMinus → X ∉ genericLowerSpeedEvent q := by
    by_cases hq : ((q : ℝ) : EReal) < lamMinus
    · exact (measure_eq_zero_iff_ae_notMem.mp (hlower q hq)).mono fun _ hX _ => hX
    · exact ae_of_all _ fun _ h => (hq h).elim
  refine le_antisymm prob_le_one (hspeed ▸ measure_mono_ae ?_)
  -- On the common path event, a rational strictly separates any violating speed from the bound.
  filter_upwards [ae_all_iff.mpr hUpper, ae_all_iff.mpr hLower] with X hXUpper hXLower
  rintro ⟨v, hv⟩
  refine ⟨v, hv, le_of_not_gt ?_, le_of_not_gt ?_⟩
  · intro h
    obtain ⟨q, hq, hqv⟩ := EReal.exists_rat_btwn_of_lt (EReal.lt_neg_comm.mp h)
    apply hXUpper q hq
    change genericSpeedLimsup X ≤ -((q : ℝ) : EReal)
    rw [genericSpeedLimsup, hv.limsup_eq]
    exact (EReal.lt_neg_comm.mp hqv).le
  · intro h
    obtain ⟨q, hvq, hq⟩ := EReal.exists_rat_btwn_of_lt (EReal.neg_lt_comm.mp h)
    apply hXLower q hq
    change -((q : ℝ) : EReal) ≤ genericSpeedLiminf X
    rw [genericSpeedLiminf, hv.liminf_eq]
    exact (EReal.neg_lt_comm.mp hvq).le

/-- The speed at the reference root lies between the velocities determined by
the stationary slopes, as in `la<lim<la`. The comparison uses `conf1` and
`conf4` at this same root. -/
theorem generic_speed_between_stationary_slopes
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
      ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          (genericWholeLaw 0 (Q 0 0)).toMeasure
            {X | ∃ v : EReal, is_realized_generic_speed X v ∧
              -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1 := by
  classical
  let : IsProbabilityMeasure ν := hν.1
  -- Choose one canonical Busemann field and retain its measurable readout.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let Pnoise : HermiteSobolev.CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure Pnoise.1 := hμ.1
  obtain ⟨W, hW₀, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι Pnoise
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider Pnoise.1 W).mp hW₀
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ Pnoise.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Pnoise W hW hrecall Z hZ
  obtain ⟨F, hF, hread⟩ := hB.2.2.1
  have hgrowth := busemann_anchored_spatial_growth_provider ι Pnoise W hW hrecall Z hZ B hB
  -- The physical Green marginal transports the anchored limits for all rational comparisons.
  obtain ⟨_, _, hG, hlaw⟩ := stationary_extension_green_marginal M P ν hν
  have hGreenLaw := physicalGreen_map_eq_of_extension_marginal M hG hlaw hW hZ
  have hg := ae_all_iff.mpr fun q : ℚ =>
    generic_busemann_slope_transfer Z hF hGreenLaw hZ.1.aemeasurable (q : ℝ)
      (hgrowth.mono fun ω hω => by rw [← hread ω]; exact hω 0 (q : ℝ) .minus)
  choose T hTm hTone hcompare using fun q : ℚ =>
    generic_speed_tail_busemann_bounds ι Pnoise W hW hrecall Z hZ B hB F hF hread
      M P hP ν hν (q : ℝ)
  have hT := ae_all_iff.mpr fun q => (mem_ae_iff_prob_eq_one (hTm q)).mpr (hTone q)
  -- Use the time-zero stationary profile law and realized speed on the same environment.
  have hprofile := stationary_profile_slopes_ae
    ((stationary_extension_properties_provider M P hP ν hν).2 0)
  obtain ⟨S, hSm, hSone, hspeed⟩ := generic_polymer_extended_speed_exists_provider M P hP ν hν
  have hS := (mem_ae_iff_prob_eq_one hSm).mpr hSone
  suffices hall : ∀ᵐ γ ∂ν, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
      ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
        (genericWholeLaw 0 (Q 0 0)).toMeasure
          {X | ∃ v : EReal, is_realized_generic_speed X v ∧
            -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1 by
    obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
    refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
    exact fun γ hγ => not_not.mp fun hn => hγ (hN hn)
  filter_upwards [hg, hT, hprofile, hS] with γ hγg hγT hγprof hγS
  intro Q hQ lamMinus lamPlus hs
  obtain ⟨hleft, hright⟩ := hγprof lamMinus lamPlus hs
  let μpath := (genericWholeLaw 0 (Q 0 0)).toMeasure
  apply realized_speeds_between_of_rational_cuts μpath (hspeed γ hγS Q hQ 0 0)
  · -- The reflected comparison in `conf4` rules out speed below a right-side cutoff.
    intro q hq
    by_contra hpos
    have hp : 0 < μpath.real (genericUpperSpeedEvent q) :=
      ENNReal.toReal_pos hpos (measure_ne_top _ _)
    have hcomp := slope_bound_of_exponential_comparison hp (hγg q).2 hright
      tendsto_inv_atTop_zero (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact ((hcompare q γ (hγT q) Q hQ 0 x).2 hx).1)
    exact hq.not_ge (hcomp.1 (eventually_gt_atTop 0))
  · -- The comparison in `conf1` rules out speed above a left-side cutoff.
    intro q hq
    by_contra hpos
    have hp : 0 < μpath.real (genericLowerSpeedEvent q) :=
      ENNReal.toReal_pos hpos (measure_ne_top _ _)
    have hcomp := slope_bound_of_exponential_comparison hp (hγg q).1 hleft
      tendsto_inv_atBot_zero (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        exact ((hcompare q γ (hγT q) Q hQ 0 x).1 hx).1)
    exact hq.not_ge (hcomp.2 (eventually_lt_atBot 0))

end KPZErgodicity

end
