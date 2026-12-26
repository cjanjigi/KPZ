module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Frozen.KS.TiltedShockLaw.InverseCoordinateAverage
import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Map
import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Probability
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableShockCenterAtGap
import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaProbability
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private theorem density_on_X0 (θ : Ioi (0 : ℝ)) :
    nuHatThetaOnX0 θ ≪ nuThetaOnX0 θ ∧
      ∀ᵐ p ∂nuThetaOnX0 θ,
        ((nuHatThetaOnX0 θ).rnDeriv (nuThetaOnX0 θ) p).toReal =
          (1 / (2 * θ.1)) * gapDerivative p.1.1 p.1.2 0 := by
  let μ := nuThetaOnX0 θ
  let ν := nuHatThetaOnX0 θ
  let E : X0 θ → HeightState × HeightState := X0.toHeightPair
  let : IsProbabilityMeasure μ := (lawsOnX0_probability θ).1
  let : IsProbabilityMeasure ν := (lawsOnX0_probability θ).2
  have he : MeasurableEmbedding E := X0_toHeightPair_embedding θ
  have hμmap : μ.map E = nuTheta θ := (lawsOnX0_map θ).1
  have hνmap : ν.map E = nuHatTheta θ := (lawsOnX0_map θ).2
  obtain ⟨_, hac, hdensity⟩ := nuHatTheta_probability θ
  -- The ambient absolute continuity applies to images of sets under the Borel embedding.
  have hacOnX0 : ν ≪ μ := by
    intro s hs
    have hnull : μ.map E (E '' s) = 0 := by
      rwa [he.map_apply, he.injective.preimage_image]
    have hnullTilt : ν.map E (E '' s) = 0 := by
      rw [hνmap]
      exact hac (hμmap ▸ hnull)
    rwa [he.map_apply, he.injective.preimage_image] at hnullTilt
  -- The derivative of the pushforward measures pulls back along the same embedding.
  have hpull := he.rnDeriv_map ν μ
  rw [hνmap, hμmap] at hpull
  have hformula :
      ∀ᵐ q ∂μ.map E, ∃ hq : q ∈ positiveGapDerivative,
        (nuHatTheta θ).rnDeriv (nuTheta θ) q = tiltDensity θ ⟨q, hq⟩ := by
    rwa [hμmap]
  have hformulaOnX0 := he.ae_map_iff.mp hformula
  refine ⟨hacOnX0, ?_⟩
  filter_upwards [hpull, hformulaOnX0] with p hp ⟨hpos, hρ⟩
  have hderiv : 0 < gapDerivative p.1.1 p.1.2 0 := hpos.2
  have hnonneg : 0 ≤ (1 / (2 * θ.1)) * gapDerivative p.1.1 p.1.2 0 :=
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num) θ.2.le)) hderiv.le
  rw [← hp, hρ]
  exact ENNReal.toReal_ofReal hnonneg

private theorem expected_gap_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : ℝ → α → ℝ)
    (hg : Measurable (Function.uncurry g)) (C c : ℝ)
    (hgBound : ∀ ζ p, ‖g ζ p‖ ≤ C)
    (hpath : ∀ᵐ p ∂μ, Tendsto (fun L : ℝ => ⨍ ζ in 0..L, g ζ p) atTop (𝓝 c)) :
    let e := fun ζ => ∫ p, g ζ p ∂μ
    (∀ ζ : ℝ, Integrable (g ζ) μ) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 c) := by
  let e := fun ζ => ∫ p, g ζ p ∂μ
  let A := fun (L : ℝ) (p : α) => ⨍ ζ in 0..L, g ζ p
  change (∀ ζ : ℝ, Integrable (g ζ) μ) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 c)
  have hsection (ζ : ℝ) : Integrable (g ζ) μ :=
    Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Eventually.of_forall (hgBound ζ))
  have hprod (L : ℝ) :
      Integrable (Function.uncurry g) ((volume.restrict (uIoc 0 L)).prod μ) := by
    let : IsFiniteMeasure (volume.restrict (uIoc 0 L)) :=
      isFiniteMeasure_restrict.2 (by simp [uIoc, Real.volume_Ioc])
    exact Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun q => hgBound q.1 q.2)
  have heint (L : ℝ) (hL : 0 < L) : IntegrableOn e (Icc 0 L) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have hint := (hprod L).integral_prod_left
    rwa [uIoc_of_le hL.le] at hint
  refine ⟨hsection, heint, ?_⟩
  -- Each gap average is measurable in the pair and inherits the bound C.
  have hAm (L : ℝ) : AEStronglyMeasurable (A L) μ := by
    have hm : Measurable (fun p => ∫ ζ in uIoc 0 L, g ζ p) :=
      hg.stronglyMeasurable.integral_prod_left'.measurable
    simpa only [A, average_eq, smul_eq_mul] using
      (hm.const_mul ((volume.restrict (uIoc 0 L)).real univ)⁻¹).aestronglyMeasurable
  have hAb (L : ℝ) (hL : 0 < L) (p : α) : ‖A L p‖ ≤ C := by
    change ‖(⨍ ζ in 0..L, g ζ p)‖ ≤ C
    rw [interval_average_eq_div, sub_zero, norm_div, Real.norm_of_nonneg hL.le,
      div_le_iff₀ hL]
    simpa only [sub_zero, abs_of_pos hL] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := L) (f := fun ζ => g ζ p) fun ζ _ => hgBound ζ p)
  have hconv : Tendsto (fun L : ℝ => ∫ p, A L p ∂μ) atTop (𝓝 c) := by
    have hconv := tendsto_integral_filter_of_dominated_convergence (fun _ : α => C)
      (Eventually.of_forall hAm)
      ((eventually_gt_atTop (0 : ℝ)).mono fun L hL => Eventually.of_forall (hAb L hL))
      (integrable_const C) hpath
    simpa only [integral_const, probReal_univ, one_smul] using hconv
  -- Fubini on each finite interval exchanges the expectation and the gap integral.
  have hswap (L : ℝ) : (⨍ ζ in 0..L, e ζ) = ∫ p, A L p ∂μ := by
    simp only [e, A, interval_average_eq, smul_eq_mul, sub_zero, integral_const_mul,
      intervalIntegral_integral_swap (hprod L)]
  exact hconv.congr' (Eventually.of_forall fun L => (hswap L).symm)

/-- Dunlap–Sørensen, Lemma 2.14 (`lem:nuhatexpectation`, `eq:nuhatexpectation`),
for bounded Borel tests as in KS-E16. The inverse-coordinate limit and the density
in `eq:RNderiv` identify the limit of the expected gap averages as the tilted expectation. -/
theorem nuHatTheta_expected_average_borel_provider (θ : Ioi (0 : ℝ)) (F : X0 θ → ℝ)
    (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    let g := fun ζ p => F (shockCenterAtGap θ p ζ)
    let e := fun ζ => ∫ p, g ζ p ∂nuThetaOnX0 θ
    (∀ ζ : ℝ, Integrable (g ζ) (nuThetaOnX0 θ)) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Integrable F (nuHatThetaOnX0 θ) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 (∫ p, F p ∂nuHatThetaOnX0 θ)) := by
  let μ := nuThetaOnX0 θ
  let ν := nuHatThetaOnX0 θ
  let : IsProbabilityMeasure μ := (lawsOnX0_probability θ).1
  let : IsProbabilityMeasure ν := (lawsOnX0_probability θ).2
  let g := fun ζ p => F (shockCenterAtGap θ p ζ)
  let e := fun ζ => ∫ p, g ζ p ∂μ
  change (∀ ζ : ℝ, Integrable (g ζ) μ) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧ Integrable F ν ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 (∫ p, F p ∂ν))
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have hCF (p : X0 θ) : ‖F p‖ ≤ C := hC _ ⟨p, rfl⟩
  -- The Borel centering map preserves the uniform bound on the test.
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (F ∘ ((fun q : X0 θ × ℝ => shockCenterAtGap θ q.1 q.2) ∘ Prod.swap))
    exact hF.comp ((measurable_shockCenterAtGap θ).comp measurable_swap)
  have hgBound (ζ : ℝ) (p : X0 θ) : ‖g ζ p‖ ≤ C := hCF (shockCenterAtGap θ p ζ)
  have hFint : Integrable F ν :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hCF)
  -- The inverse-coordinate theorem includes the change of variables and spatial ergodic limit.
  have hpath :
      ∀ᵐ p ∂μ, Tendsto (fun L : ℝ => ⨍ ζ in 0..L, g ζ p) atTop
        (𝓝 ((1 / (2 * θ.1)) * ∫ q, F q * gapDerivative q.1.1 q.1.2 0 ∂μ)) :=
    (inverse_coordinate_average θ F hF hB).2.mono fun _ hp => hp.2.2
  -- Apply the pulled-back Radon–Nikodym formula to identify the limit.
  obtain ⟨hac, hρ⟩ := density_on_X0 θ
  have htilt : (∫ p, F p ∂ν) =
      (1 / (2 * θ.1)) * ∫ p, F p * gapDerivative p.1.1 p.1.2 0 ∂μ := by
    have hweight : (fun p => (ν.rnDeriv μ p).toReal * F p) =ᵐ[μ]
        fun p => (1 / (2 * θ.1)) * (F p * gapDerivative p.1.1 p.1.2 0) := by
      filter_upwards [hρ] with p hp
      rw [hp, mul_assoc, mul_comm (gapDerivative p.1.1 p.1.2 0) (F p)]
    exact (integral_toReal_rnDeriv_mul (f := F) hac).symm.trans
      ((integral_congr_ae hweight).trans (integral_const_mul _ _))
  rw [← htilt] at hpath
  obtain ⟨hsection, heint, hconv⟩ :=
    expected_gap_average μ g hg C (∫ p, F p ∂ν) hgBound hpath
  exact ⟨hsection, heint, hFint, hconv⟩

end PathLaws.KS.TiltedShockLawLocal

end
