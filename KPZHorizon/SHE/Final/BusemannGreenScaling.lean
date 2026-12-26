module

public import KPZHorizon.SHE.Final.BusemannGreenScalingAux
public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannGreenSigma
public import KPZHorizon.Provider.SHE.Green.SheGreenUnitTemperatureLaw
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.GreenReconstruction.OriginalNoiseBusemannAeUnique
public import KPZErgodicity.Main.Green.StationaryBusemannRationalLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology

namespace KPZHorizon

-- Undo the dilation at each rational unit-temperature endpoint.
private noncomputable def inverseGreenReadout (β : PositiveTemperature)
    (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) : CountableGreenReadout :=
  fun q => (β.1 ^ 2)⁻¹ * G ⟨((q.1.1.1 : ℝ) / β.1 ^ 4,
    (q.1.1.2 : ℝ) / β.1 ^ 2, (q.1.2.1 : ℝ) / β.1 ^ 4,
    (q.1.2.2 : ℝ) / β.1 ^ 2),
    div_lt_div_of_pos_right (Rat.cast_lt.mpr q.2) (pow_pos β.2 4)⟩

private theorem measurable_inverseGreenReadout (β : PositiveTemperature) :
    Measurable (inverseGreenReadout β) := by
  apply Measurable.of_eval
  intro q
  exact measurable_const.mul (ContinuousMap.measurable_eval _)

private theorem inverseGreenReadout_unit (β : PositiveTemperature)
    (z : GreensCDRP.NormalizedGreenFunction) :
    inverseGreenReadout β (sheUnitTemperatureGreen z β.1 β.2) =
      countableGreenReadout z := by
  funext q
  have h2 : β.1 ^ 2 ≠ 0 := pow_ne_zero _ β.2.ne'
  have h4 : β.1 ^ 4 ≠ 0 := pow_ne_zero _ β.2.ne'
  have hlt : β.1 ^ 4 * ((q.1.1.1 : ℝ) / β.1 ^ 4) <
      β.1 ^ 4 * ((q.1.2.1 : ℝ) / β.1 ^ 4) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Rat.cast_lt.mpr q.2)
      (pow_pos β.2 4)) (pow_pos β.2 4)
  have hp : (⟨(β.1 ^ 4 * ((q.1.1.1 : ℝ) / β.1 ^ 4),
      β.1 ^ 2 * ((q.1.1.2 : ℝ) / β.1 ^ 2),
      β.1 ^ 4 * ((q.1.2.1 : ℝ) / β.1 ^ 4),
      β.1 ^ 2 * ((q.1.2.2 : ℝ) / β.1 ^ 2)), hlt⟩ :
      ↥GreensCDRP.strictTimeOrderedQuadruples) =
      ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
        by change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ); exact Rat.cast_lt.mpr q.2⟩ := by
    apply Subtype.ext
    simp only [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h4]
  change (β.1 ^ 2)⁻¹ * (β.1 ^ 2 * (GreensCDRP.sheGreen z 1)
    ⟨(β.1 ^ 4 * ((q.1.1.1 : ℝ) / β.1 ^ 4),
      β.1 ^ 2 * ((q.1.1.2 : ℝ) / β.1 ^ 2),
      β.1 ^ 4 * ((q.1.2.1 : ℝ) / β.1 ^ 4),
      β.1 ^ 2 * ((q.1.2.2 : ℝ) / β.1 ^ 2)), hlt⟩) =
    (GreensCDRP.sheGreen z 1) ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ),
      (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
      by change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ); exact Rat.cast_lt.mpr q.2⟩
  rw [hp, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- H `Zbeq` and KH-E31–32: the limit-based original-noise reconstruction
(`cor:what->w`, from the simultaneous limits in `eq:buslimhat`) supplies one
measurable rational Green reconstruction, and its almost-everywhere uniqueness
transfers that reconstruction to every characterized representative. Inverting
the Green dilation and applying this common measurable map to the Green law
derive the omitted joint-law step for the scaled representative. -/
theorem she_busemann_green_reconstruction
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature) :
    ∃ F : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
      @Measurable _ _ inferInstance signedCocycleSigma F ∧
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma
        (fun ω => F (GreensCDRP.sheGreen (Z ω) β.1)) ∧
      ∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W Z B →
        (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
          F (sheUnitTemperatureGreen (Z ω) β.1 β.2) = sheScaledBusemann β (B ω)) ∧
        @IdentDistrib _ _ (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          sheBusemannGreenSigma
          (fun ω => (F (GreensCDRP.sheGreen (Z ω) β.1), GreensCDRP.sheGreen (Z ω) β.1))
          (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Use the measurable rational reconstruction of a characterized unit field.
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  obtain ⟨R, hR, hRpoint⟩ := hB₀.2.2.1
  let F := fun G => sheScaledBusemann β (R (inverseGreenReadout β G))
  have hF : @Measurable _ _ inferInstance signedCocycleSigma F :=
    (measurable_sheScaledBusemann β).comp (hR.comp (measurable_inverseGreenReadout β))
  -- The Green law remains valid on the completed canonical space.
  have hraw := she_green_unit_temperature_law_provider P.1 W hW Z hZ β.1 β.2
  have hm' := hraw.aemeasurable_fst.nullMeasurable.measurable'
  have hlaw := identDistrib_completion_source P.1 hraw
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let : MeasurableSpace (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) :=
    sheBusemannGreenSigma
  refine ⟨F, hF, ?_, ?_⟩
  · exact hF.comp hm'
  · intro B hB
    -- Unit uniqueness makes the same reconstruction work for every representative.
    have heq : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        F (sheUnitTemperatureGreen (Z ω) β.1 β.2) = sheScaledBusemann β (B ω) := by
      filter_upwards [original_noise_busemann_ae_unique_provider P.1 W Z B₀ B hB₀ hB] with ω hω
      simp only [F, inverseGreenReadout_unit, ← hRpoint ω, hω]
    refine ⟨heq, ?_⟩
    -- Apply the same measurable map to both sides of the Green law.
    have hpair : Measurable (fun G => (F G, G)) := hF.prodMk measurable_id
    have hjoint := hlaw.comp hpair
    exact hjoint.trans (IdentDistrib.of_ae_eq hjoint.aemeasurable_snd
      (heq.mono (fun _ h => Prod.ext h rfl)))

end KPZHorizon
end
