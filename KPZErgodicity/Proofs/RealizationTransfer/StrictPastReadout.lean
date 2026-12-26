module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastBusemann
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

private noncomputable abbrev strictPastNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (T : ℝ) :=
  ⨆ a : Set.Iio T, @GreensCDRP.noiseSigma _ inferInstance
    P W ⊥ a.1 (EReal.bot_lt_coe a.1)

private theorem null_le_strictPastNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (T : ℝ) :
    @GreensCDRP.nullSigmaAlgebra _ inferInstance
      P ≤ strictPastNoise P W T := by
  let a : Set.Iio T := ⟨T - 1, by simp only [Set.mem_Iio]; linarith⟩
  exact (GreensCDRP.nullSigmaAlgebra_le_noiseSigma
    P W ⊥ a.1 _).trans (le_iSup_of_le a le_rfl)

private theorem measurable_ae_of_complete {Ω β : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [P.IsComplete]
    (hm : GreensCDRP.nullSigmaAlgebra P ≤ m) {U V : Ω → β}
    (hU : Measurable[m] U) (hUV : V =ᵐ[P] U) : Measurable[m] V := by
  intro A hA
  have hn : P {ω | V ω ≠ U ω} = 0 := ae_iff.mp hUV
  have hnull (S : Set Ω) (hS : S ⊆ {ω | V ω ≠ U ω}) : MeasurableSet[m] S := by
    have hz : P S = 0 := measure_mono_null hS hn
    apply hm
    unfold GreensCDRP.nullSigmaAlgebra
    exact MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_of_null hz, hz⟩
  have he : V ⁻¹' A = (U ⁻¹' A ∩ {ω | V ω ≠ U ω}ᶜ) ∪
      (V ⁻¹' A ∩ {ω | V ω ≠ U ω}) := by
    ext ω
    by_cases h : V ω = U ω <;> simp [h]
  rw [he]
  exact ((hU hA).inter (hnull _ (fun _ h => h)).compl).union
    (hnull _ Set.inter_subset_right)

private theorem measurable_strictPast_rational_ratio
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete] (W : GreensCDRP.SpaceTimeNoise Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (T : ℝ) (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (hs : (q.1.1 : ℝ) < T) (ht : (q.2.1 : ℝ) < T) (n : ℕ) :
    Measurable[strictPastNoise P W T]
      (fun ω => countableGreenRatio lam q n (countableGreenReadout (Z ω))) := by
  classical
  -- The finite prefix uses the guarded constant; genuine ratios use their two time bands.
  unfold countableGreenRatio
  split_ifs with hg
  · obtain ⟨a, ha, haT⟩ := exists_between (max_lt hs ht)
    have hsa : (q.1.1 : ℝ) < a := (le_max_left _ _).trans_lt ha
    have hta : (q.2.1 : ℝ) < a := (le_max_right _ _).trans_lt ha
    have hread (p : ℚ × ℚ) (hp : -((n : ℚ) + 1) < p.1) (hpa : (p.1 : ℝ) < a) :
        Measurable[strictPastNoise P W T] (fun ω => countableGreenReadout (Z ω)
          ⟨((-((n : ℚ) + 1), lam * ((n : ℚ) + 1)), p), hp⟩) := by
      have htime : (-((n : ℚ) + 1) : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp
      have hm := GreensCDRP.measurable_noiseSigma_rnField_apply
        P W Z
        hZ
        (-((n : ℚ) + 1)) (lam * ((n : ℚ) + 1)) p.1 p.2 1 htime
      have hle := (GreensCDRP.noiseSigma_mono P W
        (EReal.coe_lt_coe_iff.mpr htime) (EReal.bot_lt_coe a) bot_le
        (EReal.coe_le_coe_iff.mpr hpa.le)).trans
          (le_iSup (fun a : Set.Iio T => @GreensCDRP.noiseSigma _
            inferInstance P
            W ⊥ a.1 (EReal.bot_lt_coe a.1)) ⟨a, haT⟩)
      have hc : Measurable[strictPastNoise P W T] (fun _ : Ω =>
        GreensCDRP.heat ((p.1 : ℝ) - (-((n : ℚ) + 1) : ℝ))
          ((p.2 : ℝ) - (lam * ((n : ℚ) + 1) : ℝ))) := measurable_const
      simpa only [countableGreenReadout, AppendixC.green, GreensCDRP.sheGreen,
        GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, ContinuousMap.coe_mk,
        Pi.mul_def, Rat.cast_neg, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one, Rat.cast_mul] using hc.mul (hm.mono hle le_rfl)
    exact (hread q.2 hg.2 hta).div (hread q.1 hg.1 hsa)
  · exact measurable_const

private theorem measurable_strictPast_rational_eval
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete] (W : GreensCDRP.SpaceTimeNoise Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : Reconstructs rationalBusemannSlopes P Z B)
    (T : ℝ) (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (hs : (q.1.1 : ℝ) < T) (ht : (q.2.1 : ℝ) < T) :
    Measurable[strictPastNoise P W T]
      (fun ω => B ω (lam : ℝ) .minus (rationalCocycleEndpoint q)) := by
  -- Reconstruct exp(B) from the actual eventual point-source witnesses.
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n => countableGreenRatio lam q n (countableGreenReadout (Z ω)))
        atTop (𝓝 (Real.exp (B ω (lam : ℝ) .minus (rationalCocycleEndpoint q)))) := by
    filter_upwards [hB.2.2.2] with ω hω
    obtain ⟨v, hv, hvlim⟩ := hω.1 ⟨(lam : ℝ), ⟨lam, rfl⟩⟩ q
    apply hvlim.congr'
    filter_upwards [countableGreenRatio_eventually_eq (Z ω) lam q v hv] with n hn
    exact hn.symm
  -- The measurable limsup agrees with the positive exponential on this fixed coordinate.
  have hm : Measurable[strictPastNoise P W T] (fun ω =>
      Real.log (limsup (fun n => countableGreenRatio lam q n
        (countableGreenReadout (Z ω))) atTop)) :=
    Real.measurable_log.comp (Measurable.limsup
      (measurable_strictPast_rational_ratio P W Z hZ T lam q hs ht))
  apply measurable_ae_of_complete P (null_le_strictPastNoise P W T) hm
  filter_upwards [hlim] with ω hω
  rw [hω.limsup_eq, Real.log_exp]

private theorem measurable_strictPast_rational_slope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete] (W : GreensCDRP.SpaceTimeNoise Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : Reconstructs rationalBusemannSlopes P Z B)
    (T : ℝ) (lam : ℚ) (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : q.1.1 ≤ T) (ht : q.2.1 ≤ T) :
    Measurable[strictPastNoise P W T] (fun ω => B ω (lam : ℝ) .minus q) := by
  -- Approximate both times strictly from below, including endpoints at T.
  let u : ℕ → (ℚ × ℚ) × (ℚ × ℚ) := fun n =>
    ((greenSignedApprox .minus n q.1.1, greenSignedApprox .minus n q.1.2),
      (greenSignedApprox .minus n q.2.1, greenSignedApprox .minus n q.2.2))
  have hu (r : ℝ) : Tendsto (fun n => (greenSignedApprox .minus n r : ℝ))
      atTop (𝓝 r) :=
    (tendsto_greenSignedApprox r .minus).mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun n => rationalCocycleEndpoint (u n)) atTop (𝓝 q) :=
    ((hu q.1.1).prodMk_nhds (hu q.1.2)).prodMk_nhds
      ((hu q.2.1).prodMk_nhds (hu q.2.2))
  have hall (n : ℕ) := measurable_strictPast_rational_eval P W Z hZ B hB T lam (u n)
      ((greenSignedApprox_minus_lt n q.1.1).trans_le hs)
      ((greenSignedApprox_minus_lt n q.2.1).trans_le ht)
  let : MeasurableSpace Ω := strictPastNoise P W T
  apply measurable_of_tendsto_metrizable (f := fun n ω =>
    B ω (lam : ℝ) .minus (rationalCocycleEndpoint (u n)))
    hall
  exact tendsto_pi_nhds.mpr fun ω => ((B ω (lam : ℝ) .minus).continuous.tendsto q).comp hq

private theorem measurable_strictPast_eval
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete] (W : GreensCDRP.SpaceTimeNoise Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : Reconstructs rationalBusemannSlopes P Z B)
    (T lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : q.1.1 ≤ T) (ht : q.2.1 ≤ T) :
    Measurable[strictPastNoise P W T] (fun ω => B ω lam sig q) := by
  -- Each fixed signed coordinate is the one-sided limit of rational-minus coordinates.
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n => B ω (greenSignedApprox sig n lam : ℝ) .minus q)
        atTop (𝓝 (B ω lam sig q)) := by
    filter_upwards [hB.2.2.2] with ω hω
    have hsub : Tendsto (fun n => (⟨(greenSignedApprox sig n lam : ℝ),
        ⟨greenSignedApprox sig n lam, rfl⟩⟩ : DenseSlopeIndex rationalBusemannSlopes))
        atTop (Filter.comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_greenSignedApprox lam sig)
    cases sig with
    | minus => exact (hω.2 lam .minus q).comp hsub
    | plus => exact (hω.2 lam .plus q).comp hsub
  have hm : Measurable[strictPastNoise P W T] (fun ω =>
      limsup (fun n => B ω (greenSignedApprox sig n lam : ℝ) .minus q) atTop) :=
    Measurable.limsup (fun n => measurable_strictPast_rational_slope
      P W Z hZ B hB T (greenSignedApprox sig n lam) q hs ht)
  apply measurable_ae_of_complete P (null_le_strictPastNoise P W T) hm
  filter_upwards [hlim] with ω hω
  exact hω.limsup_eq.symm

set_option linter.unusedVariables false in
/-- Past measurability from the Green ray limits and signed limits (`Bproc.indep`, `eq:buslimhat`). -/
theorem past_busemann_le_strict_past
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (B : Ω → SignedCocycle) (hB : Reconstructs rationalBusemannSlopes μ Z B)
    (T : ℝ) : pastBusemann B T ≤ (⨆ a : Set.Iio T, GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1)) := by
  -- The Borel sigma algebra of continuous maps is generated by countable evaluations.
  refine iSup₂_le fun lam sig => ?_
  rw [← measurable_iff_comap_le]
  have heval (q : (ℝ × ℝ) × (ℝ × ℝ)) (hs : q.1.1 ≤ T) (ht : q.2.1 ≤ T) :=
    measurable_strictPast_eval μ W Z hZ B hB T lam sig q hs ht
  let : MeasurableSpace Ω := strictPastNoise μ W T
  have : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact heval ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)) q.1.1.2 q.2.1.2


end KPZErgodicity.RealizationTransfer.Proofs

end
