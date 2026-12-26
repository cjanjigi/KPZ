module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorProfile
public import KPZErgodicity.Frozen.Main.Synchronization.PastGreenSigma
public import KPZErgodicity.Main.GreenReconstruction.GreenSignedFamily
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The Green evaluations in the past field of `thm:1f1s` are measurable. -/
theorem measurable_pastGreen_coordinate
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (q : PastGreenEndpoint) :
    @Measurable _ _ (pastGreenSigma Z) _
      (fun ω => GreensCDRP.sheGreen (Z ω) 1
        ⟨(q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2), q.2.1⟩) := by
  exact Measurable.of_comap_le (le_iSup (fun q : PastGreenEndpoint =>
    MeasurableSpace.comap (fun ω => GreensCDRP.sheGreen (Z ω) 1
      ⟨(q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2), q.2.1⟩) (borel ℝ)) q)

-- Use the countable readout on past endpoints and a constant on future endpoints.
private noncomputable def pastCountableGreenReadout (z : GreensCDRP.NormalizedGreenFunction) :
    CountableGreenReadout :=
  fun q => if q.1.2.1 ≤ 0 then countableGreenReadout z q else 0

private theorem measurable_pastCountableGreenReadout
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual) :
    @Measurable _ _ (pastGreenSigma Z) _ (fun ω => pastCountableGreenReadout (Z ω)) := by
  let : MeasurableSpace HermiteSobolev.HDual := pastGreenSigma Z
  apply Measurable.of_eval
  intro q
  by_cases hq : q.1.2.1 ≤ 0
  · let p : PastGreenEndpoint :=
      ⟨rationalCocycleEndpoint q.1, Rat.cast_lt.mpr q.2, Rat.cast_nonpos.mpr hq⟩
    simpa only [pastCountableGreenReadout, ite_eq_left hq, countableGreenReadout,
      p, rationalCocycleEndpoint] using measurable_pastGreen_coordinate Z p
  · simp only [pastCountableGreenReadout, ite_eq_right hq]
    exact measurable_const

-- Both evaluations of the guarded ratio have terminal time zero.
private theorem pastCountableGreenRatio_eq (z : GreensCDRP.NormalizedGreenFunction)
    (lam q : ℚ) (n : ℕ) :
    countableGreenRatio lam ((0, 0), (0, q)) n (pastCountableGreenReadout z) =
      countableGreenRatio lam ((0, 0), (0, q)) n (countableGreenReadout z) := by
  unfold countableGreenRatio
  split_ifs
  · simp only [pastCountableGreenReadout, le_refl, ite_true]
  · rfl

-- Recover the logarithm of the ratio limit at a rational slope.
private theorem pastGreen_log_readout_eq (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (b : ContinuousCocycle) (h : is_dense_green_ratio_limit z lam b) (q : ℚ) :
    rationalCocycleLogReadout lam (pastCountableGreenReadout z) ((0, 0), (0, q)) =
      b ((0, 0), (0, (q : ℝ))) := by
  obtain ⟨v, hv, ht⟩ := h ((0, 0), (0, q))
  have hratio := countableGreenRatio_eventually_eq z lam ((0, 0), (0, q)) v hv
  have hlimit := ht.congr' (hratio.mono fun n hn =>
    ((pastCountableGreenRatio_eq z lam q n).trans hn).symm)
  have hread := countableGreenRatioLimit_eq_of_tendsto lam ((0, 0), (0, q))
    (pastCountableGreenReadout z) _ hlimit
  simp only [rationalCocycleLogReadout, hread, Real.log_exp, rationalCocycleEndpoint, Rat.cast_zero]

private noncomputable def pastGreenApprox
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (lam : ℝ) (sig : BusemannSign) (q : ℚ) (n : ℕ) (ω : HermiteSobolev.HDual) : ℝ :=
  rationalCocycleLogReadout (greenSignedApprox sig n lam)
    (pastCountableGreenReadout (Z ω)) ((0, 0), (0, q))

-- The total scalar limit is taken in the past measurable space.
private theorem measurable_pastGreen_limit
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (lam : ℝ) (sig : BusemannSign) (q : ℚ) :
    @Measurable _ _ (pastGreenSigma Z) _
      (fun ω => Real.exp (limUnder atTop (fun n => pastGreenApprox Z lam sig q n ω))) := by
  let : MeasurableSpace HermiteSobolev.HDual := pastGreenSigma Z
  have hf (n : ℕ) : Measurable (pastGreenApprox Z lam sig q n) :=
    (measurable_pi_apply ((0, 0), (0, q))).comp
      ((measurable_rationalCocycleLogReadout (greenSignedApprox sig n lam)).comp
        (measurable_pastCountableGreenReadout Z))
  exact Real.measurable_exp.comp
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hf n).stronglyMeasurable)).measurable

/-- The rational coordinates of the time-zero profile in `f-la6` have a
past-Green measurable version as used in `thm:1f1s`. The ratio limits in
`eq:buslimhat` and the one-sided limits in `Buscont` identify the coordinates
on the common reconstruction event. -/
theorem exists_pastGreen_coordinates
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual),
      M.probability = HermiteSobolev.completedMeasure P.1 →
      ∀ (B : HermiteSobolev.HDual → SignedCocycle),
        is_original_noise_busemann P.1 M.noise M.green B →
        ∃ L : HermiteSobolev.HDual → ℝ → BusemannSign → ℚ → ℝ,
          (∀ lam sig q, @Measurable _ _ (pastGreenSigma M.green) _
            (fun ω => L ω lam sig q)) ∧
          (∀ᵐ ω ∂M.probability, ∀ lam sig q,
            L ω lam sig q = attractorProfile (B ω) lam sig (q : ℝ)) := by
  intro M hP B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  refine ⟨fun ω lam sig q => Real.exp (limUnder atTop (fun n => pastGreenApprox M.green lam sig q n ω)),
    measurable_pastGreen_limit M.green, ?_⟩
  -- Use the simultaneous reconstruction event for every slope, sign and coordinate.
  rw [hP]
  filter_upwards [hB.2.2.2] with ω hω
  intro lam sig q
  -- Compose the dense signed limit with the rational approximation on the chosen side.
  let u (n : ℕ) : DenseSlopeIndex rationalBusemannSlopes :=
    ⟨(greenSignedApprox sig n lam : ℝ), ⟨greenSignedApprox sig n lam, rfl⟩⟩
  have hu : Tendsto u atTop
      (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
        (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam)) :=
    tendsto_comap_iff.mpr (tendsto_greenSignedApprox lam sig)
  have hsigned := hω.2 lam sig ((0, 0), (0, (q : ℝ)))
  have hlim : Tendsto (fun n => B ω (u n : ℝ) .minus ((0, 0), (0, (q : ℝ)))) atTop
      (𝓝 (B ω lam sig ((0, 0), (0, (q : ℝ))))) := by
    cases sig <;> simp only [dense_signed_limit] at hsigned <;> exact hsigned.comp hu
  -- Identify each logarithmic coordinate on this event and exponentiate the limit.
  have hf_eq (n : ℕ) :
      pastGreenApprox M.green lam sig q n ω = B ω (u n : ℝ) .minus ((0, 0), (0, (q : ℝ))) :=
    pastGreen_log_readout_eq _ _ _ (hω.1 (greenSignedApprox sig n lam)) q
  have hread := hlim.congr' (Eventually.of_forall fun n => (hf_eq n).symm)
  change Real.exp (limUnder atTop (fun n => pastGreenApprox M.green lam sig q n ω)) =
    Real.exp (B ω lam sig ((0, 0), (0, (q : ℝ))))
  rw [hread.limUnder_eq]

end KPZErgodicity
end
