module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Main.Provider.ExtendedLineLimit.ExtendedRatioLimits
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The original-noise line bounds and limits of `l2p-buslim` and `eq:buslim2`. -/
theorem line_busemann_limits_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
        ∀ C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
          ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_line_source_ratio (Z ω) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
              is_flank_recovery_sum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 3 * upper ∧
              (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio) ∧
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
            is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ f := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  -- Construct one extension agreeing with the given original-noise field.
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) :=
    extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Take both extended line conclusions on the same event and fiber.
  obtain ⟨E, hEm, hEone, hline⟩ :=
    extended_ratio_limits_provider ι P W hW hrecall Z hZ BM hBM _ hdense ν hces F hF
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hjoint : ∀ᵐ p ∂extendedProbability ν, p ∈ E ∧ F p = B (extendedBase p) :=
    hEae.and heq
  -- Descend a joint witness to the completed original-noise law.
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ hjoint
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hdesc)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω
  have hw := Classical.byContradiction (fun hn => hω (hNsub hn))
  obtain ⟨c, hc, he⟩ := hw
  have h := hline (ω, c) hc
  change F (ω, c) = B ω at he
  rw [he] at h
  constructor
  · intro lam f hf C eps tau hC heps htau
    exact (h.1 lam C eps tau hC heps htau).2 f hf
  · intro lam hlam
    obtain ⟨hdom, _, hlimit⟩ := h.2 lam hlam
    exact ⟨hdom, hlimit⟩

end KPZErgodicity
end
