module

public import KPZErgodicity.Proofs.RealizationTransfer.SampledLineCoreAux
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastGreenField
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- The sampled pullback in `1f1s-cv` converges to either signed attractor class
at a nonexceptional slope. This uses `line_ratios_ae` from
KM-PROVE-RT-SYNC-LINE for `l2p-buslim` and `exists_past_attractor_family`
from KM-PROVE-RT-SYNC-FAMILY for the attractor in `f-la6`. -/
theorem sampled_line_attraction_provider_of_deps
    (h_line_ratios_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B),
      ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
            F ∈ AppendixC.initialDataClass lam →
            (lam ∉ exceptionalSlopes (B ω) →
              ∃ heq : lam ∈ equalSignDomain (B ω),
                is_line_busemann_limit (M.green ω) (B ω) ⟨lam, heq⟩ F) ∧
            ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
              ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
                ∀ x : ℝ, ∃ v : ℝ,
                  is_line_source_ratio (M.green ω) F r 0 0 0 x v ∧
                  v ≤ K * Real.exp (c * |x|))
    (h_exists_past_attractor_family :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B),
      ∃ A : Ω → AttractorFamily,
            @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
            (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
            ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N) (hD : is_she_cocycle M N D)
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam ∉ exceptionalSlopes (B ω), ∀ sig : BusemannSign,
      ∀ (f : T → AppendixCExtension.Profile),
        (fun t => positiveProfile (f t)) ∈ sampledInitialDataClass lam T →
        ∃ u : State, IsAttractorClass (B ω) lam sig u ∧
          Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
            (AppendixCExtension.normalize (f t))) (sampledPositiveInfinity T) (𝓝 u) := by
  let : Countable T := hT.to_subtype
  obtain ⟨A, _, _, hA⟩ := h_exists_past_attractor_family M B hB
  -- Intersect the shifted kernel and physical cocycle events over all samples.
  have hGreen := ae_all_iff.mpr (fun t : T => green_shift_covariance_provider M (-(t.1 : ℝ)))
  have hPhysical := ae_all_iff.mpr (fun t : T =>
    (M.shiftPreserving (-(t.1 : ℝ))).quasiMeasurePreserving.ae hD.2.2.2.2)
  filter_upwards [h_line_ratios_ae M B hB, hA, hGreen, hPhysical]
    with ω hLine hAttractor hGreenω hPhysicalω
  intro lam hlam sig f hf
  -- Extend the sampled profiles to an admissible line datum.
  obtain ⟨F, hF, hSample⟩ := hf
  obtain ⟨hLimit, K, c, R, hK, hc, _, hBound⟩ := hLine lam F hF
  obtain ⟨heq, hLimit⟩ := hLimit hlam
  let r (t : T) : AppendixC.NonpositiveTime :=
    ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩
  let u (t : T) : State :=
    sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω) (normalize (f t))
  have hDuration : Tendsto (fun t : T => (t.1 : ℝ)) (sampledPositiveInfinity T) atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_comap
  have hSource : Tendsto (fun t => (r t).1) (sampledPositiveInfinity T) atBot :=
    tendsto_neg_atTop_atBot.comp hDuration
  -- At positive durations the physical cocycle is the ratio of the two SHE values.
  have hRatio : ∀ᶠ t in sampledPositiveInfinity T, ∀ x,
      is_line_source_ratio (M.green ω) F (r t) 0 0 0 x ((u t).1.1 x) := by
    filter_upwards [hDuration.eventually (eventually_ge_atTop (1 : ℝ))] with t ht
    have htpos : (0 : ℝ) < (t.1 : ℝ) := zero_lt_one.trans_le ht
    have hr : (r t).1 < 0 := neg_neg_of_pos htpos
    let ω' := M.noiseShift (-(t.1 : ℝ)) ω
    have hSlice (y : ℝ) : (F (r t) y : ℝ) = (f t).1 y :=
      congrArg (fun data : SampledInitialDatum T => (data t y : ℝ)) hSample
    obtain ⟨d, hd, hnumer⟩ := hPhysicalω t t.1 htpos (normalize (f t))
    -- Translate the restarted kernel and undo the input normalization.
    have hTransport (x v : ℝ)
        (hv : GreensCDRP.she_solution_value (M.green ω') 1 0 (t.1 : ℝ) x htpos
          (normalize (f t)).1.1 v) :=
      positive_finite_integral_of_shifted_she_value (M.green ω) (M.green ω')
        (t.1 : ℝ) x htpos F (r t) hr (f t) hSlice (fun y => by
          simpa only [ω', r, AppendixC.green, zero_add, add_neg_cancel] using
            hGreenω t 0 y (t.1 : ℝ) x htpos) v hv
    obtain ⟨hdGuard, hdValue⟩ := hTransport 0 d hd
    intro x
    obtain ⟨n, hn, hu⟩ := hnumer x
    obtain ⟨hnGuard, hnValue⟩ := hTransport x n hn
    -- The same positive input factor cancels from the two guarded integrals.
    refine ⟨hr, hr, hnGuard, hdGuard, ?_⟩
    rw [hnValue, hdValue, mul_div_mul_left _ _ ((f t).2.2.1 0).ne']
    exact hu
  -- Either sign represents the same limit at a nonexceptional slope.
  have hTarget (x : ℝ) :
      attractorProfile (B ω) lam sig x =
        Real.exp (unsignedBusemann (B ω) ⟨lam, heq⟩ ((0, 0), (0, x))) := by
    change Real.exp (B ω lam sig ((0, 0), (0, x))) =
      Real.exp (B ω lam .minus ((0, 0), (0, x)))
    have hSigns : B ω lam .minus = B ω lam .plus := heq
    cases sig with
    | minus => rfl
    | plus => rw [← hSigns]
  -- Restrict the line limit to sampled source times and endpoints in a compact spatial set.
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun t x => (u t).1.1 x) (attractorProfile (B ω) lam sig)
        (sampledPositiveInfinity T) J := by
    obtain ⟨C, hC, hBall⟩ := hJ.isBounded.subset_closedBall_lt (0 : ℝ) 0
    refine Metric.tendstoUniformlyOn_iff.mpr fun eps heps => ?_
    obtain ⟨R', _, hApprox⟩ := hLimit C eps hC heps
    filter_upwards [hSource.eventually (eventually_le_atBot R'), hRatio] with t ht htRatio
    intro x hx
    have hxC : |x| ≤ C := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hBall hx
    have hBox : ((0, 0), (0, x)) ∈ ratioEndpointBox C :=
      ⟨by simpa only [abs_zero] using hC.le, by simpa only [abs_zero] using hC.le,
        by simpa only [abs_zero] using hC.le, hxC⟩
    obtain ⟨v, hv, hNear⟩ := hApprox (r t) ht _ hBox
    have he := line_source_ratio_unique (M.green ω) F (r t) x _ _ (htRatio x) hv
    simpa only [Real.dist_eq, hTarget x, he, abs_sub_comm] using hNear
  -- At zero all sampled states equal one, so the limit already has the class normalization.
  have : (sampledPositiveInfinity T).NeBot :=
    comap_neBot_iff_frequently.mpr (frequently_atTop.mpr fun t => by
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunbounded t
      exact ⟨s, hts.le, ⟨⟨s, hs⟩, rfl⟩⟩)
  have hAtZero := (hUniform {0} isCompact_singleton).tendsto_at (Set.mem_singleton (0 : ℝ))
  have hAtOne (t : T) : (u t).1.1 0 = 1 := (u t).2
  have hOne : Tendsto (fun t => (u t).1.1 0) (sampledPositiveInfinity T) (𝓝 1) := by
    simp only [hAtOne]
    exact tendsto_const_nhds
  have hZero : attractorProfile (B ω) lam sig 0 = 1 := tendsto_nhds_unique hAtZero hOne
  have hClass := hAttractor lam sig
  have hProfile : (A ω lam sig).1.1 = attractorProfile (B ω) lam sig := by
    obtain ⟨p, hp, he⟩ := hClass
    funext x
    rw [← he]
    change p.1 x / p.1 0 = _
    rw [hp x, hp 0, hZero, div_one]
  -- Use the same guarded ratios to transfer the exponential majorant to the sampled states.
  have hMajorant : ∀ᶠ t in sampledPositiveInfinity T, ∀ x,
      (u t).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hSource.eventually (eventually_le_atBot R), hRatio] with t ht htRatio
    intro x
    obtain ⟨v, hv, hle⟩ := hBound (r t) ht x
    rw [line_source_ratio_unique (M.green ω) F (r t) x _ _ (htRatio x) hv]
    exact hle
  -- The guarded state convergence theorem supplies the Gaussian-weighted convergence.
  refine ⟨A ω lam sig, hClass, ?_⟩
  apply tendsto_state_of_guarded_line_ratios (M.green ω) F r (sampledPositiveInfinity T)
    u (A ω lam sig) hRatio ?_ ⟨K, c, hK, hc, hMajorant⟩
  rw [hProfile]
  exact hUniform

end KPZErgodicity.RealizationTransfer.Proofs

end
