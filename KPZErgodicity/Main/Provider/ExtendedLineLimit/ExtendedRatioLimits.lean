module

public import KPZErgodicity.Main.Shape.CesaroLineRatioTransfer
public import KPZErgodicity.Main.Provider.ExtendedPointLimit.ExtendedPointConeBounds
public import KPZErgodicity.Main.Provider.ExtendedPointLimit.ExtendedPointRatioLimit
public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.Main.Provider.RecoveryIntegrals.RecoveryIntegralsContinuous
public import KPZErgodicity.Main.Shape.CesaroFlankShapeEvents

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-- The four conclusions of `pr:buslim` hold on one measurable full event for
the supplied Cesàro law and signed extension. The line clauses use the D1
initial-data class and the uniform bounded-terminal cone repair KM-E12. -/
theorem extended_ratio_limits_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E,
        (∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
          (∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
            ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
              ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
                is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
                ratio ≤ (1 + eps) ^ 2 * upper ∧
                (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) ∧
          (∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
            ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
              ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                is_line_source_ratio (Z p.1) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
                is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
                ratio ≤ (1 + eps) ^ 3 * upper ∧
                (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio)) ∧
        (∀ lam : ℝ, lam ∉ extendedExceptionalSlopes (F p) →
          ∃ hlam : lam ∈ equalSignDomain (F p),
            (∀ C eps : ℝ, 0 < C → 0 < eps →
              ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
                ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
                  ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                    is_point_source_ratio (Z p.1) r z q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                    |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps) ∧
            (∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
              ∀ C eps : ℝ, 0 < C → 0 < eps →
                ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
                  ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                    is_line_source_ratio (Z p.1) f r q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                    |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps)) := by
  -- Take both point-source events and untruncated recovery for this law and field.
  obtain ⟨Econe, hconeMeas, hconeOne, hcone⟩ :=
    extended_point_cone_bounds_provider ι P W hW hrecall Z hZ BM hBM D hdense ν
      hconstructed F hF
  obtain ⟨Elimit, hlimitMeas, hlimitOne, hlimit⟩ :=
    extended_point_ratio_limit_provider ι P W hW hrecall Z hZ BM hBM D hdense ν
      hconstructed F hF
  have hrecovery := recovery_integrals_continuous_provider ι P W hW hrecall Z hZ BM hBM
    D hdense ν hconstructed F hF ⊤
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Reuse the accepted Green-shape event on the Cesàro extension.
  have hflank := cesaro_flank_shape_events ι P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  -- Keep the first conjunct, the Green-shape event for the same extension law.
  have hg : ∀ᵐ p ∂extendedProbability ν, ∃ hp : green_positive (Z p.1),
      Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0) := hflank.1
  have hconeAE : ∀ᵐ p ∂extendedProbability ν, p ∈ Econe :=
    (mem_ae_iff_prob_eq_one hconeMeas).mpr hconeOne
  have hlimitAE : ∀ᵐ p ∂extendedProbability ν, p ∈ Elimit :=
    (mem_ae_iff_prob_eq_one hlimitMeas).mpr hlimitOne
  -- Extract a measurable full subset after intersecting all four events.
  have hcommon := hconeAE.and (hlimitAE.and (hg.and hrecovery))
  obtain ⟨E, hEae, hEm, hE⟩ := hcommon.exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).mp hEae, ?_⟩
  intro p hEp
  obtain ⟨hpc, hpl, ⟨hp, hshape⟩, hrec⟩ := hE p hEp
  constructor
  · intro lam C eps tau hC heps htau
    -- Retain the point bounds and integrate their cone for each line datum.
    have hpoint := hcone p hpc lam C eps tau hC heps htau
    refine ⟨hpoint, ?_⟩
    intro f hf
    obtain ⟨rp, lp, hrp⟩ := hrec lam .plus
    obtain ⟨rm, lm, hrm⟩ := hrec lam .minus
    obtain ⟨R, delta, hR, hdelta, hbounds⟩ := hpoint
    exact line_flank_bounds_of_point_cone ⟨Z p.1, hp⟩ hshape f lam hf C eps tau hC heps htau
      (F p lam .plus) (F p lam .minus) rp lp rm lm hrp hrm R delta hR hdelta hbounds
  · intro lam hnonexceptional
    -- Use the same equal-sign witness and unsigned representative in both limit clauses.
    obtain ⟨hlam, hpoint⟩ := hlimit p hpl lam hnonexceptional
    refine ⟨hlam, hpoint, ?_⟩
    intro f hf C eps hC heps
    exact line_ratio_limit_of_point_limit ⟨Z p.1, hp⟩ hshape f lam hf C eps hC heps
      (unsignedBusemann (F p) ⟨lam, hlam⟩) (fun η hη => hpoint C η hC hη)

end KPZErgodicity

end
