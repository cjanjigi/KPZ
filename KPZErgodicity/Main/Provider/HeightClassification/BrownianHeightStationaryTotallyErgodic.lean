module

public import KPZErgodicity.Main.Green.StationaryHeightPathTransport
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianScalarStationaryTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- `thm:KPZunique`: logarithmically transport the stationary Brownian state path
to its height path, preserving the forward law and total ergodicity. -/
theorem brownian_height_stationary_totally_ergodic_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    IsProbabilityMeasure (brownianHeightLaw Q lam) ∧
    is_invariant_height_initial M (brownianHeightLaw Q lam) ∧
    ∃ R : Measure (ℝ → HeightState), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianHeightLaw Q lam ∧
      Measure.map (fun p : ℝ → HeightState => fun t : Set.Ici (0 : ℝ) => p t) R =
        heightPathLaw M (brownianHeightLaw Q lam) ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) R R) ∧
      ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) R := by
  -- The scalar theorem supplies the invariant initial law and its stationary state path.
  obtain ⟨_, _, hPprob, hPinv, _, _, _, R, hRprob, hzero, hforward, _, hshift, herg⟩ :=
    brownian_scalar_stationary_totally_ergodic M Q hQ lam
  -- Apply the common logarithmic path transport to every height clause.
  obtain ⟨hlogprob, hloginv, hheightprob, hheightzero, hheightforward, hheightshift,
    hheighterg⟩ := stationary_height_path_transport M (brownianStateLaw Q lam) hPinv R
      hzero hforward hshift herg
  -- The height initial and path laws are the frozen logarithmic pushforwards.
  let Rheight : Measure (ℝ → HeightState) := R.map (fun p t => logDensityState (p t))
  refine ⟨?_, ?_, ⟨Rheight, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [brownianHeightLaw] using hlogprob
  · simpa only [brownianHeightLaw] using hloginv
  · exact hheightprob
  · simpa only [brownianHeightLaw] using hheightzero
  · simpa only [brownianHeightLaw] using hheightforward
  · exact hheightshift
  · exact hheighterg

end KPZErgodicity

end
