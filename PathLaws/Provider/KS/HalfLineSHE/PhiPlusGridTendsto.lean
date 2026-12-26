module

public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerBoundaryTouchNull
import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridTendstoAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set
open scoped ENNReal PathLaws.KS Topology

/-- The positive dyadic grid partitions decrease to the surviving partition at
each fixed positive endpoint in Dunlap–Sørensen, `eq:limphi`, with KS-E42. -/
theorem phiPlusGrid_tendsto_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂P,
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ₊.1 * θ) t x ht),
      ∃ hDpos : 0 < tiltedPartition (Z ω) (σ₊.1 * θ) t x ht hD,
      ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q},
        let Φ := fun n => phiPlusGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q
        Antitone Φ ∧ Tendsto Φ atTop (𝓝 (phiHalfLine σ₊ (Z ω) θ ⟨t, ht⟩ x hD hDpos Q)) := by
  -- The KS-E42 nullity theorem supplies the same polymer and partition for every mesh.
  filter_upwards [tiltedPolymer_boundaryTouch_null P W hW Z hZ (σ₊.1 * θ) t x ht hx]
    with ω hω
  obtain ⟨hD, hDpos, Q, hnull⟩ := hω
  refine ⟨hD, hDpos, Q, ?_, ?_⟩
  · -- Grid refinement decreases survival mass, and the common partition is positive.
    intro n m hnm
    exact mul_le_mul_of_nonneg_right
      (measureReal_mono (dyadic_events_antitone ⟨t, ht⟩ hnm)) hDpos.le
  · -- Multiply the strict survival mass limit by the common finite partition.
    have hmass := positiveGridSurvival_measure_tendsto ⟨t, ht⟩ Q.1 hnull
    unfold phiHalfLine
    rw [ite_eq_left (show σ₊.1 = 1 from rfl)]
    exact hmass.mul_const (tiltedPartition (Z ω) (σ₊.1 * θ) t x ht hD)

end PathLaws.KS

end
