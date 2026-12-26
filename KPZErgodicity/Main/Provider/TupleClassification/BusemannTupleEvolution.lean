module

import KPZErgodicity.Main.Green.BusemannQuotientEvolution
import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.TupleClassification.IsTupleEvolution
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClass
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleSampleMeasure
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleState

/-! Provider for the tuple evolution statement `mc780`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- `mc780`: the common quotient evolution event, restricted to the actual
Busemann tuple sample, gives the evolution of all tuple coordinates. -/
theorem busemann_tuple_evolution_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∀ᵐ ω ∂busemannTupleSampleMeasure P.1 B lam,
      ∀ st : ForwardTimes, is_tuple_evolution (Z ω.1) st
        (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.1))
        (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.2)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  -- Ensure every sampled cocycle has the guarded tuple domain almost surely.
  obtain ⟨hdom, _⟩ :=
    original_busemann_tuple_domain_event ι P W hW hrecall Z hZ B hB lam
  -- The evolution provider gives one measurable full event for all tuple data.
  obtain ⟨E, hEm, hE, hEvolution⟩ :=
    original_busemann_quotient_evolution_event P.1 W hW Z hZ B hB
  have hEae : ∀ᵐ x ∂μ, x ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  -- Pull this event back from the completed noise law to the sample subtype.
  have hErestrict : ∀ᵐ x ∂μ.restrict {x | B x ∈ busemannTupleDomain lam}, x ∈ E :=
    hEae.filter_mono ae_restrict_le
  have hEsample : ∀ᵐ ω ∂busemannTupleSampleMeasure P.1 B lam, ω.1 ∈ E := by
    rw [ae_restrict_iff_subtype hdom] at hErestrict
    exact hErestrict
  -- Read each coordinate from the shared event as a tuple relation.
  filter_upwards [hEsample] with ω hω
  intro st
  change ∀ i, is_quotient_evolution (Z ω.1) st
    (continuousStateClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.1 i))
    (continuousStateClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.2 i))
  intro i
  exact hEvolution ω.1 hω n lam ω.2 i st

end KPZErgodicity

end
