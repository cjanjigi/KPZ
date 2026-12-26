module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.Extension.InstMeasurableSpaceState
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleTimeLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreenLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleCutLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassCutLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClass
public import KPZErgodicity.Frozen.Main.TupleClassification.RadonTuple
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import Mathlib.MeasureTheory.Measure.Prod
public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleCutProductLaw
import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- This is the continuous class-map pushforward of the `KE57` cut
factorization, used in the law identification following `mc780`. Under
`busemann_tuple_cut_product_law_provider` from
`KM-PROVE-MAIN-TUPLE-CUT`, the map acts on the joint tuple and leaves the
single future Green field fixed. -/
theorem busemann_tuple_class_cut_product_law_provider_of_deps
    (hcut : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (_hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (_hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) (lam : Fin n → ℝ) (T : ℝ),
    busemannTupleCutLaw P.1 Z B lam T =
      (busemannTupleTimeLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) (lam : Fin n → ℝ) (T : ℝ) :
    busemannTupleClassCutLaw P.1 Z B lam T =
      (busemannTupleClassLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T) := by
  -- Both marginals are maps of finite measures on the completed sample space.
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  let : IsFiniteMeasure (busemannTupleSampleMeasure P.1 B lam) := by
    unfold busemannTupleSampleMeasure
    let : IsProbabilityMeasure (show Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) from
        HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
    exact IsFiniteMeasure_comap (μ := (show Measure
      (NullMeasurableSpace HermiteSobolev.HDual P.1) from HermiteSobolev.completedMeasure P.1)) _
  let : SFinite (busemannTupleTimeLaw P.1 B lam T) := by
    unfold busemannTupleTimeLaw busemannTuplePathLaw
    infer_instance
  let : SFinite (tupleFutureGreenLaw P.1 Z T) := by
    unfold tupleFutureGreenLaw
    infer_instance
  -- The class map is measurable coordinatewise.
  have hclass : Measurable (continuousTupleClass (n := n)) :=
    Measurable.of_eval fun i => continuous_continuousStateClass.measurable.comp
      (measurable_pi_apply i)
  -- Push the class map through the first factor of the cut law.
  rw [busemannTupleClassCutLaw, hcut ι P W hW hrecall Z hZ B hB n lam T]
  change Measure.map (Prod.map continuousTupleClass id)
      ((busemannTupleTimeLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T)) = _
  rw [← Measure.map_prod_map (f := continuousTupleClass) (g := id) _ _
    hclass measurable_id]
  rw [Measure.map_id]
  have htime : Measurable (fun p : ℝ → Fin n → AppendixCExtension.State => p T) :=
    measurable_pi_apply T
  have hlaw : Measure.map continuousTupleClass (busemannTupleTimeLaw P.1 B lam T) =
      busemannTupleClassLaw P.1 B lam T := by
    unfold busemannTupleClassLaw busemannTupleTimeLaw
    exact Measure.map_map hclass htime
  rw [hlaw]

/-- The class-map pushforward of the `KE57` factorization used in the law
identification following `mc780`. The map acts on the joint Busemann tuple
and leaves the single future Green field fixed. -/
theorem busemann_tuple_class_cut_product_law_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) (lam : Fin n → ℝ) (T : ℝ) :
    busemannTupleClassCutLaw P.1 Z B lam T =
      (busemannTupleClassLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T) := by
  exact busemann_tuple_class_cut_product_law_provider_of_deps
    (busemann_tuple_cut_product_law_provider) ι P W hW hrecall Z hZ B hB n lam T

end KPZErgodicity

end
