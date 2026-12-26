-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SHE.InvariantLaw.SheTupleInvariantLaw
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheBusemannDensityTuple
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import KPZHorizon.Provider.SHE.InvariantLaw.SheInvariantLawUnique

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

open KPZErgodicity

/-- H Theorem 3.3, `thm:SHE_Buse_unique`: the invariant law of a pinned
positive tuple with deterministic static slopes, independent as a whole of
the shared future noise, is the joint exponentiated Busemann law. A measurable
continuous realization of the initial tuple is a conclusion. The reference
law holds for every original-noise representative; its existence is supplied
by the upstream existence theorem, never by an arbitrary-family assumption. -/
-- ERRATUM KH-E1: pin every density at zero and make the entire tuple independent of future noise.
-- ERRATUM KH-E34: evolve g itself and identify its law with the positive Busemann tuple.
theorem she_invariant_law_unique {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PathLaws.Queues.PositiveTemperature)
    (k : ℕ) (_hk : 0 < k) (lam : Fin k → ℝ)
    (g : Ω → Fin k → ℝ → AppendixC.PositiveReal)
    (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k, g ω i ∈ sheStaticInitialDataClass (lam i))
    (hpin : ∀ᵐ ω ∂μ, ∀ i : Fin k, (g ω i 0 : ℝ) = 1)
    (hindep : Indep
      (MeasurableSpace.comap (fun ω x i => (g ω i x : ℝ)) (sheTupleFunctionSigma k))
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ)
    (hstat : she_tuple_invariant_law μ Z β g)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W₀ (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W₀ Z₀ B →
          @IdentDistrib Ω HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
            inferInstance (HermiteSobolev.completedSigma P.1) inferInstance
            G (fun ω => sheBusemannDensityTuple β lam (B ω))
            μ (HermiteSobolev.completedMeasure P.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_invariant_law_unique_provider μ W hW Z hZ β k _hk lam g hg hclass hpin hindep hstat ι P W₀ hW₀ hrecall Z₀ hZ₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
