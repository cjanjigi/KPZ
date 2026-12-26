module

public import GreensCDRP.CanonicalNoise.Identification
public import HermiteSobolev.Space.ProbabilitySpaceModel
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.ForwardHeightClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.ForwardStationaryTotallyErgodic
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HeightClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HeightPathLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.StationaryTotallyErgodic
public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Proofs.RealizationTransfer.HeightStationarityCoreAux

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

/-- Transfer the common tuple event and height path law used in `thm:KPZinv-n.i`. -/
private theorem height_path_law_transport {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (B : Ω → SignedCocycle) (hm : Measurable B)
    (n : ℕ) (lam : Fin n → ℝ)
    (h_pair : ∀ (ι : Inclusion) (P : CanonicalMeasure ι)
        (W₀ : GreensCDRP.SpaceTimeNoise HDual), GreensCDRP.IsWhiteNoise P.1 W₀ →
        (∀ f ω, W₀ (ι.1 f) ω = evaluation f ω) →
        ∀ (Z₀ : GreensCDRP.NormalizedGreenField HDual),
        GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀ →
        ∀ (B₀ : HDual → SignedCocycle), is_original_noise_busemann P.1 W₀ Z₀ B₀ →
      ∃ π : Ω → HDual,
        @MeasurePreserving _ _ _ (completedSigma P.1) π A.probability (completedMeasure P.1) ∧
        B =ᵐ[A.probability] B₀ ∘ π) :
    ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
      let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
      (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
      IsProbabilityMeasure (heightClassLaw H 0) ∧ StationaryTotallyErgodic H ∧
      ∃ (ι : Inclusion) (P : CanonicalMeasure ι),
        letI : MeasurableSpace HDual := completedSigma P.1
        ∃ M₀ : SHEModel HDual,
          is_invariant_height_tuple_initial M₀ (heightClassLaw H 0) ∧
          forwardHeightClassLaw H = heightTuplePathLaw M₀ (heightClassLaw H 0) := by
  -- Choose the reference noise, Green field and Busemann field on one space.
  obtain ⟨ι, _, _, P, W₀, _, hW₀, hrecall, _⟩ := exists_probability_space_model_provider
  let : IsProbabilityMeasure P.1 := P.2.1
  have hW₀' := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W₀).mp hW₀
  obtain ⟨Z₀, hZ₀, _⟩ :=
    GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hW₀'
  obtain ⟨B₀, hB₀⟩ := KPZErgodicity.exists_original_noise_busemann_provider
    ι P W₀ hW₀' hrecall Z₀ hZ₀
  obtain ⟨π, hπ, hBπ⟩ := h_pair ι P W₀ hW₀' hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨hdom₀, _⟩ := original_busemann_tuple_domain_event ι P W₀ hW₀' hrecall Z₀ hZ₀ B₀ hB₀ lam
  obtain ⟨hfull₀, hν₀, hH₀, hshift₀, herg₀, M₀, _, _, _, hinv₀, hforward₀⟩ :=
    KPZErgodicity.busemann_height_tuple_stationary_totally_ergodic_provider
      ι P W₀ hW₀' hrecall Z₀ hZ₀ B₀ hB₀ n lam
  let : MeasurableSpace HDual := completedSigma P.1
  -- Pull back the full joint domain event along the completed projection.
  have hpull : ∀ᵐ ω ∂A.probability, B₀ (π ω) ∈ busemannTupleDomain lam :=
    (ae_map_iff hπ.aemeasurable hdom₀).mp (hπ.map_eq.symm ▸ hfull₀)
  have hfull : ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam := by
    filter_upwards [hBπ, hpull] with ω hω hdom
    change B ω = B₀ (π ω) at hω
    exact hω.symm ▸ hdom
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  have hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam} :=
    MeasurableSet.of_compl (measurableSet_of_null (ae_iff.mp hfull))
  -- Transport the restricted density law, then take its logarithmic image.
  have hQ := density_path_law_eq_of_comp hπ hBπ lam hm hB₀.1 hdom hdom₀
  have hH : heightPathLaw (densityPathLaw A.probability B lam hm hdom) =
      busemannHeightTuplePathLaw P.1 B₀ lam :=
    congrArg heightPathLaw (hQ.trans (canonical_density_path_law_eq P.1 B₀ lam hB₀.1 hdom₀))
  refine ⟨hdom, hfull, ?_⟩
  -- Read out the time-zero law and the forward restriction of this same path law.
  rw [hH]
  exact ⟨hν₀, ⟨hH₀, hshift₀, herg₀⟩, ι, P, M₀, hinv₀, hforward₀⟩

/-- The forward restriction in `Solk-n` preserves the fixed positive-shift properties
of the two-sided law in `thm:KPZinv-n.i`. -/
private theorem forward_height_stationary_totally_ergodic {n : ℕ}
    {H : Measure (ℝ → HeightTuple n)} (hH : StationaryTotallyErgodic H) :
    ForwardStationaryTotallyErgodic (forwardHeightClassLaw H) := by
  -- Restrict each path to nonnegative times and intertwine the corresponding shifts.
  let F : (ℝ → HeightTuple n) → ℝ≥0 → HeightTuple n := fun p t => p t
  have hF : Measurable F := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have hshift (r : ℝ≥0) : Measurable (tupleFutureShift r :
      (ℝ≥0 → HeightTuple n) → ℝ≥0 → HeightTuple n) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  have hcomm (r : ℝ≥0) : Function.Semiconj F (tupleTimeShift (r : ℝ)) (tupleFutureShift r) :=
    fun _ => rfl
  let : IsProbabilityMeasure H := hH.1
  have hmap : MeasurePreserving F H (forwardHeightClassLaw H) := ⟨hF, rfl⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, ?_, ?_⟩
  · intro r
    exact hmap.of_semiconj (hH.2.1 r) (hcomm r) (hshift r)
  · intro r hr
    have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    exact hmap.ergodic_of_ergodic_semiconj (hH.2.2 r hr'.ne') (hshift r) (hcomm r)

set_option linter.unusedVariables false in
/-- Transfer the Busemann height law and its joint forward evolution in `thm:KPZinv-n.i`
using `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE),
`busemann_version_measurable_provider` (KM-PROVE-RT-B-MEAS-WIRE), and
`height_tuple_path_law_eq_provider` (KM-PROVE-RT-HEIGHT-EVOL). -/
theorem busemann_height_tuple_stationary_totally_ergodic_provider_of_deps
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)))
    (h_busemann_version_measurable_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B),
      Measurable B ∧
            @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
              signedCocycleSigma B)
    (h_height_tuple_path_law_eq_provider :
      ∀ {Ω : Type u} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : SHEModel Ω) (M' : SHEModel Ω') {n : ℕ}
          (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν],
      heightTuplePathLaw M ν = heightTuplePathLaw M' ν) {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (heightClassLaw H 0) ∧ IsProbabilityMeasure H ∧
    StationaryTotallyErgodic H ∧
    let M := A.sheModel Z hZ
    let ν := heightClassLaw H 0
    is_invariant_height_tuple_initial M ν ∧
    forwardHeightClassLaw H = heightTuplePathLaw M ν ∧
    ForwardStationaryTotallyErgodic (heightTuplePathLaw M ν) := by
  have hm := (h_busemann_version_measurable_provider A Z hZ B hB).1
  -- The coupling and measurable version give one joint height law for the whole tuple.
  obtain ⟨hdom, hfull, hν, hH, ι, P, M₀, hinv₀, hforward₀⟩ :=
    height_path_law_transport A B hm n lam (by
      intro ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
      let : A.probability.IsComplete := A.hypotheses.2.2.1
      obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae A.probability A.noise
        A.hypotheses.2.2.2.2.1 Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      exact ⟨π, hπ, hpair.mono fun _ h => h.2⟩)
  let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
  let ν := heightClassLaw H 0
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace HDual := completedSigma P.1
  -- Compare the joint forward evolutions with exactly this time-zero law.
  have hcompare := h_height_tuple_path_law_eq_provider (A.sheModel Z hZ) M₀ ν
  have hinv : is_invariant_height_tuple_initial (A.sheModel Z hZ) ν := by
    intro t
    rw [hcompare]
    exact hinv₀ t
  have hforward : forwardHeightClassLaw H = heightTuplePathLaw (A.sheModel Z hZ) ν :=
    hforward₀.trans hcompare.symm
  -- Restriction to forward times transfers stationarity and positive-shift ergodicity.
  have hstat := forward_height_stationary_totally_ergodic hH
  rw [hforward] at hstat
  exact ⟨hm, hdom, hfull, hν, hH.1, hH, hinv, hforward, hstat⟩

set_option linter.unusedVariables false in
/-- The normalized height profiles in `thm:KPZinv-n.i` inherit the joint stationary,
totally ergodic law using `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE) and
`busemann_version_measurable_provider` (KM-PROVE-RT-B-MEAS-WIRE). -/
theorem height_representatives_stationary_totally_ergodic_provider_of_deps
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)))
    (h_busemann_version_measurable_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B),
      Measurable B ∧
            @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
              signedCocycleSigma B)
    {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    (∀ (ω : TupleSample B lam) (t : ℝ) (i : Fin n) (x : ℝ),
      (heightRepresentatives (fun t i => logDensityState (densityTuple B lam ω t i)) t i).1 x =
        B ω.1 (lam i) .minus ((t,0),(t,x))) ∧
    StationaryTotallyErgodic (Measure.map heightRepresentatives H) := by
  have hm := (h_busemann_version_measurable_provider A Z hZ B hB).1
  -- Transport the full tuple law before reading out its normalized representatives.
  obtain ⟨hdom, hfull, _, hH, _⟩ :=
    height_path_law_transport A B hm n lam (by
      intro ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
      let : A.probability.IsComplete := A.hypotheses.2.2.1
      obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae A.probability A.noise
        A.hypotheses.2.2.2.2.1 Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
      exact ⟨π, hπ, hpair.mono fun _ h => h.2⟩)
  refine ⟨hm, hdom, hfull, height_representative_density_readout B lam, ?_⟩
  -- The measurable coordinate readout commutes with each time shift.
  let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
  have hrep : Measurable (heightRepresentatives (n := n)) :=
    Measurable.of_eval fun t => Measurable.of_eval fun i =>
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hshift (r : ℝ) : Measurable (tupleTimeShift r :
      (ℝ → Fin n → HeightProfile) → ℝ → Fin n → HeightProfile) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  have hcomm (r : ℝ) :
      Function.Semiconj (heightRepresentatives (n := n)) (tupleTimeShift r) (tupleTimeShift r) :=
    fun _ => rfl
  let : IsProbabilityMeasure H := hH.1
  have hmap : MeasurePreserving heightRepresentatives H (Measure.map heightRepresentatives H) :=
    ⟨hrep, rfl⟩
  -- Pass the two fixed-shift properties to the representative law.
  refine ⟨(Measure.isProbabilityMeasure_map_iff hrep.aemeasurable).2 inferInstance, ?_, ?_⟩
  · intro r
    exact hmap.of_semiconj (hH.2.1 r) (hcomm r) (hshift r)
  · intro r hr
    exact hmap.ergodic_of_ergodic_semiconj (hH.2.2 r hr) (hshift r) (hcomm r)

end KPZErgodicity.RealizationTransfer.Proofs

end
