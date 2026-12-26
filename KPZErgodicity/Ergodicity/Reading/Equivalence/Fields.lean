module

public import KPZErgodicity.Ergodicity.Reading.Equivalence.Coordinates
public import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
public import GreensCDRP.Frozen.MildSolutions.NoiseFiltrationCompatible
public import GreensCDRP.Frozen.MildSolutions.SuperpositionMildICM

/-! # Identification with the proved statements

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
The formulas below identify events, coordinates and laws by their defining maps.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported
open scoped RealizationTransferSignedCocycle

namespace KPZErgodicity.Reading.Transfer

/-- Introduction, `infBus`. On the canonical space one event gives the limit for every regular
slope. The approved extension uses the static case of `eq:buslim2` with the tail bounds of
`specialW` and a locally upper bounded log profile (KE12, Q1, Q7). -/
theorem static_busemann_limits
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    ∃ E : Set HDual,
      MeasurableSet[completedSigma P.1] E ∧
      completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ regularSlopes (B ω),
          ∀ g ∈ staticInitialDataClass lam,
            IsLineBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ (stationaryDatum g) :=
  KPZErgodicity.static_busemann_limits ι P W hW hrecall Z hZ (field ∘ B) (original_field
    hB)

/-- Introduction, `infBusIC`. For a fixed slope the two signs agree on one full event for all
profiles in the extension from `specialW` and `eq:buslim2` (KE12). -/
theorem static_busemann_limit_fixed_slope
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) (lam : ℝ) :
    ∃ E : Set HDual,
      MeasurableSet[completedSigma P.1] E ∧
      completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam ∈ regularSlopes (B ω),
        ∀ g ∈ staticInitialDataClass lam,
          IsLineBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ (stationaryDatum g) :=
  KPZErgodicity.static_busemann_limit_fixed_slope ι P W hW hrecall Z hZ (field ∘ B)
    (original_field hB) lam

/-- `thm:She1` with erratum KE4. On the completed canonical space of Appendix A, the kernel at
β = 1 gives the unique continuous mild solution for each initial measure in ICM and starting
time s. The heat kernel in `eq:genmild` uses elapsed time t − s. -/
theorem exists_green_mild_solution
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : planeTests → HDual → ℝ)
    (hW : IsWhiteNoise μ.val W) :
    ∃ Z : NormalizedGreenField HDual,
      IsNormalizedGreenField (Ω := NullMeasurableSpace HDual μ.val) (completedMeasure μ.val) W Z ∧
      (∀ ω, Continuous (sheGreen (Z ω) 1)) ∧
      (∀ (s t : ℝ) (hst : s < t),
        Measurable[noiseFiltration (Ω := NullMeasurableSpace HDual μ.val) (completedMeasure μ.val)
          W s t hst.le]
          (fun ω => greenSlab (Z ω) s t hst)) ∧
      ∀ f : Measure ℝ, f ∈ icm → ∀ s : ℝ,
        ∃ U : ℝ → ℝ → HDual → ℝ,
          IsPhysicalMildSolution (Ω := NullMeasurableSpace HDual μ.val) (completedMeasure μ.val)
            W f s U ∧
          (∀ᵐ ω ∂(completedMeasure μ.val), HasContinuousPathOn (Set.Ioi s) U ω) ∧
          (∀ᵐ ω ∂(completedMeasure μ.val), ∀ (t : ℝ) (hst : s < t) (y : ℝ),
            IsPhysicalSuperposition (Z ω) f s t y hst (U t y ω)) ∧
          ∀ V : ℝ → ℝ → HDual → ℝ,
            IsPhysicalMildSolution (Ω := NullMeasurableSpace HDual μ.val) (completedMeasure μ.val)
              W f s V →
            (∀ᵐ ω ∂(completedMeasure μ.val), HasContinuousPathOn (Set.Ioi s) V ω) →
            IsIndistinguishableOn (Ω := NullMeasurableSpace HDual μ.val) (completedMeasure μ.val)
              (Set.Ioi s) U V := by
  -- Keep the completed canonical field and the same continuous version from the frozen export.
  obtain ⟨Z, hZ, hc, hslab, hsol⟩ := KPZErgodicity.exists_green_physical_solution ι μ W hW
  refine ⟨Z, hZ, hc, hslab, ?_⟩
  intro f hf s
  obtain ⟨hint, U, hU, hpath, hsup, hu⟩ := hsol f hf s
  -- Both solutions use the same integrable heat term in eq:genmild.
  exact ⟨U, ⟨hint, hU⟩, hpath, hsup, fun V hV => hu V hV.2⟩

/-- Normalized field of `thm:She1`. Each admissible realization supports a field driven by
its own noise, as in `RealizationTransfer.exists_green`. -/
theorem exists_green_field {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) :
    ∃ Z, IsNormalizedGreenField A.probability A.noise Z :=
  KPZErgodicity.RealizationTransfer.exists_green (realization A)

/-- The integral in `NEind:m9` is positive and equals the real superposition whenever the
normalized kernel is positive and the extended integral is finite. -/
private theorem physical_superposition_of_finite (z : NormalizedGreenFunction)
    (f : Measure ℝ) (hf : f ≠ 0) (s t y : ℝ) (hst : s < t)
    (hp : ∀ x : ℝ, 0 < normalizedGreen z 1 s x t y hst.le)
    (hfin : superposition z 1 s t y hst f < ⊤) :
    IsPhysicalSuperposition z f s t y hst (superposition z 1 s t y hst f).toReal := by
  -- Restrict the continuous slab to the terminal point y and restore the positive heat factor.
  have hc : Continuous (fun x => greenSlab z s t hst (x, y)) :=
    (greenSlab z s t hst).continuous.comp (continuous_id.prodMk continuous_const)
  have hheat : ∀ x : ℝ, 0 < heat (t - s) (y - x) := by
    intro x
    have ht := sub_pos.mpr hst
    rw [heat, Set.indicator_of_mem (Set.mem_Ioi.mpr ht), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht)))
      (Real.exp_pos _)
  have hpos : ∀ x, 0 < greenSlab z s t hst (x, y) :=
    fun x => mul_pos (hheat x) (hp x)
  -- A nonzero measure charges the support of the whole spatial kernel.
  have hpositive : 0 < superposition z 1 s t y hst f := by
    change 0 < ∫⁻ x, ENNReal.ofReal (greenSlab z s t hst (x, y)) ∂f
    rw [lintegral_pos_iff_support hc.measurable.ennreal_ofReal]
    have hsupp : Function.support (fun x => ENNReal.ofReal (greenSlab z s t hst (x, y))) =
        Set.univ := Set.eq_univ_of_forall fun x =>
      Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (hpos x)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr hf
  -- Nonnegativity and finiteness identify the Bochner and extended integrals.
  have hn := ae_of_all f fun x => (hpos x).le
  have hm := hc.measurable.aestronglyMeasurable (μ := f)
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr hfin⟩, hpositive, hfin,
    (integral_eq_lintegral_of_nonneg_ae hn hm).symm, ENNReal.ofReal_toReal hfin.ne⟩

/-- On any admissible realization of `sec:prob-space`, one continuous Green kernel has measurable
slabs and gives the unique continuous mild solution at β = 1 (`thm:She1`, KE4). For each f and s,
the integral in `NEind:m9` identifies the solution simultaneously at all t > s and all y. -/
theorem exists_green_mild_solution_of_realization {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) :
    ∃ Z : NormalizedGreenField Ω,
      IsNormalizedGreenField A.probability A.noise Z ∧
      (∀ ω, Continuous (sheGreen (Z ω) 1)) ∧
      (∀ (s t : ℝ) (hst : s < t),
        Measurable[noiseFiltration A.probability A.noise s t hst.le]
          (fun ω => greenSlab (Z ω) s t hst)) ∧
      ∀ f : Measure ℝ, f ∈ icm → ∀ s : ℝ,
        ∃ U : ℝ → ℝ → Ω → ℝ,
          IsPhysicalMildSolution A.probability A.noise f s U ∧
          (∀ᵐ ω ∂A.probability, HasContinuousPathOn (Set.Ioi s) U ω) ∧
          (∀ᵐ ω ∂A.probability, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
            IsPhysicalSuperposition (Z ω) f s t y hst (U t y ω)) ∧
          ∀ V : ℝ → ℝ → Ω → ℝ,
            IsPhysicalMildSolution A.probability A.noise f s V →
            (∀ᵐ ω ∂A.probability, HasContinuousPathOn (Set.Ioi s) V ω) →
            IsIndistinguishableOn A.probability (Set.Ioi s) U V := by
  -- Use the regular field of the companion paper on the given noise space.
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  have hW : GreensCDRP.IsWhiteNoise A.probability A.noise := A.hypotheses.2.2.2.2.1
  obtain ⟨Z, hZ, _, ⟨_, _, _, _, _, hregular⟩, hslab⟩ :=
    GreensCDRP.exists_regular_normalizedGreenField Ω A.probability A.noise hW
  refine ⟨Z, hZ, fun ω => (sheGreen (Z ω) 1).continuous, ?_, ?_⟩
  · -- At each pair of endpoints, evaluate the measurable slab at β = 1.
    intro s t hst
    let : MeasurableSpace Ω := noiseFiltration A.probability A.noise s t hst.le
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    have heval : Measurable (fun ω => Z ω (⟨(s, p.1, t, p.2), hst.le⟩, 1)) :=
      (hslab s t hst).comp (measurable_id.prodMk (measurable_const (a := (1, p.2, p.1))))
    exact measurable_const.mul heval
  · -- For each f and s the noise filtration supports the companion mild equation.
    intro f hf s
    have hG := GreensCDRP.isNoiseCompatible_noiseFiltration Ω A.probability A.noise hW s
    obtain ⟨hint, hfinite, hsolution⟩ :=
      GreensCDRP.superposition_isMildSolution_of_mem_icm Ω A.probability A.noise hW Z hZ s 1
        (noiseFiltration A.probability A.noise s) hG f hf
    -- The companion characterizes the field only on the open strip t > s.
    let U : ℝ → ℝ → Ω → ℝ := fun t y ω =>
      if hst : s < t then (superposition (Z ω) 1 s t y hst f).toReal else 0
    have hU : ∀ (t : ℝ) (hst : s < t) (y : ℝ) (ω : Ω),
        U t y ω = (superposition (Z ω) 1 s t y hst f).toReal :=
      fun _ hst _ _ => dite_eq_left hst
    obtain ⟨hmild, hpath, hunique⟩ := hsolution U hU
    refine ⟨U, ⟨hint, hmild⟩, hpath, ?_, ?_⟩
    · -- Intersect simultaneous positivity with finiteness for this f and s.
      filter_upwards [hregular, hfinite] with ω hreg hfin
      have hp := hreg.2.2.2
      intro t hst y
      rw [hU t hst y ω]
      exact physical_superposition_of_finite (Z ω) f hf.1 s t y hst
        (fun x => hp s x t y 1 hst.le) (hfin t hst y)
    · -- Continuous competitors agree simultaneously on the whole strip.
      intro V hV hcont
      filter_upwards [(hunique V hV.2).2 hcont] with ω heq
      exact fun t hst y => (heq t hst y).symm

/-- `main:Bus`. On a complete realization and for a prescribed countable dense set, one signed
family is a measurable Green factor with Brownian marginals and simultaneous path identities
(KE7). -/
theorem exists_signed_busemann_process {Ω : Type*} [MeasurableSpace Ω] (D : Set ℝ) (hcount :
    D.Countable) (hdense : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle,
      IsReconstructedBusemann D P W Z B ∧
      (∀ T : ℝ, pastBusemann B T ≤ pastNoise P W T ∧
        Indep (pastBusemann B T) (futureNoise P W T) P) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂P,
        lam ∈ regularSlopes (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign), HasBrownianMarginal P B t lam sig) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) :=
  by
    -- Read both signs on the common event furnished by the construction.
    obtain ⟨B, ⟨⟨hm, hn, ⟨F, hf, he⟩⟩, hr⟩, hp, hd, hb, E, hE, hP, hpath⟩ :=
      KPZErgodicity.RealizationTransfer.exists_busemann_process D hcount hdense P W hW Z
        hZ
    refine ⟨readField ∘ B, ⟨⟨readField_measurable.comp hm, readField_measurable.comp hn,
      ⟨readField ∘ F, readField_measurable.comp hf, fun ω => congrArg readField (he ω)⟩⟩,
      read_reconstruction hr⟩, ?_, hd, fun t l s => hb t l (Transfer.sign.symm s),
      E, hE, hP, fun ω hω => read_properties (hpath ω hω)⟩
    -- Independence is a statement on the same past field.
    intro T
    rw [past_field]
    exact hp T

/-- `thm:bcov`. For each fixed transformation the covariance identities hold on a full event.
Reflection interchanges the signs (KE8). -/
theorem busemann_covariance {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) (B : Ω →
    SignedCocycle)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z)
    (hB : ∃ D, Reconstructs D A.probability Z B) :
    (∀ r z : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShift r z (B (A.action (.shift (-r) (-z)) ω)) = B ω) ∧
    (∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleReflection (B (A.action .spaceReflection ω)) = B ω) ∧
    ∀ r c : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShear r c (B (A.action (.shear r c) ω)) = B ω :=
  by
    -- Apply the covariance identities on their separate events.
    obtain ⟨hs, hr, hc⟩ := KPZErgodicity.RealizationTransfer.busemann_covariance
      (realization A) (field ∘ B) Z hZ (exists_reconstruction hB)
    refine ⟨?_, ?_, ?_⟩
    · intro r y
      obtain ⟨E, hm, hp, h⟩ := hs r y
      refine ⟨E, hm, hp, ?_⟩
      intro ω hω
      funext l s
      cases s
      · exact congrFun (congrFun (h ω hω) l) .minus
      · exact congrFun (congrFun (h ω hω) l) .plus
    · obtain ⟨E, hm, hp, h⟩ := hr
      refine ⟨E, hm, hp, ?_⟩
      intro ω hω
      funext l s
      -- Reflection reverses the order at each slope.
      cases s
      · exact congrFun (congrFun (h ω hω) l) .minus
      · exact congrFun (congrFun (h ω hω) l) .plus
    · intro r c
      obtain ⟨E, hm, hp, h⟩ := hc r c
      refine ⟨E, hm, hp, ?_⟩
      intro ω hω
      funext l s
      cases s
      · exact congrFun (congrFun (h ω hω) l) .minus
      · exact congrFun (congrFun (h ω hω) l) .plus

/-- Theorem 3.3 (`L-char`). On one event, distinct endpoints detect every exceptional slope.
Spatial increments are strictly ordered at distinct slopes. -/
theorem busemann_strict_edges
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    ∃ E : Set HDual,
      MeasurableSet[completedSigma P.1] E ∧
      completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ lam ∈ exceptionalSlopes (B ω), ∀ t x y : ℝ, x ≠ y →
        B ω lam .minus ((t,x),(t,y)) ≠ B ω lam .plus ((t,x),(t,y))) ∧
      ∀ t x y kappa mu : ℝ, x < y → kappa < mu →
        B ω kappa .plus ((t,x),(t,y)) < B ω mu .minus ((t,x),(t,y)) :=
  KPZErgodicity.busemann_strict_edges ι P W hW hrecall Z hZ (field ∘ B) (original_field
    hB)

/-- Corollary 3.4 (`L-char2`). On one event, any nonzero spatial endpoint detects the entire
exceptional set by comparing the two signs. -/
theorem exceptional_slopes_detection
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    ∃ E : Set HDual,
      MeasurableSet[completedSigma P.1] E ∧
      completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ a : {a : ℝ // a ≠ 0},
        exceptionalSlopes (B ω) = exceptionalProfileSlopes (B ω) ∧
        exceptionalProfileSlopes (B ω) = exceptionalEdgeSlopes (B ω) a :=
  KPZErgodicity.exceptional_slopes_detection ι P W hW hrecall Z hZ (field ∘ B)
    (original_field hB)

/-- `th:La`. On the canonical space the exceptional set transforms covariantly and misses each
fixed slope almost surely. The last disjunction gives the outer measures in `th:La:e`. -/
theorem exceptional_slopes_properties
    (ι : Inclusion) (U : PlaneActions)
    (R : TestActions ι U) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    (∀ t x c : ℝ, ∃ E : Set HDual,
      MeasurableSet[completedSigma P.1] E ∧
      completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        exceptionalSlopes (B ω) =
          exceptionalSlopes (B (dualSymmetry R (.shift t x) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => lam - c) ''
          exceptionalSlopes (B (dualSymmetry R (.shear t c) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => -lam) ''
          exceptionalSlopes (B (dualSymmetry R .spaceReflection ω))) ∧
    (∀ lam : ℝ,
      MeasurableSet[completedSigma P.1] (exceptionalSlopeEvent B lam) ∧
      completedMeasure P.1 (exceptionalSlopeEvent B lam) = 0) ∧
    (completedMeasure P.1 (exceptionalEmptyEvent B) = 1 ∨
      completedMeasure P.1 (exceptionalCountableDenseEvent B) = 1) :=
  KPZErgodicity.exceptional_slopes_properties ι (actions U) (testActions R) P W hW
    hrecall Z hZ (field ∘ B) (original_field hB)

/-- Companion to the outer-measure statement, from the proof of `th:La:e`. On the completed
canonical space the exceptional set is almost surely empty or almost surely countable and dense.
The proof of `exceptional_slopes_properties` establishes these alternatives before taking
outer measures. -/
theorem exceptional_slopes_ae_dichotomy
    (ι : Inclusion) (U : PlaneActions)
    (R : TestActions ι U) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    (∀ᵐ ω ∂completedMeasure P.1, ω ∈ exceptionalEmptyEvent B) ∨
    (∀ᵐ ω ∂completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent B) :=
  KPZErgodicity.exceptional_slopes_ae_dichotomy ι (actions U) (testActions R) P W hW hrecall Z hZ
    (field ∘ B) (original_field hB)

/-- `thm:Z-cont`. On one event the normalized log kernel has sublinear error on every expanding
box, with the diagonal convention included. -/
theorem green_shape_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : GreenPositive (Z ω), ∀ C : ℝ, 0 < C →
      Tendsto (greenExpandingBoxError ⟨Z ω, hz⟩ C) atTop (𝓝 0) :=
  KPZErgodicity.green_shape P W hW Z hZ

/-- `cor:StHom`. At each positive time the coupled Hopf–Cole heights converge uniformly on compact
spatial sets, simultaneously for all bounded uniformly continuous potentials. -/
theorem homogenization_locally_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)),
      ∃ heightLaw : Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ ε : Set.Ioi (0 : ℝ),
          IsHeightEvolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (heightLaw ε)) ∧
        ∀ K : Set ℝ, IsCompact K →
          Tendsto (homogenizationCompactError U t heightLaw K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) :=
  KPZErgodicity.stochastic_homogenization P W hW Z hZ

/-- Strengthening of `cor:StHom` from `thm:Z-cont` (2026-12-25). One family of solutions gives
convergence on spatial compacts uniformly over uniformly equicontinuous potentials and over all
positive times up to any finite horizon. -/
theorem homogenization_uniform_over_equicontinuous_families
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      ∃ heightLaw : HomogenizationPotential →
          Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ (U : HomogenizationPotential) (t ε : Set.Ioi (0 : ℝ)),
          IsHeightEvolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (heightLaw U t ε)) ∧
        ∀ A : Set HomogenizationPotential,
          UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)) →
          ∀ T : ℝ, 0 < T → ∀ K : Set ℝ, IsCompact K →
            Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
              ⨆ U : A, ⨆ t : Set.Ioi (0 : ℝ), ⨆ _ : t.1 ≤ T,
                homogenizationCompactError U.1 t (heightLaw U.1 t) K ε)
              (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) :=
  KPZErgodicity.stochastic_homogenization_uniform_family P W hW Z hZ

end KPZErgodicity.Reading.Transfer

end

end
