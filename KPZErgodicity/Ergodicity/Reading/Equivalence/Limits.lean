module

public import KPZErgodicity.Ergodicity.Reading.Equivalence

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

/-- `thm:b-shape`. For a fixed slope the cocycle has sublinear error on each expanding box. -/
theorem busemann_shape
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂completedMeasure P.1,
      ∃ heq : lam ∈ regularSlopes (B ω), ∀ C : ℝ, 0 < C →
        Tendsto (cocycleExpandingBoxError
          (unsignedBusemann (B ω) ⟨lam, heq⟩) lam C) atTop (𝓝 0) :=
  KPZErgodicity.busemann_shape ι P W hW hrecall Z hZ (field ∘ B) (original_field hB) lam

/-- `bus:exp'`. One event controls both signs at every slope and time as the spatial endpoint
escapes. -/
theorem busemann_anchored_spatial_growth
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    ∀ᵐ ω ∂completedMeasure P.1,
      ∀ (t lam : ℝ) (sig : BusemannSign),
        Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
          (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) :=
  by
    -- Reindex both branches inside the common almost-sure statement.
    filter_upwards [KPZErgodicity.busemann_anchored_spatial_growth ι P W hW hrecall Z hZ
      (field ∘ B) (original_field hB)] with ω hω
    intro t l s
    cases s
    · exact hω t l .minus
    · exact hω t l .plus

/-- `rem:corrector`. For fixed momentum p the common branch at slope −p gives a Hopf–Cole
corrector whose rescaling vanishes locally uniformly. -/
theorem busemann_corrector_limit
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) (p : ℝ) :
    ∀ᵐ ω ∂completedMeasure P.1,
      ∃ heq : -p ∈ regularSlopes (B ω),
        IsHopfColeCorrector (Z ω) p (busemannCorrector (B ω) p heq) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K →
          Tendsto (correctorCompactError (busemannCorrector (B ω) p heq) K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) :=
  KPZErgodicity.busemann_corrector ι P W hW hrecall Z hZ (field ∘ B) (original_field hB) p

/-- Theorem 3.15 (`b cont`). On one full event, for every slope and sign, time exponents in
(0,1/4) and spatial exponents in (0,1/2) give joint local Hölder bounds. -/
theorem busemann_locally_holder
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : hermiteSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (B : HDual → SignedCocycle)
    (hB : IsOriginalNoiseBusemann P.1 W Z B) :
    ∀ᵐ ω ∂completedMeasure P.1,
      ∀ (lam : ℝ) (sig : BusemannSign) (alpha gamma : ℝ),
        0 < alpha → alpha < 1 / 4 → 0 < gamma → gamma < 1 / 2 →
          IsLocallyHolderCocycle (B ω lam sig) alpha gamma :=
  by
    -- Reindex both branches inside the common almost-sure statement.
    filter_upwards [KPZErgodicity.busemann_locally_holder ι P W hW hrecall Z hZ (field ∘
      B) (original_field hB)] with ω hω
    intro l s
    cases s
    · exact hω l .minus
    · exact hω l .plus

/-- `thm:buslim`. One event gives the two flank bounds in a cone and the compact-uniform point
limit off the exceptional set. -/
theorem point_busemann_limits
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
      (∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              IsPointSourceRatio (Z ω) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              IsFlankRecoverySum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
              IsFlankRecoverySum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) ∧
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ regularSlopes (B ω),
          IsPointBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ :=
  KPZErgodicity.point_busemann_limits ι P W hW hrecall Z hZ (field ∘ B) (original_field
    hB)

/-- `cor:Busp2p`. At any prescribed real slope the point limit holds almost surely. -/
theorem point_busemann_limit_fixed_slope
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
        IsPointBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ :=
  KPZErgodicity.point_busemann_limit_fixed_slope ι P W hW hrecall Z hZ (field ∘ B)
    (original_field hB) lam

/-- Theorem 3.23 (`l2p-buslim`, `eq:buslim2`). One full event covers every slope and every
admissible line datum. It gives two flank bounds and convergence at all regular slopes.
The data include the integrability and shared witnesses of KE12, Q1 and Q7. -/
theorem line_busemann_limits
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
      (∀ (lam : ℝ) (f : InitialDatum), f ∈ initialDataClass lam →
        ∀ C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
          ∃ R : ℝ, R < 0 ∧ ∀ r : nonpositiveTime, r.1 ≤ R →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              IsLineSourceRatio (Z ω) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              IsFlankRecoverySum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
              IsFlankRecoverySum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 3 * upper ∧
              (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio) ∧
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ regularSlopes (B ω),
          ∀ f : InitialDatum, f ∈ initialDataClass lam →
            IsLineBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ f :=
  KPZErgodicity.line_busemann_limits ι P W hW hrecall Z hZ (field ∘ B) (original_field hB)

/-- `cor:Busp2l`. For a fixed slope one event gives convergence for all admissible line data
(KE12). -/
theorem line_busemann_limit_fixed_slope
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
        ∀ f : InitialDatum, f ∈ initialDataClass lam →
          IsLineBusemannLimit (Z ω) (B ω) ⟨lam,hlam⟩ f :=
  KPZErgodicity.line_busemann_limit_fixed_slope ι P W hW hrecall Z hZ (field ∘ B)
    (original_field hB) lam

end KPZErgodicity.Reading.Transfer

end

end
