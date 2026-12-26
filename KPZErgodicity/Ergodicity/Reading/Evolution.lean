module

public import KPZErgodicity.Ergodicity.Reading.StateSpaces

/-! # Shapes, homogenization and ratios

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for the shape and Busemann limit theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- Uniform convergence of line ratios on every endpoint box as the source recedes. -/
def IsLineBusemannLimit (z : NormalizedGreenFunction)
    (b : SignedCocycle) (lam : regularSlopes b) (f : InitialDatum) : Prop :=
  ∀ C eps : ℝ, 0 < C → 0 < eps →
    ∃ R : ℝ, R < 0 ∧ ∀ r : nonpositiveTime, r.1 ≤ R →
      ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
        IsLineSourceRatio z f r q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
        |ratio - Real.exp (unsignedBusemann b lam q)| < eps

/-- The box on scale n for thm:Z-cont, restricted to ordered times. -/
def greenExpandingBox (C : ℝ) (n : ℕ+) : Set ↥timeOrderedQuadruples :=
  {p | p.1 ∈ timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ))}

/-- Logarithmic shape error of the normalized kernel, including the time drift 1/24. -/
noncomputable def greenShapeLogError (z : PositiveGreenFunction)
    (p : ↥timeOrderedQuadruples) : ℝ :=
  Real.log (normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) +
    (p.1.2.2.1 - p.1.1) / 24

/-- Maximum absolute log error divided by the box scale in thm:Z-cont. -/
noncomputable def greenExpandingBoxError (z : PositiveGreenFunction)
    (C : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ p : ↥(greenExpandingBox C n), ENNReal.ofReal |greenShapeLogError z p.1|

/-- Bounded uniformly continuous homogenization data in cor:StHom. -/
abbrev HomogenizationPotential :=
  {U : C(ℝ, ℝ) // UniformContinuous U ∧ Bornology.IsBounded (Set.range U)}

/-- The measurable initial height for the Hopf–Cole evolution. -/
abbrev BorelHeight := {f : ℝ → ℝ // Measurable f}

/-- The initial potential at microscopic scale ε. -/
noncomputable def scaledPotential (U : HomogenizationPotential)
    (ε : Set.Ioi (0 : ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => ε.1⁻¹ * U.1 (ε.1 * x), by fun_prop⟩

/-- The negative rescaled potential in cor:StHom. -/
noncomputable def homogenizationInitialHeight (U : HomogenizationPotential)
    (ε : Set.Ioi (0 : ℝ)) : BorelHeight :=
  ⟨fun x => -scaledPotential U ε x, (scaledPotential U ε).continuous.neg.measurable⟩

/-- The limiting variational formula with linear term t/24. -/
noncomputable def hopfLaxReadout (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  t.1 / 24 + ⨅ z : ℝ, (x - z) ^ 2 / (2 * t.1) + U.1 z

/-- Supremum of the rescaled height error on the compact spatial set K. -/
noncomputable def homogenizationCompactError (U : HomogenizationPotential)
    (t : Set.Ioi (0 : ℝ)) (height : Set.Ioi (0 : ℝ) → ℝ → ℝ)
    (K : Set ℝ) (ε : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal |ε.1 * height ε (ε.1⁻¹ * x.1) + hopfLaxReadout U t x.1|

/-- The expanding space-time box for a cocycle with two endpoints. -/
def cocycleExpandingBox (C : ℝ) (n : ℕ+) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {q | |q.1.1| ≤ C * (n : ℝ) ∧ |q.1.2| ≤ C * (n : ℝ) ∧
    |q.2.1| ≤ C * (n : ℝ) ∧ |q.2.2| ≤ C * (n : ℝ)}

/-- Deterministic time coefficient of the affine Busemann shape. -/
noncomputable def cocycleTimeSlope (lam : ℝ) : ℝ := lam ^ 2 / 2 - 1 / 24

/-- Cocycle increment minus the affine space-time shape. -/
noncomputable def cocycleShapeError (b : ContinuousCocycle) (lam : ℝ)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  b q - cocycleTimeSlope lam * (q.2.1 - q.1.1) - lam * (q.2.2 - q.1.2)

/-- Maximum absolute shape error divided by the box scale. -/
noncomputable def cocycleExpandingBoxError (b : ContinuousCocycle)
    (lam C : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ q : ↥(cocycleExpandingBox C n), ENNReal.ofReal |cocycleShapeError b lam q.1|

/-- Spatial error relative to the anchor (0,0), divided by the distance from zero. -/
noncomputable def busemannAnchoredSpatialGrowthError (b : ContinuousCocycle)
    (lam t : ℝ) (x : {x : ℝ // x ≠ 0}) : ℝ≥0∞ :=
  ENNReal.ofReal (|x.1|⁻¹ * |b ((0,0),(t,x.1)) - lam * x.1|)

/-- The exponential tilt of the corrector solves the physical SHE at each earlier time. -/
def IsHopfColeCorrector (z : NormalizedGreenFunction)
    (p : ℝ) (v : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ (s t y : ℝ) (hst : s < t),
    IsSolutionValue z 1 s t y hst
      (fun x => Real.exp (-v (s,x) - p * x + cocycleTimeSlope p * s))
      (Real.exp (-v (t,y) - p * y + cocycleTimeSlope p * t))

/-- The corrector constructed from the common branch at slope −p. -/
noncomputable def busemannCorrector (b : SignedCocycle) (p : ℝ)
    (heq : -p ∈ regularSlopes b) : C(ℝ × ℝ, ℝ) :=
  ⟨fun q => -unsignedBusemann b ⟨-p, heq⟩ ((0,0),q) - p * q.2 +
    cocycleTimeSlope p * q.1, by fun_prop⟩

/-- Uniform error of the rescaled corrector on K. -/
noncomputable def correctorCompactError (v : C(ℝ × ℝ, ℝ))
    (K : Set (ℝ × ℝ)) (ε : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ q : K, ENNReal.ofReal |ε.1 * v (q.1.1 / ε.1, q.1.2 / ε.1)|

/-- Space-time endpoints with the earlier time strictly below the later one. -/
abbrev RecoveryEndpoint := ↥strictTimeOrderedQuadruples

/-- The bounded recovery domain with time gap at least τ. -/
def recoveryEndpointCompact (C tau : ℝ) : Set RecoveryEndpoint :=
  {q | |q.1.1| ≤ C ∧ |q.1.2.1| ≤ C ∧ |q.1.2.2.1| ≤ C ∧
    |q.1.2.2.2| ≤ C ∧ tau ≤ q.1.2.2.1 - q.1.1}

/-- A finite truncation radius or the whole half-line. -/
abbrev RecoveryCutoff := WithTop ℝ≥0

/-- Green recovery on the right, including convergence of the integral. -/
def IsRightRecoveryIntegral (z : NormalizedGreenFunction)
    (b : ContinuousCocycle) (M : RecoveryCutoff) (q : RecoveryEndpoint)
    (value : ℝ) : Prop :=
  let g := signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2
  match M with
  | none => IntegrableOn g (Set.Ici q.1.2.1) ∧ value = ∫ w in Set.Ici q.1.2.1, g w
  | some M => IntervalIntegrable g volume q.1.2.1 (M : ℝ) ∧
      value = ∫ w in q.1.2.1..(M : ℝ), g w

/-- Green recovery on the left, including convergence of the integral. -/
def IsLeftRecoveryIntegral (z : NormalizedGreenFunction)
    (b : ContinuousCocycle) (M : RecoveryCutoff) (q : RecoveryEndpoint)
    (value : ℝ) : Prop :=
  let g := signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2
  match M with
  | none => IntegrableOn g (Set.Iic q.1.2.1) ∧ value = ∫ w in Set.Iic q.1.2.1, g w
  | some M => IntervalIntegrable g volume (-(M : ℝ)) q.1.2.1 ∧
      value = ∫ w in -(M : ℝ)..q.1.2.1, g w

/-- Sum of the two half-line recovery integrals with the indicated signs. -/
def IsFlankRecoverySum (z : NormalizedGreenFunction)
    (rightFlank leftFlank : ContinuousCocycle) (q : RecoveryEndpoint)
    (value : ℝ) : Prop :=
  ∃ right left : ℝ,
    IsRightRecoveryIntegral z rightFlank ⊤ q right ∧
    IsLeftRecoveryIntegral z leftFlank ⊤ q left ∧ value = right + left

/-- The point ratio converges uniformly on bounded endpoints in a narrowing cone. -/
def IsPointBusemannLimit (z : NormalizedGreenFunction)
    (b : SignedCocycle) (lam : regularSlopes b) : Prop :=
  ∀ C eps : ℝ, 0 < C → 0 < eps →
    ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
      ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + lam.1| < delta →
        ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
          IsPointSourceRatio z r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
          |ratio - Real.exp (unsignedBusemann b lam q)| < eps

end KPZErgodicity.Reading

end

end
