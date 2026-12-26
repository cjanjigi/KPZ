module

public import GreensCDRP.GreensFunction.Reading.Models
public import GreensCDRP.GreensFunction.Reading.ModelEquivalence

/-! # Further realizations of space-time white noise

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). Here ℕ includes zero, (s,y) starts a path, (t,x) ends it, and β is real.

These consequences of the KPZ construction realize the standing assumptions used with the
Green field. All products use the Borel law for the lattice and its completion for the flows.

| Source | Lean |
| --- | --- |
| KPZ sec:notation | exists_independent_brownian_paths |
| KPZ sec:prob-space, app:RDS | exists_canonical_time_shifts to exists_completed_shift_model |
| KPZ app:stscc | exists_product_lattice_shifts |
| KPZ sec:setting | exists_product_initial_setting, exists_completed_initial_model |
| Horizon thm:Busedrift | exists_product_horizon_inputs, exists_completed_horizon_inputs |
| G9, S7 and S9 | exists_shared_completed_models |

The pure noise factor has ergodic positive time shifts. On the product, mixing concerns
the noise σ-field. The independent Brownian coordinates stay fixed under these shifts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Measure
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading

/-- KPZ `sec:notation`, G9. A probability law supports countably many independent
two-sided standard Brownian coordinate paths. -/
theorem exists_independent_brownian_paths :
    ∃ Q : Measure BrownianCoordinates,
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      ∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q :=
  Transfer.exists_independent_brownian_paths

/-- Realization of KPZ `sec:prob-space` and `app:RDS` from `sec:WNsetting`.
On the completed dual the two time actions agree, mix and are ergodic at every positive time. -/
theorem exists_canonical_time_shifts
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ) (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hW : IsCanonicalWhiteNoise μ.val W)
    (hrecall : ∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    OnCompletion μ.val fun [m : MeasurableSpace TestDual] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
    ∃ (M : HeatModel TestDual) (B : NoiseBase P),
      RealizesTimeShifts m W (fun u ω => G (.shift u 0) ω) M B ∧
      B.slab ⊥ ⊤ = fullNoiseSigma P W ∧
      ∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P :=
  Transfer.exists_canonical_time_shifts ι U R μ W G hW hrecall hG

/-- Realization of KPZ `sec:prob-space` and `app:RDS` on a completed product.
For any Polish probability factor the action fixes that factor and mixes on the noise field. -/
theorem exists_product_time_shifts
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ) (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hW : IsCanonicalWhiteNoise μ.val W)
    (hrecall : ∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × Ξ)] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses P (productNoise W) U
      (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl Ξ)) ∧
    ∃ (M : HeatModel (TestDual × Ξ)) (B : NoiseBase P),
      RealizesTimeShifts (fullNoiseSigma P (productNoise W)) (productNoise W)
        (fun u => productAction G (.shift u 0)) M B :=
  Transfer.exists_product_time_shifts ι U R μ W G hW hrecall hG Q

/-- Realization of KPZ `sec:prob-space` and `app:RDS` from `sec:WNsetting`.
One completed dual supports the heat equation and the ergodic noise base. -/
theorem exists_completed_shift_model :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ)
      (G : Symmetry → TestDual ≃L[ℝ] TestDual),
      IsCanonicalWhiteNoise μ.val W ∧
      (∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      OnCompletion μ.val fun [m : MeasurableSpace TestDual] P =>
      IsProbabilityMeasure P ∧ P.IsComplete ∧
      SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
      ∃ (M : HeatModel TestDual) (B : NoiseBase P),
        RealizesTimeShifts m W (fun u ω => G (.shift u 0) ω) M B ∧
        B.slab ⊥ ⊤ = fullNoiseSigma P W ∧
        ∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P :=
  Transfer.exists_completed_shift_model

/-- Realization of KPZ `app:stscc`, G9 Q4. Any list of plane vectors gives a lattice
action preserving the Borel product law on generators and fixing the extra coordinate. -/
theorem exists_product_lattice_shifts
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (d : ℕ) (v : Fin d → Plane) :
    ∃ T : LatticeAction d (TestDual × Ξ),
      (∀ (k : Fin d → ℤ) (ω : TestDual × Ξ),
        T.shift k ω =
          (G (.shift (∑ i : Fin d, (k i : ℝ) * (v i).1)
            (∑ i : Fin d, (k i : ℝ) * (v i).2)) ω.1, ω.2)) ∧
      PreservesGenerators (μ.val.prod Q) T :=
  Transfer.exists_product_lattice_shifts ι U R μ G hG Q d v

/-- Realization of KPZ `sec:prob-space`, G9. On the completed product, the first
Brownian path (coordinate zero) is independent of the noise that drives the Green field.
Only the marginal Brownian laws of the coordinates are required. -/
theorem exists_product_initial_setting
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : planeL2 → TestDual → ℝ) (hW : IsCanonicalWhiteNoise μ.val W)
    (Q : Measure BrownianCoordinates) [IsProbabilityMeasure Q]
    (hBrownian : ∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) :
    OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∃ S : InitialSetting P,
      S.W = productNoise W ∧ S.B = (fun ω => ω.2 0) ∧
      ∃ Z : GreenField (TestDual × BrownianCoordinates), IsNormalizedGreenField P S.W Z :=
  Transfer.exists_product_initial_setting ι μ W hW Q hBrownian

/-- Realization of KPZ `sec:prob-space` from `sec:WNsetting`, G9. A single choice of law
and independent coordinates gives both the Brownian initial data and the Green field. -/
theorem exists_completed_initial_model :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ)
      (Q : Measure BrownianCoordinates), IsCanonicalWhiteNoise μ.val W ∧ IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) ∧
      OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
      IsProbabilityMeasure P ∧ P.IsComplete ∧
      ∃ S : InitialSetting P,
        S.W = productNoise W ∧ S.B = (fun ω => ω.2 0) ∧
        ∃ Z : GreenField (TestDual × BrownianCoordinates), IsNormalizedGreenField P S.W Z :=
  Transfer.exists_completed_initial_model

/-- Inputs for the KPZ horizon, `thm:Busedrift`, from KPZ `sec:prob-space` (G9).
For each ordered drift vector and extra drift, the pinned paths and driver are jointly
independent of the first coordinate. Independence within the triple is as displayed. -/
theorem exists_product_horizon_inputs
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (Q : Measure BrownianCoordinates) [IsProbabilityMeasure Q]
    (hInd : iIndepFun (fun n (b : BrownianCoordinates) => b n) Q)
    (hBrownian : ∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) :
    OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
      ∃ (B : TestDual × BrownianCoordinates → PinnedPath)
        (Y : TestDual × BrownianCoordinates → Fin n → PinnedPath)
        (D : TestDual × BrownianCoordinates → ZeroSlopeDriver),
        HasHorizonInputLaw P (fun ω => ω.1) lam a B Y D :=
  Transfer.exists_product_horizon_inputs ι μ Q hInd hBrownian

/-- Inputs for the KPZ horizon, `thm:Busedrift`, from KPZ `sec:WNsetting` (G9).
A single completed product works for all finite ordered drift lists and extra drifts. -/
theorem exists_completed_horizon_inputs :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (Q : Measure BrownianCoordinates),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) ∧
      OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
      IsProbabilityMeasure P ∧ P.IsComplete ∧
      ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
        ∃ (B : TestDual × BrownianCoordinates → PinnedPath)
          (Y : TestDual × BrownianCoordinates → Fin n → PinnedPath)
          (D : TestDual × BrownianCoordinates → ZeroSlopeDriver),
          HasHorizonInputLaw P (fun ω => ω.1) lam a B Y D :=
  Transfer.exists_completed_horizon_inputs

/-- Common realization of KPZ S7, S9, `app:stscc`, `app:RDS` and CDRP `sec:setting` (G9).
The dual action drives both shifts. The pure full slab is the ambient σ-field and the product
full slab is the noise σ-field. The product Green field is shared
with the heat model, the initial Brownian path is coordinate zero, and the horizon inputs
are independent of the dual coordinate for every choice of drifts. -/
theorem exists_shared_completed_models :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ)
      (G : Symmetry → TestDual ≃L[ℝ] TestDual) (Q : Measure BrownianCoordinates),
      IsCanonicalWhiteNoise μ.val W ∧
      (∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) ∧
      (∀ (d : ℕ) (v : Fin d → Plane),
        ∃ T : LatticeAction d (TestDual × BrownianCoordinates),
          (∀ (k : Fin d → ℤ) (ω : TestDual × BrownianCoordinates),
            T.shift k ω =
              (G (.shift (∑ i : Fin d, (k i : ℝ) * (v i).1)
                (∑ i : Fin d, (k i : ℝ) * (v i).2)) ω.1, ω.2)) ∧
          PreservesGenerators (μ.val.prod Q) T) ∧
      (OnCompletion μ.val fun [m : MeasurableSpace TestDual] P =>
        ∃ (M : HeatModel TestDual) (B : NoiseBase P),
          RealizesTimeShifts m W (fun u ω => G (.shift u 0) ω) M B ∧
          (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P)) ∧
      OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
        IsProbabilityMeasure P ∧ P.IsComplete ∧
        SatisfiesProbabilitySpaceHypotheses P (productNoise W) U
          (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl BrownianCoordinates)) ∧
        IsWhiteNoise P (productNoise W) ∧
        (∀ s : ℝ, IsNoiseCompatible P (productNoise W) s (noiseFiltration P (productNoise W) s)) ∧
        ∃ (Z : GreenField (TestDual × BrownianCoordinates))
          (M : HeatModel (TestDual × BrownianCoordinates)) (B : NoiseBase P) (S : InitialSetting P),
          IsNormalizedGreenField P (productNoise W) Z ∧
          RealizesTimeShifts (fullNoiseSigma P (productNoise W)) (productNoise W)
            (fun u => productAction G (.shift u 0)) M B ∧
          M.green = Z ∧
          S.W = productNoise W ∧ S.B = (fun ω => ω.2 0) ∧
          ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
            ∃ (B : TestDual × BrownianCoordinates → PinnedPath)
              (Y : TestDual × BrownianCoordinates → Fin n → PinnedPath)
              (D : TestDual × BrownianCoordinates → ZeroSlopeDriver),
              HasHorizonInputLaw P (fun ω => ω.1) lam a B Y D :=
  Transfer.exists_shared_completed_models

end GreensCDRP.GreensFunction.Reading
