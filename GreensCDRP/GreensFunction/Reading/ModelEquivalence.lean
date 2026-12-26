module

public import GreensCDRP.GreensFunction.Reading.Models
public import GreensCDRP.GreensFunction.Reading.NoiseEquivalence
public import PathLaws.Frozen.CanonicalNoise.ExistsIndependentTwoSidedBrownianCoordinates
public import KPZErgodicity.Frozen.CanonicalNoise.ExistsCanonicalErgodicityModels
public import KPZErgodicity.Frozen.CanonicalNoise.ExistsCanonicalProductErgodicityModels
public import KPZErgodicity.Frozen.CanonicalNoise.ExistsCompletedErgodicityModel
public import KPZErgodicity.Frozen.CanonicalNoise.ExistsCanonicalProductLatticeAction
public import KPZInvariance.Frozen.CanonicalNoise.ExistsCanonicalProductInvarianceSetting
public import KPZInvariance.Frozen.CanonicalNoise.ExistsCompletedInvarianceModel
public import KPZHorizon.Frozen.CanonicalNoise.ExistsCanonicalProductHorizonInputs
public import KPZHorizon.Frozen.CanonicalNoise.ExistsCompletedHorizonModel
public import KPZHorizon.Frozen.CanonicalNoise.ExistsCommonCompletedModels

/-! # Realizations on the canonical dual and its product

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). Here ℕ includes zero, (s,y) starts a path, (t,x) ends it, and β is real.

Each proof uses its sealed realization. The structures carry the original shifts and fields.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Measure
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading.Transfer

open KPZErgodicity

/-- KPZ `sec:prob-space`. Keep the topology, law, Green field and time action together. -/
private def heatModel {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    HeatModel Ω :=
  ⟨M.topology, M.polish, M.borel_le, M.probability, M.isProbability, M.complete, M.noise,
   M.whiteNoise, M.green, M.rnField, M.noiseShift, M.shift_zero, M.shift_add, M.shiftContinuous,
   M.shiftPreserving, M.noise_covariance⟩

/-- KPZ `app:RDS`. Keep every slab, including the degenerate ones, and both exhaustion laws. -/
private def noiseBase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : AppendixE.WhiteNoiseBase P) : NoiseBase P :=
  ⟨B.theta, B.theta_zero, B.theta_add, B.measure_preserving, B.slab, B.slab_le,
   B.slab_null, B.slab_mono, B.slab_shift, B.independent, B.noise_exhaustion, B.past_exhaustion⟩

/-- KPZ `app:stscc`. Keep the same measurable bijections for every lattice translation. -/
private def latticeShifts {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T : AppendixB.LatticeAction d Ω) : LatticeAction d Ω :=
  ⟨T.shift, T.shift_zero, T.shift_add⟩

/-- KPZ `sec:prob-space`. Keep the initial path and its independence of all noise tests. -/
private def initialSetting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : KPZInvariance.Setting P) : InitialSetting P :=
  ⟨S.W, S.B, S.white_noise, S.brownian, S.independent⟩

/-- KPZ S9. Each symmetry has the same parameters after both changes of indexing. -/
private theorem decode_encode (q : Symmetry) : decode (encode q) = q := by
  cases q <;> rfl

/-- S9. Reindex the dual maps using the six reading parameters. -/
private theorem dual_eq_of_action {ι : Inclusion} {U : L2Actions} {R : TestActions ι U}
    (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    (q : HermiteSobolev.Symmetry) :
    (G (decode q)).toContinuousLinearMap = HermiteSobolev.dualSymmetry (hermiteTests ι U R) q :=
  (hG (decode q)).trans (dual_eq R q)

/-- S7. The same six isometries on L² in reading coordinates. -/
private def planeIsometries (U : HermiteSobolev.L2Actions) : L2Actions :=
  ⟨fun q => U.val (encode q), fun q f => by cases q <;> exact U.property _ f⟩

/-- S7. Reindex both actions so the inclusion still intertwines them. -/
private def testIsometries {ι : Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) : TestActions ι (planeIsometries U) :=
  ⟨fun q => R.val (encode q), fun q f => R.property (encode q) f⟩

/-- Transfer of PathLaws.exists_independent_two_sided_brownian_coordinates. -/
theorem exists_independent_brownian_paths :
    ∃ Q : Measure BrownianCoordinates,
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      ∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q :=
  PathLaws.exists_independent_two_sided_brownian_coordinates

/-- Transfer of KPZErgodicity.exists_canonical_ergodicity_models. -/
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
      ∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P := by
  -- Apply the canonical realization to the dual action in its original indexing.
  have h := KPZErgodicity.exists_canonical_ergodicity_models ι
      (hermiteActions U) (hermiteTests ι U R) μ W
      (fun q => G (decode q)) hW hrecall (dual_eq_of_action G hG)
  -- The pure factor has the completed noise field as its whole σ-field.
  obtain ⟨hp, hc, hspace, M, B, ht, hl, hn, hs, hb, hslab, hnull, hf, hm, hall, he⟩ := h
  let _m : MeasurableSpace TestDual := completedSigma μ.val
  have hmodel := completed_hypotheses (P := HermiteSobolev.completedMeasure μ.val)
    (W := W) (U := hermiteActions U) (G := fun q => (G (decode q)).toHomeomorph)
    (V := U) (fun q => by cases q <;> rfl) hspace
  simp only [decode_encode] at hmodel
  -- Both translations are the very same shifts. Keep their common slabs and ergodicity.
  exact ⟨hp, hc, hmodel, heatModel M, noiseBase B, ⟨ht, hl, hn, hs, hb, hslab, hnull, hall, hm⟩,
    hf, he⟩

/-- Transfer of KPZErgodicity.exists_canonical_product_ergodicity_models. -/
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
        (fun u => productAction G (.shift u 0)) M B := by
  -- Apply the product realization with the same auxiliary law Q.
  have h := KPZErgodicity.exists_canonical_product_ergodicity_models ι
    (hermiteActions U) (hermiteTests ι U R) μ W
      (fun q => G (decode q)) hW hrecall (dual_eq_of_action G hG) Q
  obtain ⟨hp, hc, hspace, M, B, ht, hl, hn, hs, hb, hslab, hnull, hf, hm⟩ := h
  -- Reindex the product homeomorphisms, leaving the extra coordinate fixed.
  let _m : MeasurableSpace (TestDual × Ξ) := inferInstanceAs
    (MeasurableSpace (NullMeasurableSpace (TestDual × Ξ) (μ.val.prod Q)))
  have hmodel := completed_hypotheses (Ω := TestDual × Ξ)
    (P := (μ.val.prod Q).completion) (W := productNoise W)
    (U := hermiteActions U) (V := U)
    (G := fun q => (G (decode q)).toHomeomorph.prodCongr (Homeomorph.refl Ξ))
    (fun q => by cases q <;> rfl) hspace
  simp only [decode_encode] at hmodel
  -- Mixing uses the augmented noise σ-field on this product.
  exact ⟨hp, hc, hmodel, heatModel M, noiseBase B, ht, hl, hn, hs, hb, hslab, hnull, hf, hm⟩

/-- Transfer of KPZErgodicity.exists_completed_ergodicity_model. -/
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
        ∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P := by
  obtain ⟨ι, U, R, μ, W, G, hw, hr, hG, h⟩ := KPZErgodicity.exists_completed_ergodicity_model
  -- Reindex the L², test and dual actions by the same six parameters.
  refine ⟨ι, planeIsometries U, testIsometries R, μ, W, fun q => G (encode q), hw, hr, ?_, ?_⟩
  · intro q
    -- The dual action uses the inverse test transformation.
    rw [hG]
    cases q <;> rfl
  · -- The pure factor has the completed noise field as its whole σ-field.
    obtain ⟨hp, hc, hspace, M, B, ht, hl, hn, hs, hb, hslab, hnull, hf, hm, hall, he⟩ := h
    let _m : MeasurableSpace TestDual := completedSigma μ.val
    have hmodel := completed_hypotheses (P := HermiteSobolev.completedMeasure μ.val)
      (W := W) (U := U) (G := fun q => (G q).toHomeomorph)
      (V := planeIsometries U) (fun q => rfl) hspace
    -- Both translations are the very same shifts. Keep their common slabs and ergodicity.
    exact ⟨hp, hc, hmodel, heatModel M, noiseBase B, ⟨ht, hl, hn, hs, hb, hslab, hnull, hall, hm⟩,
      hf, he⟩

/-- Transfer of KPZErgodicity.exists_canonical_product_lattice_action. -/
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
      PreservesGenerators (μ.val.prod Q) T := by
  -- Reindex the dual maps before applying the Borel lattice result.
  obtain ⟨T, ht, hp⟩ := KPZErgodicity.exists_canonical_product_lattice_action ι
    (hermiteActions U) (hermiteTests ι U R) μ (fun q => G (decode q)) (dual_eq_of_action G hG) Q d v
  -- Translation parameters and coordinate generators agree definitionally.
  exact ⟨latticeShifts T, ht, hp⟩

/-- Transfer of KPZInvariance.exists_canonical_product_invariance_setting. -/
theorem exists_product_initial_setting
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : planeL2 → TestDual → ℝ) (hW : IsCanonicalWhiteNoise μ.val W)
    (Q : Measure BrownianCoordinates) [IsProbabilityMeasure Q]
    (hBrownian : ∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) :
    OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∃ S : InitialSetting P,
      S.W = productNoise W ∧ S.B = (fun ω => ω.2 0) ∧
      ∃ Z : GreenField (TestDual × BrownianCoordinates), IsNormalizedGreenField P S.W Z := by
  have h := KPZInvariance.exists_canonical_product_invariance_setting ι μ W hW Q hBrownian
  -- Carry the same independent coordinate zero and the field driven by the first factor.
  obtain ⟨hp, hc, S, hw, hb, Z, hz⟩ := h
  let _m : MeasurableSpace (TestDual × BrownianCoordinates) := inferInstanceAs
    (MeasurableSpace (NullMeasurableSpace (TestDual × BrownianCoordinates) (μ.val.prod Q)))
  exact ⟨hp, hc, initialSetting S, hw, hb, Z, hz⟩

/-- Transfer of KPZInvariance.exists_completed_invariance_model. -/
theorem exists_completed_initial_model :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ)
      (Q : Measure BrownianCoordinates), IsCanonicalWhiteNoise μ.val W ∧ IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : BrownianCoordinates) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownian (fun b : BrownianCoordinates => b n) Q) ∧
      OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × BrownianCoordinates)] P =>
      IsProbabilityMeasure P ∧ P.IsComplete ∧
      ∃ S : InitialSetting P,
        S.W = productNoise W ∧ S.B = (fun ω => ω.2 0) ∧
        ∃ Z : GreenField (TestDual × BrownianCoordinates), IsNormalizedGreenField P S.W Z := by
  obtain ⟨ι, μ, W, Q, hW, hQ, hi, hb, h⟩ := KPZInvariance.exists_completed_invariance_model
  refine ⟨ι, μ, W, Q, hW, hQ, hi, hb, ?_⟩
  -- Carry the same independent coordinate zero and the field driven by the first factor.
  obtain ⟨hp, hc, S, hw, hB, Z, hz⟩ := h
  let _m : MeasurableSpace (TestDual × BrownianCoordinates) := inferInstanceAs
    (MeasurableSpace (NullMeasurableSpace (TestDual × BrownianCoordinates) (μ.val.prod Q)))
  exact ⟨hp, hc, initialSetting S, hw, hB, Z, hz⟩

/-- Transfer of KPZHorizon.exists_canonical_product_horizon_inputs. -/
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
  KPZHorizon.exists_canonical_product_horizon_inputs ι μ Q hInd hBrownian

/-- Transfer of KPZHorizon.exists_completed_horizon_model. -/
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
  KPZHorizon.exists_completed_horizon_model

/-- Transfer of KPZHorizon.exists_common_completed_models. -/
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
              HasHorizonInputLaw P (fun ω => ω.1) lam a B Y D := by
  -- Take all witnesses from one application, before choosing a lattice or any drifts.
  obtain ⟨ι, U, R, μ, W, G, Q, hw, hr, hG, hp, hi, hb, hl, hf, hprod⟩ :=
    KPZHorizon.exists_common_completed_models
  -- Reindex only the symmetry parameters. Keep the original dual and Brownian laws.
  refine ⟨ι, planeIsometries U, testIsometries R, μ, W, fun q => G (encode q), Q,
    hw, hr, ?_, hp, hi, hb, ?_, ?_, ?_⟩
  · intro q
    rw [hG]
    cases q <;> rfl
  · -- On the Borel product the lattice shifts act only on the first factor.
    intro d v
    obtain ⟨T, ht, hg⟩ := hl d v
    exact ⟨latticeShifts T, ht, hg⟩
  · -- On the pure completion the noise exhausts the ambient σ-field.
    let _m : MeasurableSpace TestDual := completedSigma μ.val
    obtain ⟨M, B, ht, hpure, hn, hs, htB, hslab, hnull, hall, hm, he⟩ := hf
    exact ⟨heatModel M, noiseBase B, ⟨ht, hpure, hn, hs, htB, hslab, hnull, hall, hm⟩, he⟩
  · -- On the product, transport the action and retain mixing on the noise alone.
    obtain ⟨hprob, hc, hspace, hwhite, hfil, Z, M, B, S, hz, ht, hlaw, hn, hgreen, hs,
      htB, hslab, hnull, hfield, hm, hnoise, hpath, hinputs⟩ := hprod
    let _m : MeasurableSpace (TestDual × BrownianCoordinates) := inferInstanceAs
      (MeasurableSpace (NullMeasurableSpace (TestDual × BrownianCoordinates) (μ.val.prod Q)))
    have hmodel := completed_hypotheses (Ω := TestDual × BrownianCoordinates)
      (P := (μ.val.prod Q).completion) (W := productNoise W)
      (U := U) (V := planeIsometries U)
      (G := fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl BrownianCoordinates))
      (fun _ => rfl) hspace
    -- Use exactly Z, M, B and S from the joint realization, including M.green = Z.
    exact ⟨hprob, hc, hmodel, hwhite, hfil, Z, heatModel M, noiseBase B, initialSetting S,
      hz, ⟨ht, hlaw, hn, hs, htB, hslab, hnull, hfield, hm⟩, hgreen, hnoise, hpath, hinputs⟩

end GreensCDRP.GreensFunction.Reading.Transfer
