module

public import GreensCDRP.GreensFunction.Reading.Definitions
public import GreensCDRP.GreensFunction.Reading.Equivalence
public import GreensCDRP.GreensFunction.Reading.NoiseEquivalence

/-! # Green’s function and continuum polymers

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). Here ℕ includes zero, (s,y) starts a path, (t,x) ends it, and β is real.

E bundles the probability law P, white noise W and continuous normalized field Z̃ (written E.Z).
In each almost sure statement, parameters following ω share an event. A PositiveField z with
z.val = E.Z ω records positivity on that event by `thm:rnreg` (iv). The bridge and mixture
clauses are separate exports. They hold together by finite intersection. Corrections E3, E11,
E13 and deviations D3, D8, D10 and D12 follow docs/ERRATA-AND-DEVIATIONS.md, as do L4, L28 and
POL-10.

| Source | Lean |
| --- | --- |
| eq:ICM to eq:CKPZ | initialMeasures_polish_with_zero to heightTopology_eq_inf |
| thm:rnreg | exists_regular_green_ratio, greenFunction_mild_unique |
| prop:cov, cor:stat | shift_covariance to terminal_path_stationary |
| prop:IC to prop:cons | superposition_initial_conditions_ae to height_preserves_slopes_ae |
| Bridges and mixtures | exists_unique_point_polymer_ae to continuous_boundary_expectation_ae |
| thm:strpos | greenFunction_strict_total_positivity_ae |
| prop:stochmon | polymer_stochastic_monotonicity_ae |
| prop:rncont, cor:growth | fixed_holder_moment_le to growth_and_holder_ae |
| sec:setting, KPZ and lem:cov | canonical_white_noise_iff to product_noise_covariances |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading

open Measure

/-- From `lem:ICM`. ICM with zero is Polish for vague and Gaussian tests (L4). -/
theorem initialMeasures_polish_with_zero :
    (∀ ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ},
      ∀ ζ : InitialMeasureWithZero, Integrable ψ.1 ζ.1) ∧
    (∀ ζ : InitialMeasureWithZero, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
    PolishSpace InitialMeasureWithZero :=
  GreensCDRP.icm_topology_polish

/-- Lemma after `eq:CICMm`. Positive initial functions form a Polish space. -/
theorem initialFunctions_polish :
    (∀ f : InitialFunction, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    PolishSpace InitialFunction :=
  GreensCDRP.cicm_topology_polish

/-- Following `eq:CKPZ`. Log densities form a Polish space. -/
theorem heights_polish :
    (∀ f : Height, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)))
        ∧ PolishSpace Height :=
  GreensCDRP.ckpz_topology_polish

/-- Before `cor:KPZ`. Heights converge locally uniformly with all Gaussian integrals. -/
theorem heightTopology_eq_inf :
    (∀ f : Height, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) ∧ heightTopology =
    (TopologicalSpace.induced (fun f : Height => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
      ⨅ a : {a : ℝ // 0 < a}, TopologicalSpace.induced (fun f : Height => ∫ x : ℝ,
        Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) inferInstance) :=
  GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals

/-- §1 after `eq:totpos` and `sec:chaos` before `cor:growth`. On bounded time and β windows
Z̃ and its reciprocal grow more slowly than any positive spatial power. For the proof see
the mesh and Borel–Cantelli argument D3 in docs/ERRATA-AND-DEVIATIONS.md. -/
theorem normalizedGreen_subpolynomial_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ T B ε : ℝ, 0 < T → 0 < B → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
      β ∈ Icc (-B) B → C⁻¹ * (1 + |x| ^ ε + |y| ^ ε)⁻¹ ≤ normalizedGreen (E.Z ω) β s y t x h ∧
      normalizedGreen (E.Z ω) β s y t x h ≤ C * (1 + |x| ^ ε + |y| ^ ε) :=
  Transfer.normalizedGreen_subpolynomial_ae E

/-- `thm:rnreg` (i)–(v). One version is noise measurable, positive and agrees on dyadics.
-/
theorem exists_regular_green_ratio :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : planeL2 → Ω → ℝ), IsWhiteNoise P W → ∃ Z : Ω → GreenRatio,
      IsNormalizedGreenField P W Z ∧ Measurable[⨆ f : planeL2,
      MeasurableSpace.comap (W f) inferInstance] Z ∧
      (∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
      ∃ V U : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
      (∀ s y t x β : ℝ, ![s, y, t, x, β] ∈ dyadicPoints 5 → s < t →
        HasChaosSeriesSum P I β (fun k q => chaosKernel k s y t x q / heatKernel (t - s) (x - y))
          (V s y t x β) ∧
        HasChaosSeriesSum P I β (fun k q => chaosKernel k s y t x q) (U s y t x β)) ∧ ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s < t), ![s, y, t, x, β] ∈ dyadicPoints 5 →
          1 + V s y t x β ω = normalizedGreen (Z ω) β s y t x h.le ∧
          heatKernel (t - s) (y - x) + U s y t x β ω =
            greenFunction (Z ω) β s y t x h) ∧
      (∀ t x y β : ℝ, normalizedGreen (Z ω) β t y t x (le_refl t) = 1) ∧
        (∀ (s y t x : ℝ) (h : s ≤ t), normalizedGreen (Z ω) 0 s y t x h = 1) ∧
      (∀ (s y t x β : ℝ) (h : s ≤ t), 0 < normalizedGreen (Z ω) β s y t x h)) ∧
      ∀ (s t : ℝ) (h : s < t),
      Measurable[MeasurableSpace.prod (noiseFiltration P W s t h.le) (borel (ℝ × ℝ × ℝ))]
      fun q : Ω × ℝ × ℝ × ℝ => normalizedGreen (Z q.1) q.2.1 s q.2.2.2 t q.2.2.1 h.le :=
  GreensCDRP.exists_regular_normalizedGreenField

/-- `thm:rnreg` (vi), approved class in Run 048, A4 (deviations.md).
Fix (s,y) and β ≠ 0. The Green function solves the mild equation for t > s in the jointly
measurable, adapted class with integrands in the Walsh L² domain. Every solution
agrees almost surely with the Green function at each (t,x), so it is a modification. For solutions
with almost surely continuous paths, one event covers all t > s and x (indistinguishability). -/
theorem greenFunction_mild_unique {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ s y β : ℝ, β ≠ 0 →
      (∀ U : ℝ → ℝ → Ω → ℝ,
      (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
      U t x ω = greenFunction (E.Z ω) β s y t x h) →
      IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
        (fun t x _ => heatKernel (t - s) (x - y)) U) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
        (fun t x _ => heatKernel (t - s) (x - y)) U →
      ∀ (t : ℝ) (h : s < t) (x : ℝ),
      U t x =ᵐ[E.P] fun ω => greenFunction (E.Z ω) β s y t x h) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution E.P E.W s (noiseFiltration E.P E.W s) β
        (fun t x _ => heatKernel (t - s) (x - y)) U →
      (∀ᵐ ω ∂E.P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Ioi s ×ˢ univ)) →
      ∀ᵐ ω ∂E.P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
      U t x ω = greenFunction (E.Z ω) β s y t x h) :=
  Transfer.greenFunction_mild_unique E

/-- `prop:cov` (i). For each translation acting on W, both kernels shift together (D12). -/
theorem shift_covariance {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ (u z : ℝ) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
      ActsOnNoise E.P E.W θ (shiftFun u z) →
    ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
      normalizedGreen (E.Z (θ ω)) β (s + u) (y + z) (t + u) (x + z)
        ((add_le_add_iff_right u).mpr h) =
        normalizedGreen (E.Z ω) β s y t x h) ∧
      (∀ (s y t x β : ℝ) (h : s < t),
        greenFunction (E.Z (θ ω)) β (s + u) (y + z) (t + u) (x + z)
        ((add_lt_add_iff_right u).mpr h) =
        greenFunction (E.Z ω) β s y t x h) :=
  Transfer.shift_covariance E

/-- `prop:cov` (ii). For fixed noise reflections both identities hold on one event (D12). -/
theorem reflection_covariance {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ θ₁ θ₂ : Ω → Ω, MeasurePreserving θ₁ E.P E.P → MeasurePreserving θ₂ E.P E.P →
      ActsOnNoise E.P E.W θ₁ timeReflectionFun →
      ActsOnNoise E.P E.W θ₂ spaceReflectionFun →
    ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
      normalizedGreen (E.Z (θ₁ ω)) β (-t) x (-s) y (neg_le_neg h) =
        normalizedGreen (E.Z ω) β s y t x h ∧
      normalizedGreen (E.Z (θ₂ ω)) β s (-y) t (-x) h = normalizedGreen (E.Z ω) β s y t x h) ∧
      (∀ (s y t x β : ℝ) (h : s < t),
        greenFunction (E.Z (θ₁ ω)) β (-t) x (-s) y (neg_lt_neg h) =
          greenFunction (E.Z ω) β s y t x h ∧
        greenFunction (E.Z (θ₂ ω)) β s (-y) t (-x) h =
          greenFunction (E.Z ω) β s y t x h) :=
  Transfer.reflection_covariance E

/-- `prop:cov` (iii). A fixed shear preserves Z̃ and tilts the Green’s function (D12). -/
theorem shear_covariance {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ (r ν : ℝ) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
      ActsOnNoise E.P E.W θ (shearFun r ν) →
    ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
      normalizedGreen (E.Z (θ ω)) β s (y + ν * (s - r)) t (x + ν * (t - r)) h =
        normalizedGreen (E.Z ω) β s y t x h) ∧
      (∀ (s y t x β : ℝ) (h : s < t),
        Real.exp (ν * (x - y) + ν ^ 2 * (t - s) / 2) *
        greenFunction (E.Z (θ ω)) β s (y + ν * (s - r)) t (x + ν * (t - r)) h =
        greenFunction (E.Z ω) β s y t x h) :=
  Transfer.shear_covariance E

/-- `prop:cov` (iv). For l > 0 the scaled field uses temperature parameter β/√l (D12). -/
theorem scaling_covariance {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ (l : ℝ) (θ : Ω → Ω) (hl : 0 < l), MeasurePreserving θ E.P E.P →
      ActsOnNoise E.P E.W θ (dilationFun ⟨l ^ 2, pow_pos hl 2⟩ ⟨l, hl⟩) →
    ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
      normalizedGreen (E.Z (θ ω)) (β / Real.sqrt l) (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
        (mul_le_mul_of_nonneg_left h (sq_nonneg l)) =
        normalizedGreen (E.Z ω) β s y t x h) ∧
      (∀ (s y t x β : ℝ) (h : s < t),
        l * greenFunction (E.Z (θ ω)) (β / Real.sqrt l) (l ^ 2 * s) (l * y) (l ^ 2 * t) (l * x)
        (mul_lt_mul_of_pos_left h (pow_pos hl 2)) =
        greenFunction (E.Z ω) β s y t x h) :=
  Transfer.scaling_covariance E

/-- `prop:cov` (v). Negating W amounts to reversing the sign of β (D12). -/
theorem negation_covariance {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ θ : Ω → Ω, MeasurePreserving θ E.P E.P →
      ActsOnNoise E.P E.W θ negationFun →
    ∀ᵐ ω ∂E.P, (∀ (s y t x β : ℝ) (h : s ≤ t),
      normalizedGreen (E.Z (θ ω)) β s y t x h = normalizedGreen (E.Z ω) (-β) s y t x h) ∧
      (∀ (s y t x β : ℝ) (h : s < t),
        greenFunction (E.Z (θ ω)) β s y t x h = greenFunction (E.Z ω) (-β) s y t x h) :=
  Transfer.negation_covariance E

/-- `cor:stat`. For fixed s < t, shear about s shifts the endpoint by z. -/
theorem terminal_shift_of_shear {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ (s t z : ℝ) (h : s < t) (θ : Ω → Ω), MeasurePreserving θ E.P E.P →
      ActsOnNoise E.P E.W θ (shearFun s (z / (t - s))) → ∀ᵐ ω ∂E.P, ∀ x y β : ℝ,
      normalizedGreen (E.Z (θ ω)) β s y t (x + z) h.le = normalizedGreen (E.Z ω) β s y t x h.le :=
  Transfer.terminal_shift_of_shear E

/-- `cor:stat`. Given all shears about s, the continuous terminal path is stationary. -/
theorem terminal_path_stationary {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ (s y t β : ℝ) (h : s < t) (Θ : ℝ → Ω → Ω),
      (∀ ν : ℝ, MeasurePreserving (Θ ν) E.P E.P) →
      (∀ ν : ℝ, ActsOnNoise E.P E.W (Θ ν) (shearFun s ν)) → IsStationaryPath E.P
      (fun ω => (⟨fun x => normalizedGreen (E.Z ω) β s y t x h.le,
        by unfold normalizedGreen; fun_prop⟩ : C(ℝ, ℝ))) :=
  Transfer.terminal_path_stationary E

/-- `prop:IC` (i)–(vii). The seven data laws hold together, including both traces (D10, T14). -/
theorem superposition_initial_conditions_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      (∀ μ ζ : Measure ℝ, (μ, ζ) ∈ admissiblePairs 4 → ∀ (s t β : ℝ) (h : s < t),
        0 < partition z β s t h μ ζ ∧
        partition z β s t h μ ζ < ∞) ∧
      (∀ μ ζ : Measure ℝ, μ ∈ initialMeasures → ζ ∈ initialMeasures → ∀ (s t β : ℝ) (h : s < t),
        volume.withDensity (fun x => superposition z β s t x h μ) ∈ initialMeasures ∧
        volume.withDensity (fun y => terminalSuperposition z β s t y h ζ) ∈ initialMeasures) ∧
      (∀ (μ ζ : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ],
      μ ≠ 0 → ζ ≠ 0 → ∀ (s t : ℝ) (h : s < t), ENNReal.ofReal (1 / (2 * (t - s))) <
        explosionThreshold μ ζ →
        ∀ β : ℝ, partition z β s t h μ ζ = ∞) ∧
      (∀ μ ζ : Measure ℝ, μ ∈ initialMeasures → ζ ∈ initialMeasures →
      (∀ (s t x β : ℝ) (h : s < t), superposition z β s t x h μ < ∞ ∧
        terminalSuperposition z β s t x h ζ < ∞) ∧
      ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
      ∀ (α γ η : ℝ) (hα : α ∈ Ioo 0 (1 / 4)) (hγ : γ ∈ Ioo 0 (1 / 2)) (hη : η ∈ Ioo 0 1),
        solutionSeminorm (holderOrder hα (by norm_num)) (holderOrder hγ (by norm_num))
          (holderOrder hη le_rfl) (solutionBox T K δ B) (fun p => (forwardMass z μ p).toReal) < ∞ ∧
        solutionSeminorm (holderOrder hα (by norm_num)) (holderOrder hγ (by norm_num))
          (holderOrder hη le_rfl) (solutionBox T K δ B) (fun p => (backwardMass z ζ p).toReal)
            < ∞) ∧
      HasSemigroupLaw z ∧ HasFunctionTrace z ∧ HasMeasureTrace z :=
  Transfer.superposition_initial_conditions_ae E

/-- `thm:jcont`. Both flows are jointly continuous up to s = t, with smoothing for s < t. -/
theorem superposition_continuous_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      (∀ (μ : InitialMeasure) (s t x β : ℝ) (h : s < t),
      0 < superposition z β s t x h μ.1 ∧
      superposition z β s t x h μ.1 < ∞ ∧
      0 < terminalSuperposition z β s t x h μ.1 ∧
      terminalSuperposition z β s t x h μ.1 < ∞) ∧
      (∀ (f : InitialFunction) (s t x β : ℝ) (h : s < t),
      0 < superposition z β s t x h (initialDensity f) ∧
      superposition z β s t x h (initialDensity f) < ∞ ∧
      0 < terminalSuperposition z β s t x h (initialDensity f) ∧
      terminalSuperposition z β s t x h (initialDensity f) < ∞) ∧
      (∃ F G, IsMeasureFlow z F G ∧
        JointlyContinuous initialTopology initialTopology F ∧
        JointlyContinuous initialTopology initialTopology G) ∧
      (∃ F G, IsDensityFlow z F G ∧
        JointlyContinuous initialTopology functionTopology F ∧
        JointlyContinuous initialTopology functionTopology G) ∧
      (∃ F G, IsFunctionFlow z F G ∧
        JointlyContinuous functionTopology functionTopology F ∧
        JointlyContinuous functionTopology functionTopology G) :=
  Transfer.superposition_continuous_ae E

/-- `cor:KPZ`. For all β heights depend continuously on data and times, including s = t. -/
theorem height_continuous_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      (∀ (f : Height) (s t x β : ℝ) (h : s < t),
        0 < superposition z β s t x h (exponentialMeasure f.1 f.2.1.measurable) ∧
        superposition z β s t x h (exponentialMeasure f.1 f.2.1.measurable) < ∞) ∧
      ∃ F, IsHeightFlow z F ∧ JointlyContinuous heightTopology heightTopology F :=
  Transfer.height_continuous_ae E

/-- `prop:cons`. Both height evolutions preserve the two slopes simultaneously. -/
theorem height_preserves_slopes_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ lp lm β : ℝ, ∀ (f : ℝ → ℝ) (hf : f ∈ asymptoticSlopeClass lm lp),
      ∀ (s t : ℝ) (h : s < t), ∃ hforward hbackward,
        forwardHeight z β s t h f hf.1 hforward ∈ asymptoticSlopeClass lm lp ∧
        backwardHeight z β s t h f hf.1 hbackward ∈ asymptoticSlopeClass lm lp :=
  Transfer.height_preserves_slopes_ae E

/-- `prop:polyexist` (i). Every pair at s < t admits a unique bridge by `eq:p2pdef` (T15). -/
theorem exists_unique_point_polymer_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ (s y t x β : ℝ) (h : s < t), ∃! Q : PathLaw s t,
      IsPointPolymer (E.Z ω) β s y t x h Q :=
  Transfer.exists_unique_point_polymer_ae E

/-- `prop:polyexist` (ii). Bridges have the prescribed ends and every Hölder order below ½. -/
theorem point_polymer_holder_endpoints_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ (β s y t x η : ℝ) (h : s < t), ∀ hη : η ∈ Ioo 0 (1 / 2), ∀ Q : PathLaw s t,
      IsPointPolymer (E.Z ω) β s y t x h Q → Q.toMeasure
        {X | pathHolderSeminorm (holderOrder hη (by norm_num)) X < ∞} = 1 ∧
      Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 :=
  Transfer.point_polymer_holder_endpoints_ae E

/-- `prop:polyexist` (iii). Given the exterior, the segment is a bridge between its ends. -/
theorem point_polymer_conditional_segment_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ (β s y u₀ v₀ t x : ℝ)
      (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t) (Q : PathLaw s t),
      IsPointPolymer (E.Z ω) β s y t x (hsu.trans (huv.trans hvt)) Q → ∀ (Qseg : ℝ → ℝ
        → PathLaw u₀ v₀),
      (∀ a b : ℝ, IsPointPolymer (E.Z ω) β u₀ a v₀ b huv (Qseg a b)) →
      HasSegmentConditionalLaw hsu huv hvt Q Qseg :=
  Transfer.point_polymer_conditional_segment_ae E

/-- `prop:polyexist` (iv). At fixed s < t bridge laws vary weakly with x, y and β. -/
theorem continuous_point_polymer_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ (s t : ℝ) (h : s < t)
      (Q : ℝ × ℝ × ℝ → PathLaw s t), (∀ p : ℝ × ℝ × ℝ, IsPointPolymer (E.Z ω) p.2.2 s p.2.1 t p.1
        h (Q p)) →
      Continuous Q :=
  Transfer.continuous_point_polymer_ae E

/-- `prop:m2mbasic` (i). For ICMM(4) the unique mixture has the joint finite-dimensional
laws of `eq:m2mpoly`, including both endpoints. -/
theorem exists_unique_measure_polymer_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
      (hPair : (μ, ζ) ∈ admissiblePairs 4) (Q : ℝ → ℝ → PathLaw s t),
      (∀ y x : ℝ, IsPointPolymer z.val β s y t x h (Q y x)) → ∃ M : PathLaw s t,
      IsMeasurePolymer z β s t h μ ζ Q M ∧ (∀ M' : PathLaw s t,
      IsMeasurePolymer z β s t h μ ζ Q M' → M' = M) ∧
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
      (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hdenPos hdenFinite hpartitionField hstep,
        M.toMeasure.map (fun X i => X (τ i)) = mixedMarginal z β s t h μ ζ hPair τ hτ hs ht
            hdenPos hdenFinite hpartitionField hstep :=
  Transfer.exists_unique_measure_polymer_ae E

/-- `prop:m2mbasic` (ii). Under every admissible mixture paths are Hölder below ½. -/
theorem measure_polymer_holder_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (β s t η : ℝ) (h : s < t) (μ ζ : Measure ℝ),
      (μ, ζ) ∈ admissiblePairs 4 → ∀ hη : η ∈ Ioo 0 (1 / 2), ∀ M : PathLaw s t,
      IsMeasurePolymerLaw z β s t h μ ζ M →
      M.toMeasure
        {X | pathHolderSeminorm (holderOrder hη (by norm_num)) X < ∞} = 1 :=
  Transfer.measure_polymer_holder_ae E

/-- `prop:m2mbasic` (iii). A Dirac input pins its endpoint. -/
theorem measure_polymer_dirac_endpoints_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (β s t x y : ℝ) (h : s < t) (μ ζ : InitialMeasure)
      (forward backward : PathLaw s t),
      IsMeasurePolymerLaw z β s t h (dirac y) ζ.1 forward →
      IsMeasurePolymerLaw z β s t h μ.1 (dirac x) backward →
      forward.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      backward.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 :=
  Transfer.measure_polymer_dirac_endpoints_ae E

/-- `prop:m2mbasic` (iv). Given the exterior, the interior has the point bridge law. -/
theorem measure_polymer_conditional_segment_ae {Ω : Type*} [MeasurableSpace Ω]
    (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (β s u₀ v₀ t : ℝ) (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t)
      (μ ζ : Measure ℝ), (μ, ζ) ∈ admissiblePairs 4 → ∀ M : PathLaw s t,
      IsMeasurePolymerLaw z β s t (hsu.trans (huv.trans hvt)) μ ζ M →
      ∀ (Qseg : ℝ → ℝ → PathLaw u₀ v₀),
      (∀ a b : ℝ, IsPointPolymer z.val β u₀ a v₀ b huv (Qseg a b)) →
      HasSegmentConditionalLaw hsu huv hvt M Qseg :=
  Transfer.measure_polymer_conditional_segment_ae E

/-- `prop:m2mbasic` (v). Half the variation has bound ∞ for infinite crossed mass (POL-10). -/
theorem measure_polymer_variation_le_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (β s t : ℝ) (h : s < t) (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ)
      (h₁ : (μ₁, ζ₁) ∈ admissiblePairs 4) (h₂ : (μ₂, ζ₂) ∈ admissiblePairs 4)
      (M₁ M₂ : PathLaw s t),
      IsMeasurePolymerLaw z β s t h μ₁ ζ₁ M₁ →
      IsMeasurePolymerLaw z β s t h μ₂ ζ₂ M₂ →
      0 < partition z β s t h μ₁ ζ₂ ∧ pathVariation M₁ M₂ / 2 ≤
        variationBound z β s t h μ₁ ζ₁ μ₂ ζ₂ h₁ h₂ :=
  Transfer.measure_polymer_variation_le_ae E

/-- `thm:polyreg` (i). At fixed times one Dirac endpoint gives weak continuity (L28). -/
theorem continuous_measure_polymer_dirac_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (s t : ℝ) (h : s < t)
      (backward forward : ℝ × ℝ × InitialMeasure → PathLaw s t),
      (∀ p : ℝ × ℝ × InitialMeasure,
        IsMeasurePolymerLaw z p.1 s t h p.2.2.1 (dirac p.2.1) (backward p)) →
      (∀ p : ℝ × ℝ × InitialMeasure,
        IsMeasurePolymerLaw z p.1 s t h (dirac p.2.1) p.2.2.1 (forward p)) →
      Continuous backward ∧ Continuous forward :=
  Transfer.continuous_measure_polymer_dirac_ae E

/-- `thm:polyreg` (ii). Vague decay of variation plus ICM convergence gives path variation decay.
  -/
theorem tendsto_path_variation_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (μn : ℕ → InitialMeasure) (μ : InitialMeasure), Tendsto μn atTop (𝓝 μ) →
      TendstoVaguely (fun n => endpointVariation (μn n) μ) 0 → ∀ (s t β : ℝ) (h : s < t),
      ∀ (x y : ℝ) (backward_n forward_n : ℕ → PathLaw s t) (backward forward : PathLaw s t),
      (∀ n : ℕ, IsMeasurePolymerLaw z β s t h (μn n).1 (dirac x) (backward_n n)) →
      IsMeasurePolymerLaw z β s t h μ.1 (dirac x) backward →
      (∀ n : ℕ, IsMeasurePolymerLaw z β s t h (dirac y) (μn n).1 (forward_n n)) →
      IsMeasurePolymerLaw z β s t h (dirac y) μ.1 forward →
      Tendsto (fun n => pathVariation (backward_n n) backward) atTop (𝓝 0) ∧
      Tendsto (fun n => pathVariation (forward_n n) forward) atTop (𝓝 0) :=
  Transfer.tendsto_path_variation_ae E

/-- `thm:polyreg` (iii). Interior expectations of bounded Borel tests vary continuously. -/
theorem continuous_interior_expectation_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (r : ℝ) (μ ζ : InitialMeasure) (f : ℝ → ℝ), IsBoundedBorelTest f →
      ∀ (forward backward : (p : Interior r) → PathLaw p.1.2.1 p.1.2.2.1),
      (∀ p : Interior r, IsMeasurePolymerLaw z p.1.1 p.1.2.1 p.1.2.2.1
        (p.2.1.trans p.2.2) (dirac p.1.2.2.2) ζ.1 (forward p)) →
      (∀ p : Interior r, IsMeasurePolymerLaw z p.1.1 p.1.2.1 p.1.2.2.1
        (p.2.1.trans p.2.2) μ.1 (dirac p.1.2.2.2) (backward p)) →
      (∀ p : Interior r, Integrable (observe f ⟨r, p.2.1.le, p.2.2.le⟩) (forward p).toMeasure ∧
      Integrable (observe f ⟨r, p.2.1.le, p.2.2.le⟩) (backward p).toMeasure) ∧
      Continuous (fun p : Interior r => ∫ X, observe f ⟨r, p.2.1.le, p.2.2.le⟩ X ∂(forward
        p).toMeasure) ∧
      Continuous (fun p : Interior r => ∫ X, observe f ⟨r, p.2.1.le, p.2.2.le⟩ X ∂(backward
        p).toMeasure) :=
  Transfer.continuous_interior_expectation_ae E

/-- `thm:polyreg` (iv). For compactly supported continuous tests include r = s or r = t (L28). -/
theorem continuous_boundary_expectation_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (r : ℝ) (μ ζ : InitialMeasure) (f : ℝ → ℝ), IsContinuousCompactlySupportedTest f →
      (∀ (t : ℝ) (hrt : r ≤ t), ∀ (forward : (p : ForwardBoundary r t) → PathLaw p.1.2.1 t),
      (∀ p : ForwardBoundary r t, IsMeasurePolymerLaw z p.1.1 p.1.2.1 t p.2.2
        (dirac p.1.2.2) ζ.1 (forward p)) →
      (∀ p : ForwardBoundary r t, Integrable (observe f ⟨r, p.2.1, hrt⟩) (forward p).toMeasure) ∧
      Continuous (fun p : ForwardBoundary r t => ∫ X, observe f ⟨r, p.2.1, hrt⟩ X ∂(forward
        p).toMeasure)) ∧
      (∀ (s : ℝ) (hsr : s ≤ r), ∀ (backward : (p : BackwardBoundary s r) → PathLaw s p.1.2.1),
      (∀ p : BackwardBoundary s r, IsMeasurePolymerLaw z p.1.1 s p.1.2.1 p.2.2
        μ.1 (dirac p.1.2.2) (backward p)) →
      (∀ p : BackwardBoundary s r, Integrable (observe f ⟨r, hsr, p.2.1⟩)
        (backward p).toMeasure) ∧
      Continuous (fun p : BackwardBoundary s r => ∫ X, observe f ⟨r, hsr, p.2.1⟩ X ∂(backward
        p).toMeasure)) :=
  Transfer.continuous_boundary_expectation_ae E

/-- `thm:strpos`. All ordered Green determinants are positive at once. -/
theorem greenFunction_strict_total_positivity_ae {Ω : Type*} [MeasurableSpace Ω]
    (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, IsStrictlyTotallyPositive (E.Z ω) :=
  Transfer.greenFunction_strict_total_positivity_ae E

/-- `prop:stochmon`. Increasing a pinned endpoint increases the law in path order. -/
theorem polymer_stochastic_monotonicity_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∃ z : PositiveField, z.val = E.Z ω ∧
      ∀ (s t : ℝ) (h : s < t) (β x₁ x₂ : ℝ), x₁ < x₂ →
      ∀ y₁ y₂ : ℝ, y₁ < y₂ → ∀ (μ ζ : InitialMeasure) (F₁ F₂ B₁ B₂ : PathLaw s t),
      IsMeasurePolymerLaw z β s t h (dirac y₁) ζ.1 F₁ →
      IsMeasurePolymerLaw z β s t h (dirac y₂) ζ.1 F₂ →
      IsMeasurePolymerLaw z β s t h μ.1 (dirac x₁) B₁ →
      IsMeasurePolymerLaw z β s t h μ.1 (dirac x₂) B₂ →
      IsStochasticallyDominated F₁.toMeasure F₂.toMeasure ∧ IsStochasticallyDominated B₁.toMeasure
        B₂.toMeasure :=
  Transfer.polymer_stochastic_monotonicity_ae E

/-- `eq:rnHolder`. Fixed β estimate with the E13 factor at order 4p. -/
theorem fixed_holder_moment_le :
    ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Ioo 0 (1 / 14 - 4 / p))
      (hγ : γ ∈ Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) (β T K : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K),
      (∫⁻ ω, fixedSeminorm (E.Z ω) (temporalExponent hp (b := 1 / 14) (by norm_num) hα)
        (spatialExponent hp hγ)
          (radius hT) (radius hK) β ^ p ∂E.P) ≤
        ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p) *
          momentEnvelope E.P E.Z (4 * p) (horizon (zero_le_one.trans hT)) β ^ (1 / 4 : ℝ) :=
  Transfer.fixed_holder_moment_le

/-- `eq:rnHoldergap`. For gap δ use the E13 factor at 3p/2 with loss δ^(−3p/2). -/
theorem gap_holder_moment_le :
    ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Ioo 0 (1 / 4 - 4 / p))
      (hγ : γ ∈ Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω)
      (β T K δ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hδ : δ ∈ Ioo 0 1),
      (∫⁻ ω, gapSeminorm (E.Z ω) (temporalExponent hp (b := 1 / 4) (by norm_num) hα)
        (spatialExponent hp hγ)
          (radius hT) (radius hK) ⟨δ, hδ.1⟩ β ^ p ∂E.P) ≤
        ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p * δ ^ (-3 * p / 2)) *
          momentEnvelope E.P E.Z (3 * p / 2) (horizon (zero_le_one.trans hT)) β ^ (2 / 3 : ℝ) :=
  Transfer.gap_holder_moment_le

/-- `cor:growth` (i)–(ii). Uniform and fixed β bounds use one C. E3 adds C at fixed β. -/
theorem power_sup_moments_le :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω)
      (T K B : ℝ) (hT : 1 < T) (hK : 1 < K) (hB : 1 < B),
      (∫⁻ ω, windowPowerSup (E.Z ω) p (strictRadius hT) (strictRadius hK) (strictRadius hB) ∂E.P)
        ≤
      ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) ∧
      (∫⁻ ω, windowPowerSup (E.Z ω) (-p) (strictRadius hT) (strictRadius hK) (strictRadius hB)
        ∂E.P) ≤
      ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) * K ^ (3 * p)) *
        momentEnvelope E.P E.Z (-8 * p) (horizon (zero_lt_one.trans hT).le) (2 * B) ^ (1 / 4 : ℝ)
          ∧
      ∀ β : ℝ,
      (∫⁻ ω, fixedTemperaturePowerSup (E.Z ω) p (strictRadius hT) (strictRadius hK) β ∂E.P) ≤
        ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
          momentEnvelope E.P E.Z p (horizon (zero_lt_one.trans hT).le) β ∧
      (∫⁻ ω, fixedTemperaturePowerSup (E.Z ω) (-p) (strictRadius hT) (strictRadius hK) β ∂E.P) ≤
        ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
          momentEnvelope E.P E.Z (-8 * p) (horizon (zero_lt_one.trans hT).le) β ^ (1 / 4 : ℝ) *
          momentEnvelope E.P E.Z (2 * p) (horizon (zero_lt_one.trans hT).le) β ^ (3 / 2 : ℝ) :=
  Transfer.power_sup_moments_le

/-- `cor:growth` (iii)–(iv). Uniform growth with time order below ¼ and space below ½ (E11). -/
theorem growth_and_holder_ae {Ω : Type*} [MeasurableSpace Ω] (E : Environment Ω) :
    ∀ᵐ ω ∂E.P, ∀ T B : ℝ, 0 < T → 0 < B →
      Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
        windowSup (E.Z ω) T K B) atTop (𝓝 0) ∧
      Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
        windowReciprocalSup (E.Z ω) T K B) atTop (𝓝 0) ∧
      ∀ (α γ η : ℝ) (hα : α ∈ Ioo 0 (1 / 4)) (hγ : γ ∈ Ioo 0 (1 / 2)) (hη : η ∈ Ioo 0 1),
      Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
        windowSeminorm (E.Z ω) T K B (1 / K) (holderOrder hα (by norm_num))
          (holderOrder hγ (by norm_num)) (holderOrder hη le_rfl)) atTop (𝓝 0) :=
  Transfer.growth_and_holder_ae E

/-- Formal comparison for `sec:setting` (FINAL-HEADLINE-CDRP §1, canonical noise).
The Hermite–Sobolev and CDRP white-noise predicates unfold to the same clauses. -/
theorem canonical_white_noise_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) :
    IsCanonicalWhiteNoise P W ↔ IsWhiteNoise P W :=
  GreensCDRP.hermiteSobolev_isWhiteNoise_iff P W

/-- Formal comparison for `sec:setting` (FINAL-HEADLINE-CDRP §1, canonical noise).
The Hermite–Sobolev and CDRP constructions give the same null σ-field. -/
theorem canonical_null_sigma_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : nullSigma P = nullSigmaAlgebra P :=
  GreensCDRP.hermiteSobolev_nullSigma_eq P

/-- Formal comparison for `sec:setting` (FINAL-HEADLINE-CDRP §1, canonical noise).
The Hermite–Sobolev full noise σ-field equals the CDRP field for the band from −∞ to +∞. -/
theorem canonical_noise_sigma_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) :
    fullNoiseSigma P W = noiseSigma P W ⊥ ⊤ bot_lt_top :=
  GreensCDRP.hermiteSobolev_noiseSigma_eq P W

/-- Realization of S7 in `sec:setting` via KPZ `sec:WNsetting` (FINAL-HEADLINE-CDRP §1).
One completed dual carries W, mixing shifts and shears, compatible filtrations and Z̃. -/
theorem exists_completed_polymer_model :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ)
      (G : Symmetry → TestDual ≃L[ℝ] TestDual), IsCanonicalWhiteNoise μ.val W ∧
      (∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph), MeasurePreserving g μ.val μ.val) ∧
      (OnCompletion μ.val fun [m : MeasurableSpace TestDual] P =>
       fullNoiseSigma P W = m ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
       IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P W ∧
      (∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s)) ∧
       ∃ Z : GreenField TestDual, IsNormalizedGreenField P W Z) :=
  Transfer.exists_completed_polymer_model

/-- From `lem:cov` and `prop:cov`. The KPZ `sec:WNsetting` realization of S7 gives
all six noise covariances on the completed dual (FINAL-HEADLINE-CDRP §1, canonical noise). -/
theorem canonical_noise_covariances
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ) (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hW : IsCanonicalWhiteNoise μ.val W)
    (hrecall : ∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    OnCompletion μ.val fun [_m : MeasurableSpace TestDual] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P W ∧
      (∀ q : Symmetry, MeasurePreserving (G q) P P) ∧
    HasNoiseCovariance P W (fun q => G q) :=
  Transfer.canonical_noise_covariances ι U R μ W G hW hrecall hG

/-- Product realization of `lem:cov` and `prop:cov` via KPZ `sec:WNsetting`.
On completion the six covariances hold with an independent Polish coordinate fixed
(FINAL-HEADLINE-CDRP §1, canonical noise). -/
theorem product_noise_covariances
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : planeL2 → TestDual → ℝ) (G : Symmetry → TestDual ≃L[ℝ] TestDual)
    (hW : IsCanonicalWhiteNoise μ.val W)
    (hrecall : ∀ (f : testSpace) (φ : TestDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    OnCompletion (μ.val.prod Q) fun [_m : MeasurableSpace (TestDual × Ξ)] P =>
    IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P (productNoise W) ∧
      (∀ q : Symmetry, MeasurePreserving (productAction G q) P P) ∧
    HasNoiseCovariance P (productNoise W) (productAction G) :=
  Transfer.product_noise_covariances ι U R μ W G hW hrecall hG Q

end GreensCDRP.GreensFunction.Reading
