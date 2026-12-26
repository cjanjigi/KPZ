module

public import KPZErgodicity.Ergodicity.Reading.Setting

/-! # The SHE Green function and white noise

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for thm:She1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- The underlying map of the space-time noise in arXiv:2208.11255v3.
The index `(t, x)` is time first, with Lebesgue measure. This type specifies the carrier only.
The white-noise law is `IsWhiteNoise P W`. -/
abbrev SpaceTimeNoise (Ω : Type*) := Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ

/-- Two endpoints in chronological order, including the time diagonal. -/
def timeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ≤ p.2.2.1}

/-- A sample of the continuous normalized Green's function of arXiv:2208.11255v3, with endpoint
coordinates `(s, y, t, x)` and inverse temperature `β`.
The continuous-map space carries the compact-open topology and its Borel σ-algebra. -/
abbrev NormalizedGreenFunction := C(↥timeOrderedQuadruples × ℝ, ℝ)

/-- A sample-indexed field of continuous normalized Green's functions. -/
abbrev NormalizedGreenField (Ω : Type*) := Ω → NormalizedGreenFunction

/-- Multiple Wiener integration on disjoint rectangles, extended by continuity. -/
def IsMultipleWienerIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, volume (A i) ≠ ∞) (hAp : volume (Set.univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

/-- The chaos expansion converges in mean square. -/
def HasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P) : Prop :=
  ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
    (∀ k : ℕ, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] f k) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) atTop (𝓝 V)

/-- The heat kernel, extended by zero at nonpositive times. -/
noncomputable def heat (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) *
    Set.indicator (Set.Ioi 0) (fun _ => 1) t

/-- Product of consecutive heat kernels along a chain of k intermediate points. -/
noncomputable def rhoK (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  ∏ i : Fin (k + 1),
    heat ((q i.succ).1 - (q (Fin.castSucc i)).1) ((q i.succ).2 - (q (Fin.castSucc i)).2)

/-- The normalized Green field has the Wiener chaos expansion and diagonal values. -/
def IsNormalizedGreenField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) :
    Prop :=
  Measurable Z ∧
  ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t),
      (s < t → ∃ V : Lp ℝ 2 P,
        HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V ω) ∧
      (s = t → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1) ∧
      (β = 0 → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1)

/-- Tests supported in the time band (a,b). -/
def timeBandTests (a b : EReal) :
    (a < b) → Set (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
  fun _ =>
    {f | ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc a b → f p = 0}

/-- Noise between two times, augmented by the null sets. -/
@[instance_reducible]
def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (a b : EReal) (hab : a < b) :
    MeasurableSpace Ω :=
  (⨆ f ∈ timeBandTests a b hab, MeasurableSpace.comap (W f) inferInstance) ⊔
    nullSigma P

/-- Two endpoints with strictly increasing times. -/
def strictTimeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < p.2.2.1}

/-- The normalized Green's function `𝒵̃_β(t, x | s, y)` at `s ≤ t`. -/
def normalizedGreen (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s ≤ t) : ℝ :=
  z (⟨(s, y, t, x), h⟩, β)

/-- The Green's function `Z_β(t, x | s, y)` at `s < t` from the continuous normalized
function, as in arXiv:2208.11255v3. -/
noncomputable def greenFunction (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) : ℝ :=
  heat (t - s) (x - y) * normalizedGreen z β s y t x h.le

/-- Physical kernel at positive elapsed time, as a continuous function. -/
noncomputable def sheGreen (z : NormalizedGreenFunction) (β : ℝ) :
    C(↥strictTimeOrderedQuadruples, ℝ) where
  toFun p := greenFunction z β p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  continuous_toFun := by
    change Continuous (fun p : ↥strictTimeOrderedQuadruples =>
      heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
        z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β))
    have hheat : (fun p : ↥strictTimeOrderedQuadruples =>
        heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) =
        (fun p => (Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1)))⁻¹ *
          Real.exp (-((p.1.2.2.2 - p.1.2.1) ^ 2) /
            (2 * (p.1.2.2.1 - p.1.1)))) := by
      funext p
      rw [heat, Set.indicator_of_mem
        (show p.1.2.2.1 - p.1.1 ∈ Set.Ioi 0 from sub_pos.mpr p.2), mul_one]
    change Continuous ((fun p : ↥strictTimeOrderedQuadruples => heat
      (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) *
        (fun p : ↥strictTimeOrderedQuadruples =>
          z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β)))
    rw [hheat]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact Continuous.inv₀ (by fun_prop) (fun p =>
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
          (sub_pos.mpr p.2))).ne')
    · exact Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop)
        (fun p => (mul_pos two_pos (sub_pos.mpr p.2)).ne'))
    · exact z.continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
        continuous_const)

/-- The physical Green kernel `Z(t,x | s,y)` at temperature parameter one (`lm:comp`).
The strict time guard is part of its domain. -/
noncomputable def green (z : NormalizedGreenFunction) (s y t x : ℝ) (hst : s < t) : ℝ :=
  greenFunction z 1 s y t x hst

/-- The ambient space Ω, noise W and automorphisms of `sec:prob-space`, `S7` and `S9`. -/
structure AdmissibleRealization (Ω : Type*) [m : MeasurableSpace Ω] where
  /-- The topology of Ω. -/
  topology : TopologicalSpace Ω
  /-- The ambient probability ℙ. -/
  probability : Measure Ω
  /-- The space-time white noise W. -/
  noise : SpaceTimeNoise Ω
  /-- The action on L² in `S7`. -/
  U : PlaneActions
  /-- The given automorphisms in `S9`. -/
  action :
    letI := topology
    Symmetry → Homeomorph Ω Ω
  /-- The temporal shifts θ compose pointwise, as used by the skew-product
  flow in `app:RDS`. -/
  shift_add : ∀ u v ω, action (.shift (u + v) 0) ω =
    action (.shift u 0) (action (.shift v 0) ω)
  /-- The standing hypotheses, with mixing on the noise σ-algebra. -/
  hypotheses :
    letI := topology
    SatisfiesProbabilitySpaceHypotheses probability noise U action

/-- Positive continuous profiles with finite Gaussian masses at all scales (CICM). -/
def cicm : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f x)) < ∞}

/-- The CICM topology controls the profile, reciprocal and weighted masses. -/
@[instance_reducible]
noncomputable def cicmTopology : TopologicalSpace ↥cicm :=
  TopologicalSpace.induced
    (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
  TopologicalSpace.induced
    (fun f : ↥cicm =>
      (⟨fun x : ℝ => (f.1 x)⁻¹,
        f.2.1.inv₀ (fun x : ℝ => ne_of_gt (f.2.2.1 x))⟩ : C(ℝ, ℝ))) inferInstance ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x)
      inferInstance

/-- The extended positive integral of the physical kernel against the initial law. -/
noncomputable def superposition (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s t x : ℝ) (h : s < t)
    (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) ∂μ

/-- The Green evolution acts as the identity at the starting time. -/
noncomputable def initialMeasureEvolution (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β : ℝ)
    (μ : Measure ℝ) (st : {q : ℝ × ℝ // q.1 ≤ q.2}) : Measure ℝ :=
  if h : st.1.1 < st.1.2 then
    volume.withDensity (fun x => superposition z β st.1.1 st.1.2 x h μ)
  else μ

/-- Space-time translation of a test function. -/
def shiftFun (s y : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1 + s, p.2 + y)

/-- Continuous heights with Gaussian-integrable exponential (CKPZ). -/
def ckpz : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f x))) < ∞}

/-- The topology transported to CKPZ by exponentiation. -/
@[instance_reducible]
noncomputable def ckpzTopology : TopologicalSpace ↥ckpz :=
  TopologicalSpace.induced
    (fun f : ↥ckpz => (⟨fun x => Real.exp (f.1 x),
      ⟨Real.continuous_exp.comp f.2.1, fun x => Real.exp_pos (f.1 x), f.2.2⟩⟩ : ↥cicm))
    cicmTopology

/-- `cor:KPZ`: the logarithm sends positive CICM densities to CKPZ heights. -/
noncomputable def logCICM (g : ↥cicm) : ↥ckpz :=
  ⟨fun x => Real.log (g.1 x),
    ⟨g.2.1.log (fun x => (g.2.2.1 x).ne'), fun a ha => by
      simpa only [Real.exp_log (g.2.2.1 _)] using g.2.2.2 a ha⟩⟩

/-- `cor:KPZ`: exponentiation sends CKPZ heights to CICM densities. -/
noncomputable def expCKPZ (f : ↥ckpz) : ↥cicm :=
  ⟨fun x => Real.exp (f.1 x),
    ⟨Real.continuous_exp.comp f.2.1, fun x => Real.exp_pos (f.1 x), f.2.2⟩⟩

/-- Right-continuous filtration from the noise on the evolving interval. -/
@[instance_reducible]
def noiseFiltration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s t : ℝ) (hst : s ≤ t) :
    MeasurableSpace Ω :=
  ⨅ (a : EReal) (b : EReal) (has : a < (s : EReal)) (htb : (t : EReal) < b),
    noiseSigma P W a b (has.trans ((EReal.coe_le_coe_iff.2 hst).trans_lt htb))

/-- The spatial kernel with the two times fixed, as in thm:She1. -/
noncomputable def greenSlab (z : NormalizedGreenFunction)
    (s t : ℝ) (hst : s < t) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => sheGreen z 1 ⟨(s, p.1, t, p.2), hst⟩,
    (sheGreen z 1).continuous.comp
      ((continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).subtype_mk (fun _ => hst))⟩

/-- Positive nonzero initial measures with all Gaussian masses finite (ICM). -/
def icm : Set (Measure ℝ) :=
  {μ | μ ≠ 0 ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ) < ∞}

/-- Adapted elementary Walsh integrands over finite rectangles. -/
def walshElementaryIntegrands {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (q : ℝ≥0∞) :
    Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  {X | ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ), a < b ∧ MeasurableSet B ∧
    volume B ≠ ∞ ∧ Measurable[G a has] Y ∧ MemLp Y q P ∧
    (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun p => Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2}

/-- The closed span of square-integrable elementary integrands. -/
noncomputable def walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  (Submodule.span ℝ (walshElementaryIntegrands P s G 2)).topologicalClosure

/-- The integral agrees with the noise increment on elementary integrands. -/
def IsWalshIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (X : walshDomain P s G) (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞),
    a < b → Measurable[G a has] Y → MemLp Y 2 P →
    ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      (fun p => Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) →
    (J X : Ω → ℝ) =ᵐ[P] fun ω => Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω

/-- The predictable mild equation with its Walsh integration domain. -/
def IsMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (β : ℝ) (J₀ : ℝ → ℝ → Ω → ℝ)
    (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  Measurable (fun q : Ω × Set.Ioi s × ℝ => U q.2.1 q.2.2 q.1) ∧
  (∀ (t : ℝ) (hst : s < t) (x : ℝ), Measurable[G t hst.le] (U t x)) ∧
  ∃ J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W s G J ∧
    ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
      U t x =ᵐ[P] fun ω => J₀ t x ω + β * (J X : Ω → ℝ) ω

/-- The mild equation `eq:genmild` at β = 1 with initial heat convolution against f.
The heat term is integrable for t > s and uses elapsed time t − s (KE4). -/
def IsPhysicalMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (f : Measure ℝ) (s : ℝ) (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  (∀ t > s, ∀ y : ℝ, Integrable (fun x => heat (t - s) (y - x)) f) ∧
  let initialHeatConvolution := fun t y (_ : Ω) => ∫ x, heat (t - s) (y - x) ∂f
  IsMildSolution P W s (noiseFiltration P W s) 1 initialHeatConvolution U

/-- The physical superposition `NEind:m9` at β = 1 and t > s. The real integral exists and
its extended positive value is finite and strictly positive. -/
def IsPhysicalSuperposition (z : NormalizedGreenFunction) (f : Measure ℝ)
    (s t y : ℝ) (hst : s < t) (v : ℝ) : Prop :=
  Integrable (fun x => green z s x t y hst) f ∧
  0 < superposition z 1 s t y hst f ∧ superposition z 1 s t y hst f < ⊤ ∧
  v = ∫ x, green z s x t y hst ∂f ∧
  ENNReal.ofReal v = superposition z 1 s t y hst f

/-- Continuity of a sample path on the specified time strip. -/
def HasContinuousPathOn {Ω : Type*} (I : Set ℝ) (U : ℝ → ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (I ×ˢ Set.univ)

/-- Agreement at every point of the strip on a common full event. -/
def IsIndistinguishableOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I : Set ℝ)
    (U V : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ∈ I, ∀ x : ℝ, U t x ω = V t x ω

/-- The compact time-space box for the normalized field. -/
def timeSpaceBox (T K : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p ∈ timeOrderedQuadruples ∧ p.1 ∈ Set.Icc (-T) T ∧
    p.2.2.1 ∈ Set.Icc (-T) T ∧ p.2.1 ∈ Set.Icc (-K) K ∧
    p.2.2.2 ∈ Set.Icc (-K) K}

/-- Admissible positive initial densities for the SHE solution formula. -/
def IsInitialDensity (f : ℝ → ℝ) : Prop :=
  AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧
    ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * f x)

/-- Value of the SHE solution, including positivity, finiteness and integrability. -/
def IsSolutionValue (z : NormalizedGreenFunction)
    (β s t y : ℝ) (hst : s < t) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IsInitialDensity f ∧
    let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))
    0 < superposition z β s t y hst μ ∧
    superposition z β s t y hst μ < ⊤ ∧
    Integrable (fun x => greenFunction z β s x t y hst * f x) ∧
    0 < v ∧
    v = (superposition z β s t y hst μ).toReal ∧
    v = ∫ x : ℝ, greenFunction z β s x t y hst * f x

end KPZErgodicity.Reading

end

end
