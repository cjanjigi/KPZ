module

public import PathLaws.Whittaker.SBoundary
public import PathLaws.Whittaker.JBoundary
public import PathLaws.Whittaker.TestDensity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace PathLaws.Whittaker

noncomputable section

private abbrev Positive := {r : ℝ // 0 < r}
private def regulator : Filter Positive := comap Subtype.val (𝓝[>] (0 : ℝ))

private instance : NeBot regulator :=
  (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
    (mem_of_superset self_mem_nhdsWithin fun x hx => ⟨⟨x, hx⟩, rfl⟩)

private theorem sklyanin_locallyFinite (N : ℕ) : IsLocallyFiniteMeasure (sklyaninMeasure N) :=
  ⟨fun a => ⟨Metric.closedBall a 1, Metric.closedBall_mem_nhds a zero_lt_one,
    (sklyanin_measure_properties N).2.1 _ (isCompact_closedBall a 1)⟩⟩

private def timeReflection (N : ℕ) : TodaState N × ℝ ≃ᵐ TodaState N × ℝ :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg ℝ)

private theorem timeReflection_apply (N : ℕ) (p : TodaState N × ℝ) :
    timeReflection N p = (p.1, -p.2) := rfl

private theorem timeReflection_preserving (N : ℕ) :
    MeasurePreserving (timeReflection N) (spectralProduct N) (spectralProduct N) := by
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  exact (MeasurePreserving.id (sklyaninMeasure N)).prod (Measure.measurePreserving_neg volume)

private theorem strong_toLp {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {f : ι → X → ℂ} {g : X → ℂ} (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : MemLp g 2 μ) (h : Tendsto (fun i => eLpNorm (f i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  refine h.congr' (.of_forall fun i => ?_)
  exact eLpNorm_congr_ae (((hf i).coeFn_toLp.sub hg.coeFn_toLp).symm)

private theorem integrable_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * star (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, hx, hy]
  rfl

private theorem inner_toLp_eq_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hg.toLp g, hf.toLp f⟫_ℂ = ∫ x, f x * star (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, hx, hy]
  rfl

private theorem star_gammaProduct {n m : ℕ} (α : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    star (gammaProduct α a b) = gammaProduct α b a := by
  change conj (gammaProduct α a b) = _
  unfold gammaProduct
  simp only [map_prod, ← Complex.Gamma_conj, map_add, Complex.conj_ofReal, map_mul,
    Complex.conj_I, neg_mul, ← mul_neg, ← Complex.ofReal_neg, neg_sub]
  rw [Finset.prod_comm]

private theorem regularized_adjoint (N : ℕ) (F : TodaState (N + 1) → ℂ)
    (R : TodaState N × ℝ → ℂ) (hF : spectralTest (N + 1) F) (hR : productTest N R)
    (α : ℝ) (hα : 0 < α)
    (hiS : ∀ w t, Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
    (hiJ : ∀ w, Integrable (jIntegrand N (fun p => R (p.1, -p.2)) α w) (spectralProduct N)) :
    Integrable (fun p => sliceTransform N F α hiS p * star (R p)) (spectralProduct N) ∧
    Integrable (fun a => F a * star (jTransform N (fun p => R (p.1, -p.2)) α hiJ a))
        (sklyaninMeasure (N + 1)) ∧
      (∫ p, sliceTransform N F α hiS p * star (R p) ∂spectralProduct N) =
        ∫ a, F a * star (jTransform N (fun p => R (p.1, -p.2)) α hiJ a)
          ∂sklyaninMeasure (N + 1) := by
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let : IsLocallyFiniteMeasure μ := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure (sklyaninMeasure N) := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure ν := by unfold ν spectralProduct; infer_instance
  let : SigmaFinite μ := (sklyanin_measure_properties (N + 1)).1
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  let : SigmaFinite ν := by unfold ν spectralProduct; infer_instance
  let K (z : TodaState (N + 1) × (TodaState N × ℝ)) :=
    sliceIntegrand N F α z.2.1 z.2.2 z.1 * star (R z.2)
  -- Both test supports cut down the same positive-regulator kernel.
  have hΓ : Continuous (fun z : TodaState (N + 1) × (TodaState N × ℝ) =>
      gammaProduct α z.2.1 z.1) := by
    unfold gammaProduct
    apply continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    let z (p : TodaState (N + 1) × (TodaState N × ℝ)) :=
      (α : ℂ) + Complex.I * ↑(p.2.1 i - p.1 j)
    have hz : Continuous z := by unfold z; fun_prop
    refine continuousOn_univ.mp (contDiffOn_gamma_positive.continuousOn.comp
      hz.continuousOn fun p _ => ?_)
    simpa [z, Complex.mul_re] using hα
  have hphase : Continuous (fun z : TodaState (N + 1) × (TodaState N × ℝ) =>
      Complex.exp (Complex.I * ↑(z.2.2 * trace z.1))) := by
    unfold trace
    fun_prop
  have hc : Continuous K :=
    ((hphase.mul (hF.2.1.continuous.comp continuous_fst)).mul hΓ).mul
      (hR.2.1.continuous.comp continuous_snd).star
  have hs : HasCompactSupport K := by
    apply (hF.1.prod hR.1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
    intro z hz
    have hz₁ : F z.1 ≠ 0 := by
      intro he
      exact hz (by simp [K, sliceIntegrand, he])
    have hz₂ : R z.2 ≠ 0 := by
      intro he
      exact hz (by simp [K, he])
    exact ⟨subset_closure hz₁, subset_closure hz₂⟩
  have hK : Integrable K (μ.prod ν) := hc.integrable_of_hasCompactSupport hs
  -- Reflect time before conjugating the Gamma product and the phase.
  have hright (a : TodaState (N + 1)) :
      (∫ p, K (a, p) ∂ν) = F a * star (jTransform N (fun p => R (p.1, -p.2)) α hiJ a) := by
    change (∫ p, K (a, p) ∂ν) =
      F a * conj (∫ p, jIntegrand N (fun p => R (p.1, -p.2)) α a p ∂ν)
    rw [← integral_conj, ← integral_const_mul]
    refine ((timeReflection_preserving N).integral_comp' (fun p => K (a, p))).symm.trans ?_
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change K (a, timeReflection N p) =
      F a * star (jIntegrand N (fun p => R (p.1, -p.2)) α a p)
    simp only [K, timeReflection_apply, sliceIntegrand, jIntegrand, star_mul, star_gammaProduct]
    rw [show star (Complex.exp (Complex.I * ↑(p.2 * trace a))) =
        Complex.exp (Complex.I * ↑(-p.2 * trace a)) by
      change conj _ = _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.ofReal_neg, mul_neg]]
    ring
  have hleft (p : TodaState N × ℝ) :
      (∫ a, K (a, p) ∂μ) = sliceTransform N F α hiS p * star (R p) := by
    simp only [K, sliceTransform, integral_mul_const, μ]
  refine ⟨hK.integral_prod_right.congr (ae_of_all _ hleft),
    hK.integral_prod_left.congr (ae_of_all _ hright), ?_⟩
  calc
    _ = ∫ p, ∫ a, K (a, p) ∂μ ∂ν := integral_congr_ae (ae_of_all _ fun p => (hleft p).symm)
    _ = ∫ a, ∫ p, K (a, p) ∂ν ∂μ := (integral_prod_symm K hK).symm.trans (integral_prod K hK)
    _ = _ := integral_congr_ae (ae_of_all _ hright)

private theorem tendsto_compact_pairing {ι X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [LocallyCompactSpace X] {μ : Measure X} {l : Filter ι} {F J : X → ℂ} {U : ι → X → ℂ}
    (hK : HasCompactSupport F) (hF : Integrable F μ)
    (hJ : Integrable (fun x => F x * star (J x)) μ)
    (hU : ∀ i, Integrable (fun x => F x * star (U i x)) μ)
    (h : TendstoLocallyUniformly U J l) :
    Tendsto (fun i => ∫ x, F x * star (U i x) ∂μ) l (𝓝 (∫ x, F x * star (J x) ∂μ)) := by
  -- Bound the difference by the uniform error on the support times the integral of the test norm.
  let M := ∫ x, ‖F x‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hu := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp h (tsupport F) hK)) δ hδ
  filter_upwards [hu] with i hi
  rw [dist_eq_norm, ← integral_sub (hU i) hJ]
  have hb (x : X) : ‖F x * star (U i x) - F x * star (J x)‖ ≤ δ * ‖F x‖ := by
    by_cases hx : x ∈ tsupport F
    · have he := (hi x hx).le
      rw [dist_comm, dist_eq_norm] at he
      rw [← mul_sub, ← star_sub, norm_mul, norm_star, mul_comm δ]
      exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
    · have hx' : F x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hx', zero_mul, sub_self, norm_zero, mul_zero, le_refl]
  calc
    _ ≤ ∫ x, ‖F x * star (U i x) - F x * star (J x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, δ * ‖F x‖ ∂μ :=
      integral_mono_ae ((hU i).sub hJ).norm (hF.norm.const_mul δ) (ae_of_all _ hb)
    _ = δ * M := integral_const_mul _ _
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < M + 1)]
      linarith only [hε]

/-- The time-reflected (J^+) is the adjoint of (S) in Astra (26). This compact-test
pairing includes both integrability witnesses. -/
theorem slice_j_adjoint_test (N : ℕ) (F : TodaState (N + 1) → ℂ) (R : TodaState N × ℝ → ℂ)
    (hF : spectralTest (N + 1) F) (hR : productTest N R)
    (S : TodaState N × ℝ → ℂ) (J : TodaState (N + 1) → ℂ)
    (hiS : ∀ α : ℝ, 0 < α → ∀ w t,
      Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
    (hiJ : ∀ α : ℝ, 0 < α → ∀ w,
      Integrable (jIntegrand N (fun p => R (p.1, -p.2)) α w) (spectralProduct N))
    (hs : Tendsto (fun α : {r : ℝ // 0 < r} =>
      eLpNorm (sliceTransform N F α (hiS α α.property) - S) 2 (spectralProduct N))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (hj : TendstoLocallyUniformly
      (fun α : {r : ℝ // 0 < r} => jTransform N (fun p => R (p.1, -p.2)) α (hiJ α α.property))
      J (comap Subtype.val (𝓝[>] (0 : ℝ))))
    (hS₂ : MemLp S 2 (spectralProduct N)) (hJ₂ : MemLp J 2 (sklyaninMeasure (N + 1))) :
    Integrable (fun p => S p * star (R p)) (spectralProduct N) ∧
    Integrable (fun a => F a * star (J a)) (sklyaninMeasure (N + 1)) ∧
      (∫ p, S p * star (R p) ∂spectralProduct N) =
        ∫ a, F a * star (J a) ∂sklyaninMeasure (N + 1) := by
  let : IsLocallyFiniteMeasure (sklyaninMeasure (N + 1)) := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure (sklyaninMeasure N) := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure (spectralProduct N) := by unfold spectralProduct; infer_instance
  have hF₂ : MemLp F 2 (sklyaninMeasure (N + 1)) :=
    hF.2.1.continuous.memLp_of_hasCompactSupport hF.1
  have hR₂ : MemLp R 2 (spectralProduct N) :=
    hR.2.1.continuous.memLp_of_hasCompactSupport hR.1
  let U (α : Positive) := sliceTransform N F α (hiS α α.property)
  let V (α : Positive) := jTransform N (fun p => R (p.1, -p.2)) α (hiJ α α.property)
  have hU₂ (α : Positive) : MemLp (U α) 2 (spectralProduct N) := by
    obtain ⟨_, _, h, _⟩ := slice_mixed_norm N F F hF hF α α α.property α.property
    exact h
  have hpair (α : Positive) := regularized_adjoint N F R hF hR α α.property
    (hiS α α.property) (hiJ α α.property)
  -- Cauchy–Schwarz gives continuity of the left pairing in the strong L² limit.
  have hL : Tendsto (fun α : Positive => ∫ p, U α p * star (R p) ∂spectralProduct N)
      regulator (𝓝 (∫ p, S p * star (R p) ∂spectralProduct N)) := by
    rw [← inner_toLp_eq_pairing hS₂ hR₂]
    refine (tendsto_const_nhds.inner (strong_toLp hU₂ hS₂ hs)).congr' (.of_forall fun α => ?_)
    exact inner_toLp_eq_pairing (hU₂ α) hR₂
  -- Local uniform convergence controls the right pairing on the compact upper support.
  have hRI := integrable_pairing hF₂ hJ₂
  have hRlim : Tendsto (fun α : Positive => ∫ a, F a * star (V α a) ∂sklyaninMeasure (N + 1))
      regulator (𝓝 (∫ a, F a * star (J a) ∂sklyaninMeasure (N + 1))) :=
    tendsto_compact_pairing hF.1 (hF.2.1.continuous.integrable_of_hasCompactSupport hF.1)
      hRI (fun α => (hpair α).2.1) hj
  exact ⟨integrable_pairing hS₂ hR₂, hRI,
    tendsto_nhds_unique (hL.congr' (.of_forall fun α => (hpair α).2.2)) hRlim⟩

private def fixedSubmodule {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : ι → X → X) (hT : ∀ i, MeasurePreserving (T i) μ μ) :
    Submodule ℂ (Lp ℂ 2 μ) :=
  ⨅ i, LinearMap.ker ((Lp.compMeasurePreservingₗ ℂ (T i) (hT i)) - LinearMap.id)

private theorem mem_fixedSubmodule {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ι → X → X} {hT : ∀ i, MeasurePreserving (T i) μ μ} {f : Lp ℂ 2 μ} :
    f ∈ fixedSubmodule T hT ↔ ∀ i, (fun x => f (T i x)) =ᵐ[μ] ⇑f := by
  simp only [fixedSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h i
    exact (Lp.coeFn_compMeasurePreserving f (hT i)).symm.trans
      (congrArg (fun g : Lp ℂ 2 μ => (⇑g : X → ℂ)) (h i) ▸ ae_eq_rfl)
  · intro h i
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (hT i)).trans (h i))

private theorem isClosed_fixedSubmodule {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : ι → X → X) (hT : ∀ i, MeasurePreserving (T i) μ μ) :
    IsClosed (fixedSubmodule T hT : Set (Lp ℂ 2 μ)) := by
  have he : (fixedSubmodule T hT : Set (Lp ℂ 2 μ)) =
      ⋂ i, {f | Lp.compMeasurePreservingₗᵢ ℂ (T i) (hT i) f = f} := by
    ext f
    simp only [fixedSubmodule, SetLike.mem_coe, Submodule.mem_iInf, Set.mem_iInter,
      Set.mem_ofPred_eq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    (Lp.compMeasurePreservingₗᵢ ℂ (T i) (hT i)).continuous continuous_id

private theorem toLp_permutation_fixed {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ι → X → X} {hT : ∀ i, MeasurePreserving (T i) μ μ} {f : X → ℂ}
    (hf : MemLp f 2 μ) (h : ∀ i x, f (T i x) = f x) :
    hf.toLp f ∈ fixedSubmodule T hT := by
  apply mem_fixedSubmodule.mpr
  intro i
  filter_upwards [(hT i).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp, hf.coeFn_toLp]
    with x hx hx'
  exact hx.trans ((h i x).trans hx'.symm)

private def spectralTests (N : ℕ) : Submodule ℂ (TodaState N → ℂ) where
  carrier := {f | spectralTest N f}
  zero_mem' := ⟨HasCompactSupport.zero, contDiff_const, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun σ x =>
      congrArg₂ (· + ·) (hf.2.2 σ x) (hg.2.2 σ x)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.smul_left, hf.2.1.const_smul c, fun σ x =>
      congrArg (c • ·) (hf.2.2 σ x)⟩

private theorem productTest_timeReflection {N : ℕ} {R : TodaState N × ℝ → ℂ}
    (hR : productTest N R) : productTest N (fun p => R (p.1, -p.2)) := by
  let V (p : TodaState N × ℝ) := (p.1, -p.2)
  have hV : ContDiff ℝ ∞ V := by unfold V; fun_prop
  have hVV (p : TodaState N × ℝ) : V (V p) = p := by simp [V]
  refine ⟨HasCompactSupport.intro (hR.1.image hV.continuous) ?_, hR.2.1.comp hV, ?_⟩
  · intro p hp
    exact image_eq_zero_of_notMem_tsupport (fun h => hp ⟨V p, h, hVV p⟩)
  · intro σ a t
    exact hR.2.2 σ a (-t)

private theorem tendsto_test_classes {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {g : ι → X → ℂ} {f : Lp ℂ 2 μ}
    (hg : ∀ i, MemLp (g i) 2 μ)
    (h : Tendsto (fun i => eLpNorm (g i - ⇑f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => (hg i).toLp (g i)) l (𝓝 f) := by
  simpa only [Lp.toLp_coeFn] using strong_toLp hg (Lp.memLp f) h

private def upperPerm (N : ℕ) (σ : Equiv.Perm (Fin (N + 2))) (a : TodaState (N + 1)) :=
  fun i => a (σ i)

private def lowerPerm (N : ℕ) (σ : Equiv.Perm (Fin (N + 1))) (p : TodaState N × ℝ) :=
  ((fun i => p.1 (σ i)), p.2)

private theorem upperPerm_preserving (N : ℕ) (σ) :
    MeasurePreserving (upperPerm N σ) (sklyaninMeasure (N + 1)) (sklyaninMeasure (N + 1)) :=
  (sklyanin_measure_properties (N + 1)).2.2.2 σ

private theorem lowerPerm_preserving (N : ℕ) (σ) :
    MeasurePreserving (lowerPerm N σ) (spectralProduct N) (spectralProduct N) := by
  let : SigmaFinite (sklyaninMeasure N) := (sklyanin_measure_properties N).1
  exact ((sklyanin_measure_properties N).2.2.2 σ).prod (MeasurePreserving.id volume)

private def upperSpace (N : ℕ) := fixedSubmodule (upperPerm N) (upperPerm_preserving N)
private def lowerSpace (N : ℕ) := fixedSubmodule (lowerPerm N) (lowerPerm_preserving N)

private instance (N : ℕ) : CompleteSpace (upperSpace N) :=
  (isClosed_fixedSubmodule (upperPerm N) (upperPerm_preserving N)).completeSpace_coe

private instance (N : ℕ) : CompleteSpace (lowerSpace N) :=
  (isClosed_fixedSubmodule (lowerPerm N) (lowerPerm_preserving N)).completeSpace_coe

private theorem mem_upperSpace {N : ℕ} {f : Lp ℂ 2 (sklyaninMeasure (N + 1))} :
    f ∈ upperSpace N ↔ SymmetricLp (N + 1) f := mem_fixedSubmodule

private theorem mem_lowerSpace {N : ℕ} {r : Lp ℂ 2 (spectralProduct N)} :
    r ∈ lowerSpace N ↔ SymmetricProductLp N r := mem_fixedSubmodule

private theorem spectralTest_memLp {N : ℕ} {F : TodaState (N + 1) → ℂ}
    (hF : spectralTest (N + 1) F) : MemLp F 2 (sklyaninMeasure (N + 1)) := by
  let : IsLocallyFiniteMeasure (sklyaninMeasure (N + 1)) := sklyanin_locallyFinite _
  exact hF.2.1.continuous.memLp_of_hasCompactSupport hF.1

private def spectralTestEmbedding (N : ℕ) : spectralTests (N + 1) →ₗ[ℂ] upperSpace N where
  toFun f := ⟨(spectralTest_memLp f.property).toLp f,
    toLp_permutation_fixed (spectralTest_memLp f.property) f.property.2.2⟩
  map_add' f g := Subtype.ext (MemLp.toLp_add (spectralTest_memLp f.property)
    (spectralTest_memLp g.property))
  map_smul' c f := Subtype.ext (MemLp.toLp_const_smul c (spectralTest_memLp f.property))

private theorem dense_spectralTestEmbedding (N : ℕ) : DenseRange (spectralTestEmbedding N) := by
  intro x
  let μ := sklyaninMeasure (N + 1)
  obtain ⟨g, hg, hg_lim⟩ := (symmetric_test_density (N + 1)).1 (⇑(x : Lp ℂ 2 μ))
    (Lp.memLp (x : Lp ℂ 2 μ)) (mem_upperSpace.mp x.property)
  let f (k : ℕ) : spectralTests (N + 1) := ⟨g k, hg k⟩
  have ht : Tendsto (fun k => spectralTestEmbedding N (f k)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (tendsto_test_classes (fun k => spectralTest_memLp (hg k)) hg_lim)
  exact mem_closure_of_tendsto ht (.of_forall fun k => ⟨f k, rfl⟩)

private theorem exists_slice_test_map (N : ℕ) :
    ∃ A : spectralTests (N + 1) →ₗ[ℂ] lowerSpace N,
      (∀ f, ‖A f‖ = ‖spectralTestEmbedding N f‖) ∧
      ∀ f : spectralTests (N + 1),
        ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w t, Integrable (sliceIntegrand N f.val α w t)
            (sklyaninMeasure (N + 1)))
          (U : TodaState N × ℝ → ℂ) (hU₂ : MemLp U 2 (spectralProduct N)),
          (A f : Lp ℂ 2 (spectralProduct N)) = hU₂.toLp U ∧
          Tendsto (fun α : Positive =>
            eLpNorm (sliceTransform N f.val α (hi α α.property) - U) 2 (spectralProduct N))
            regulator (𝓝 0) := by
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let D := spectralTests (N + 1)
  let G := lowerSpace N
  have hF (f : D) : spectralTest (N + 1) f := f.property
  have hF₂ (f : D) : MemLp (↑f : TodaState (N + 1) → ℂ) 2 μ := spectralTest_memLp f.property
  -- Take the strong slice boundary on the upper tests and use the pointwise limit for linearity.
  choose hi U hU using fun f : D => slice_boundary N f (hF f)
  have hU₂ (f : D) : MemLp (U f) 2 ν := (hU f).2.1
  have hstrong (f : D) := (hU f).2.2.1
  have hpoint (f : D) (p : TodaState N × ℝ) :
      Tendsto (fun α : Positive => sliceTransform N f α (hi f α α.property) p)
        regulator (𝓝 (U f p)) := (hU f).2.2.2.1 p
  have hnorm (f : D) : ‖(hU₂ f).toLp (U f)‖ = ‖(hF₂ f).toLp f.val‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, (hU f).2.2.2.2.2]
  let A : D →ₗ[ℂ] G :=
    { toFun := fun f => ⟨(hU₂ f).toLp (U f), toLp_permutation_fixed (hU₂ f)
        (fun σ p => (hU f).2.2.2.2.1 σ p.1 p.2)⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        have he (p : TodaState N × ℝ) : U (f + g) p = U f p + U g p := by
          refine tendsto_nhds_unique (hpoint (f + g) p)
            (((hpoint f p).add (hpoint g p)).congr' (.of_forall fun α => ?_))
          have hadd (a : TodaState (N + 1)) :
              sliceIntegrand N (f + g : D) α p.1 p.2 a =
                sliceIntegrand N f α p.1 p.2 a + sliceIntegrand N g α p.1 p.2 a := by
            simp only [sliceIntegrand, Submodule.coe_add, Pi.add_apply, mul_add, add_mul]
          simp only [sliceTransform, hadd,
            integral_add (hi f α α.property p.1 p.2) (hi g α α.property p.1 p.2)]
        exact ((hU₂ (f + g)).toLp_congr ((hU₂ f).add (hU₂ g)) (ae_of_all _ he)).trans
          (MemLp.toLp_add (hU₂ f) (hU₂ g))
      map_smul' := by
        intro c f
        apply Subtype.ext
        have he (p : TodaState N × ℝ) : U (c • f) p = c * U f p := by
          refine tendsto_nhds_unique (hpoint (c • f) p)
            (((hpoint f p).const_mul c).congr' (.of_forall fun α => ?_))
          have hmul (a : TodaState (N + 1)) :
              sliceIntegrand N (c • f : D) α p.1 p.2 a =
                c * sliceIntegrand N f α p.1 p.2 a := by
            simp only [sliceIntegrand, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [mul_left_comm _ c, mul_assoc c]
          simp only [sliceTransform, hmul, integral_const_mul]
        exact ((hU₂ (c • f)).toLp_congr ((hU₂ f).const_smul c) (ae_of_all _ he)).trans
          (MemLp.toLp_const_smul c (hU₂ f)) }
  exact ⟨A, hnorm, fun f => ⟨hi f, U f, hU₂ f, rfl, hstrong f⟩⟩

private theorem exists_slice_extension (N : ℕ) :
    ∃ T : upperSpace N →ₗᵢ[ℂ] lowerSpace N,
      ∀ (F : TodaState (N + 1) → ℂ), spectralTest (N + 1) F →
        ∀ (hF₂ : MemLp F 2 (sklyaninMeasure (N + 1))) (hf : hF₂.toLp F ∈ upperSpace N),
        ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w t,
            Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
          (U : TodaState N × ℝ → ℂ) (hU₂ : MemLp U 2 (spectralProduct N)),
          (T ⟨hF₂.toLp F, hf⟩ : Lp ℂ 2 (spectralProduct N)) = hU₂.toLp U ∧
          Tendsto (fun α : Positive =>
            eLpNorm (sliceTransform N F α (hi α α.property) - U) 2 (spectralProduct N))
            regulator (𝓝 0) := by
  obtain ⟨A, hnorm, hA⟩ := exists_slice_test_map N
  -- Extend the isometry by the density of the symmetric upper tests.
  let hd := dense_spectralTestEmbedding N
  let T := A.extendOfIsometry hd hnorm
  refine ⟨T, ?_⟩
  intro F hF hF₂ hf
  let f : spectralTests (N + 1) := ⟨F, hF⟩
  obtain ⟨hi, U, hU₂, he, hs⟩ := hA f
  have hTe : T (spectralTestEmbedding N f) = A f := A.extendOfIsometry_eq hd hnorm f
  exact ⟨hi, U, hU₂, (congrArg Subtype.val hTe).trans he, hs⟩

private theorem upperSpace_inner_ext {N : ℕ} {u v : upperSpace N}
    (h : ∀ (F : TodaState (N + 1) → ℂ), spectralTest (N + 1) F →
      ∀ (hF₂ : MemLp F 2 (sklyaninMeasure (N + 1))) (hf : hF₂.toLp F ∈ upperSpace N),
        ⟪u, (⟨hF₂.toLp F, hf⟩ : upperSpace N)⟫_ℂ =
          ⟪v, (⟨hF₂.toLp F, hf⟩ : upperSpace N)⟫_ℂ) : u = v := by
  apply ext_inner_right ℂ
  refine (dense_spectralTestEmbedding N).induction ?_
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
  rintro _ ⟨f, rfl⟩
  exact h f f.property (spectralTest_memLp f.property) (spectralTestEmbedding N f).property

private theorem adjoint_norm_on_product_test (N : ℕ) (T : upperSpace N →ₗᵢ[ℂ] lowerSpace N)
    (hT : ∀ (F : TodaState (N + 1) → ℂ), spectralTest (N + 1) F →
      ∀ (hF₂ : MemLp F 2 (sklyaninMeasure (N + 1))) (hf : hF₂.toLp F ∈ upperSpace N),
      ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w t,
          Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
        (U : TodaState N × ℝ → ℂ) (hU₂ : MemLp U 2 (spectralProduct N)),
        (T ⟨hF₂.toLp F, hf⟩ : Lp ℂ 2 (spectralProduct N)) = hU₂.toLp U ∧
        Tendsto (fun α : Positive =>
          eLpNorm (sliceTransform N F α (hi α α.property) - U) 2 (spectralProduct N))
          regulator (𝓝 0))
    (R : TodaState N × ℝ → ℂ) (hR : productTest N R)
    (hR₂ : MemLp R 2 (spectralProduct N)) (hr : hR₂.toLp R ∈ lowerSpace N) :
    ‖T.toContinuousLinearMap.adjoint ⟨hR₂.toLp R, hr⟩‖ = ‖(⟨hR₂.toLp R, hr⟩ : lowerSpace N)‖ := by
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let E := upperSpace N
  let G := lowerSpace N
  let B := T.toContinuousLinearMap
  -- Identify the adjoint on a product test from its pairings with the upper tests.
  let r : G := ⟨hR₂.toLp R, hr⟩
  obtain ⟨hj, J, hJlim, hJsym, hJ₂, hJn⟩ :=
    j_boundary_isometry N (fun p => R (p.1, -p.2)) (productTest_timeReflection hR)
  let j : E := ⟨hJ₂.toLp J, toLp_permutation_fixed hJ₂ hJsym⟩
  have hTestPair (F : TodaState (N + 1) → ℂ) (hF : spectralTest (N + 1) F)
      (hF₂ : MemLp F 2 μ) (hf : hF₂.toLp F ∈ E) :
      ⟪B.adjoint r, (⟨hF₂.toLp F, hf⟩ : E)⟫_ℂ = ⟪j, (⟨hF₂.toLp F, hf⟩ : E)⟫_ℂ := by
    obtain ⟨hi, U, hU₂, he, hs⟩ := hT F hF hF₂ hf
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪hR₂.toLp R, (T ⟨hF₂.toLp F, hf⟩ : Lp ℂ 2 ν)⟫_ℂ =
      ⟪hJ₂.toLp J, hF₂.toLp F⟫_ℂ
    rw [he, inner_toLp_eq_pairing, inner_toLp_eq_pairing]
    exact (slice_j_adjoint_test N F R hF hR U J hi hj hs hJlim hU₂ hJ₂).2.2
  have hadjoint : B.adjoint r = j := upperSpace_inner_ext hTestPair
  change ‖B.adjoint r‖ = ‖r‖
  rw [hadjoint]
  change ‖hJ₂.toLp J‖ = ‖hR₂.toLp R‖
  rw [Lp.norm_toLp, Lp.norm_toLp, hJn]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hR₂.aestronglyMeasurable
    (timeReflection_preserving N))

/-- Extension of Astra (26) by density, with (S) unitary between the two symmetric spaces. -/
theorem slice_unitary (N : ℕ) :
    ∃ S : Lp ℂ 2 (sklyaninMeasure (N + 1)) →L[ℂ] Lp ℂ 2 (spectralProduct N),
      (∀ F, SymmetricLp (N + 1) F → SymmetricProductLp N (S F) ∧ ‖S F‖ = ‖F‖) ∧
      (∀ R, SymmetricProductLp N R → ∃ F, SymmetricLp (N + 1) F ∧ S F = R) ∧
      ∀ (F : TodaState (N + 1) → ℂ), (hF : spectralTest (N + 1) F) →
        ∀ hF₂ : MemLp F 2 (sklyaninMeasure (N + 1)),
        ∃ hi : ∀ α : ℝ, 0 < α → ∀ w t,
          Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)),
        Tendsto (fun α : {r : ℝ // 0 < r} =>
          eLpNorm (sliceTransform N F α (hi α α.property) - (S (hF₂.toLp F) : _ → ℂ))
            2 (spectralProduct N))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  let μ := sklyaninMeasure (N + 1)
  let ν := spectralProduct N
  let : IsLocallyFiniteMeasure μ := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure (sklyaninMeasure N) := sklyanin_locallyFinite _
  let : IsLocallyFiniteMeasure ν := by unfold ν spectralProduct; infer_instance
  let E := upperSpace N
  let G := lowerSpace N
  obtain ⟨T, hT⟩ := exists_slice_extension N
  let B := T.toContinuousLinearMap
  -- Density extends the adjoint norm identity. An isometric adjoint gives a right inverse.
  have hadjoint_norm (r : G) : ‖B.adjoint r‖ = ‖r‖ := by
    obtain ⟨g, hg, hg_lim⟩ := (symmetric_test_density N).2 r (Lp.memLp (r : Lp ℂ 2 ν))
      (mem_lowerSpace.mp r.property)
    have hg₂ (k : ℕ) : MemLp (g k) 2 ν :=
      (hg k).2.1.continuous.memLp_of_hasCompactSupport (hg k).1
    let rTest (k : ℕ) : G := ⟨(hg₂ k).toLp (g k),
      toLp_permutation_fixed (hg₂ k) (fun σ p => (hg k).2.2 σ p.1 p.2)⟩
    have ht : Tendsto rTest atTop (𝓝 r) :=
      tendsto_subtype_rng.mpr (tendsto_test_classes hg₂ hg_lim)
    exact (isClosed_eq (continuous_norm.comp B.adjoint.continuous) continuous_norm).mem_of_tendsto
      ht (.of_forall fun k => adjoint_norm_on_product_test N T hT (g k) (hg k) (hg₂ k) (rTest k).property)
  have hRight : B ∘L B.adjoint = 1 := by
    have hI : Isometry B.adjoint := AddMonoidHomClass.isometry_of_norm _ hadjoint_norm
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (ContinuousLinearMap.isometry_iff_adjoint_comp_self B.adjoint).mp hI
  -- Project the ambient domain onto the symmetric subspace to obtain the stated map.
  let S := G.subtypeL ∘L B ∘L E.orthogonalProjectionOnto
  have hS (f : E) : S f = (T f : Lp ℂ 2 ν) := by
    change (B (E.orthogonalProjectionOnto f) : Lp ℂ 2 ν) = _
    rw [E.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · intro F hFs
    let f : E := ⟨F, mem_upperSpace.mpr hFs⟩
    change SymmetricProductLp N (S f) ∧ ‖S f‖ = ‖(f : Lp ℂ 2 μ)‖
    rw [hS]
    exact ⟨mem_lowerSpace.mp (T f).property, T.norm_map f⟩
  · intro R hRs
    let r : G := ⟨R, mem_lowerSpace.mpr hRs⟩
    let f := B.adjoint r
    have he : T f = r := congrArg (fun L : G →L[ℂ] G => L r) hRight
    exact ⟨f, mem_upperSpace.mp f.property, (hS f).trans (congrArg Subtype.val he)⟩
  · intro F hFs hFL
    let f : E := ⟨hFL.toLp F, toLp_permutation_fixed hFL hFs.2.2⟩
    obtain ⟨hi, U, hU₂, he, hs⟩ := hT F hFs hFL f.property
    refine ⟨hi, ?_⟩
    change Tendsto (fun α : Positive => eLpNorm (sliceTransform N F α (hi α α.property) -
      ⇑(S f)) 2 ν) regulator (𝓝 0)
    rw [hS f, he]
    refine hs.congr' (.of_forall fun α => ?_)
    exact eLpNorm_congr_ae (ae_eq_rfl.sub hU₂.coeFn_toLp.symm)

end

end PathLaws.Whittaker
