module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassSpatialShift
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarClassification
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
import GreensCDRP.Bridge.Provider.FiniteDimIncrementLawAux
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import PathLaws.Measure.WeakLimitMapEquality

@[expose] public section

namespace KPZErgodicity

open AppendixD AppendixCExtension MeasureTheory Filter Topology
open scoped Topology ENNReal NNReal CompactlySupported

private def translate (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x - a
  invFun x := x + a
  left_inv x := sub_add_cancel x a
  right_inv x := add_sub_cancel_right x a
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

private noncomputable def translateMeasure (a : ℝ) (μ : FullSupportMeasure) :
    FullSupportMeasure := by
  letI : IsFiniteMeasureOnCompacts μ.1.1 := μ.1.2
  let e := translate a
  letI : μ.1.1.IsOpenPosMeasure := ⟨by
    rintro U hU ⟨x, hx⟩
    have hs : x ∈ μ.1.1.support := by rw [μ.2]; exact Set.mem_univ x
    exact ((Measure.mem_support_iff_forall x).mp hs U (hU.mem_nhds hx)).ne'⟩
  -- Translation is a homeomorphism, so compact finiteness and full support persist.
  letI := e.continuous.isOpenPosMeasure_map (μ := μ.1.1) e.surjective
  exact ⟨⟨μ.1.1.map e, Measure.IsFiniteMeasureOnCompacts.map μ.1.1 e⟩, Measure.support_eq_univ⟩

private theorem radonState_of_fullSupport (μ : FullSupportMeasure) :
    radonState μ.1.1 = Sum.inl μ := by
  unfold radonState
  rw [dite_eq_left ⟨μ.1.2, μ.2⟩]

private theorem radonSpatialShift_inl (a : ℝ) (μ : FullSupportMeasure) :
    radonSpatialShift a (Sum.inl μ) = Sum.inl (translateMeasure a μ) :=
  radonState_of_fullSupport (translateMeasure a μ)

private theorem continuous_radonSpatialShift (a : ℝ) :
    Continuous (radonSpatialShift a) := by
  let : TopologicalSpace PositiveRadonMeasure := vagueTopology
  let : TopologicalSpace FullSupportMeasure := fullSupportTopology
  have htranslate : Continuous (translateMeasure a) := by
    apply continuous_induced_rng.mpr
    apply continuous_iInf_rng.mpr
    intro ψ
    apply continuous_induced_rng.mpr
    -- A translated compact test is again a compact test.
    let φ := ψ.comp (translate a).toCocompactMap
    have htest (μ : FullSupportMeasure) :
        (testIntegral (translateMeasure a μ).1 ψ).1 = (testIntegral μ.1 φ).1 :=
      integral_map (translate a).measurable.aemeasurable ψ.continuous.aestronglyMeasurable
    change Continuous (fun μ : FullSupportMeasure => (testIntegral (translateMeasure a μ).1 ψ).1)
    simp_rw [htest]
    have hφ : Continuous[vagueTopology, _] (fun μ => (testIntegral μ φ).1) :=
      continuous_iInf_dom (i := φ) continuous_induced_dom
    exact hφ.comp (continuous_induced_dom : Continuous (Subtype.val : FullSupportMeasure → _))
  apply continuous_sum_dom.mpr
  constructor
  · simpa only [Function.comp_def, radonSpatialShift_inl] using continuous_inl.comp htranslate
  · exact continuous_const

private theorem radonSpatialShift_scaling (a : ℝ) (f g : Radon)
    (h : radonScaling f g) : radonScaling (radonSpatialShift a f) (radonSpatialShift a g) := by
  cases f with
  | inl μ =>
    cases g with
    | inl ν =>
      rw [radonSpatialShift_inl, radonSpatialShift_inl]
      obtain ⟨c, hc, he⟩ := h
      refine ⟨c, hc, ?_⟩
      change μ.1.1.map (translate a) = c • ν.1.1.map (translate a)
      rw [he, Measure.map_smul _ (translate a).measurable.aemeasurable]
    | inr u => exact h.elim
  | inr u =>
    cases g with
    | inl μ => exact h.elim
    | inr v => trivial

private noncomputable def classSpatialShift (a : ℝ) : RadonQuotient → RadonQuotient :=
  Quotient.map (radonSpatialShift a) (fun f g => radonSpatialShift_scaling a f g)

private theorem classSpatialShift_projection (a : ℝ) (f : Radon) :
    classSpatialShift a (quotientProjection f) = quotientProjection (radonSpatialShift a f) :=
  rfl

private theorem is_class_spatial_shift_iff (a : ℝ) (q q' : RadonQuotient) :
    is_class_spatial_shift a q q' ↔ classSpatialShift a q = q' := by
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact hf
  · induction q using Quotient.inductionOn with
    | _ f => exact fun h => ⟨f, rfl, h⟩

private theorem measurable_classSpatialShift (a : ℝ) : Measurable (classSpatialShift a) := by
  apply Continuous.measurable
  apply continuous_coinduced_dom.mpr
  exact continuous_coinduced_rng.comp (continuous_radonSpatialShift a)

private theorem classSpatialShift_zero (q : RadonQuotient) : classSpatialShift 0 q = q := by
  induction q using Quotient.inductionOn with
  | _ f =>
    change classSpatialShift 0 (quotientProjection f) = quotientProjection f
    rw [classSpatialShift_projection]
    cases f with
    | inl μ =>
      rw [radonSpatialShift_inl]
      congr 2
      apply Subtype.ext
      apply Subtype.ext
      change μ.1.1.map (fun x : ℝ => x - 0) = μ.1.1
      simp only [sub_zero, Measure.map_id']
    | inr u =>
      cases u
      rfl

private theorem classSpatialShift_add (a b : ℝ) (q : RadonQuotient) :
    classSpatialShift (a + b) q = classSpatialShift a (classSpatialShift b q) := by
  induction q using Quotient.inductionOn with
  | _ f =>
    change classSpatialShift (a + b) (quotientProjection f) =
      classSpatialShift a (classSpatialShift b (quotientProjection f))
    simp only [classSpatialShift_projection]
    cases f with
    | inl μ =>
      simp only [radonSpatialShift_inl]
      congr 2
      apply Subtype.ext
      apply Subtype.ext
      change μ.1.1.map (translate (a + b)) = (μ.1.1.map (translate b)).map (translate a)
      rw [Measure.map_map (translate a).measurable (translate b).measurable]
      congr 1
      funext x
      change x - (a + b) = x - b - a
      ring
    | inr u => rfl

private theorem translate_density (a : ℝ) (f : Profile) :
    (density f).map (translate a) =
      volume.withDensity (fun x => ENNReal.ofReal (f.1 (x + a))) := by
  let e := translate a
  have he : (volume : Measure ℝ).map e = volume := by
    change (volume : Measure ℝ).map (fun x => x - a) = volume
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-a)).map_eq
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (f.1 (x + a))) :=
    (f.2.1.comp (continuous_id.add continuous_const)).measurable.ennreal_ofReal
  apply GreensCDRP.bridge_map_withDensity volume volume e ⟨e.measurable, he⟩
    (fun x => ENNReal.ofReal (f.1 x)) _ hf
  intro x
  simp [e, translate]

private theorem log_state_spatial_shift (a : ℝ) (f g : State)
    (h : classSpatialShift a (continuousStateClass f) = continuousStateClass g) (x : ℝ) :
    Real.log (g.1.1 x) = Real.log (f.1.1 (x + a)) - Real.log (f.1.1 a) := by
  -- Quotient equality gives proportional densities, and the pinned value fixes the multiplier.
  simp only [continuousStateClass, radonState_density, classSpatialShift_projection,
    radonSpatialShift_inl] at h
  obtain ⟨c, _, hscale⟩ := Quotient.exact h
  change (density f.1).map (translate a) = c • density g.1 at hscale
  have hg : Continuous (fun y => (c : ℝ) * g.1.1 y) := continuous_const.mul g.1.2.1
  have hf : Continuous (fun y : ℝ => f.1.1 (y + a)) :=
    f.1.2.1.comp (continuous_id.add continuous_const)
  have hsmul : c • density g.1 =
      volume.withDensity (fun y => ENNReal.ofReal ((c : ℝ) * g.1.1 y)) := by
    change (c : ℝ≥0∞) •
      (volume.withDensity (fun y => ENNReal.ofReal (g.1.1 y))) = _
    rw [← withDensity_smul (c : ℝ≥0∞) g.1.2.1.measurable.ennreal_ofReal]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [translate_density, hsmul] at hscale
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp hscale
  have hreal : (fun y : ℝ => f.1.1 (y + a)) =ᵐ[volume] fun y => (c : ℝ) * g.1.1 y := by
    filter_upwards [hae] with y hy
    simpa only [ENNReal.toReal_ofReal (f.1.2.2.1 (y + a)).le,
      ENNReal.toReal_ofReal (mul_nonneg c.coe_nonneg (g.1.2.2.1 y).le)]
      using congrArg ENNReal.toReal hy
  have hpoint := congrFun (Measure.eq_of_ae_eq hreal hf hg)
  have hcval : (c : ℝ) = f.1.1 a := by simpa only [zero_add, g.2, mul_one] using (hpoint 0).symm
  rw [hpoint x, hcval, Real.log_mul (f.1.2.2.1 a).ne' (g.1.2.2.1 x).ne', add_sub_cancel_left]

private theorem measurePreserving_classSpatialShift_nat
    {a : ℝ} {ν : Measure RadonQuotient} (ha : MeasurePreserving (classSpatialShift a) ν ν) :
    ∀ n : ℕ, MeasurePreserving (classSpatialShift ((n : ℝ) * a)) ν ν := by
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, show classSpatialShift 0 = id from funext classSpatialShift_zero]
    exact MeasurePreserving.id ν
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (funext (classSpatialShift_add ((n : ℝ) * a) a)).symm ▸ ih.comp ha

private theorem equal_log_slopes_of_classSpatialShift
    {ν : Measure RadonQuotient} [IsProbabilityMeasure ν] {a am ap : ℝ} (ha : 0 < a)
    (hshift : MeasurePreserving (classSpatialShift a) ν ν)
    (hslopes : ∀ᵐ q ∂ν, has_class_log_slopes q am ap) : am = ap := by
  let : PolishSpace State := normalized_profile_polish.1
  let : PolishSpace RadonQuotient := radon_state_spaces_borel_provider.1
  have he := continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
  have hEval (x : ℝ) : Measurable (fun f : State => Real.log (f.1.1 x)) :=
    Real.measurable_log.comp
      (continuous_profile_value_provider.comp (continuous_subtype_val.prodMk continuous_const)).measurable
  -- Extend evaluation measurably for the law comparison on the full quotient.
  choose L hL hLclass using fun x => he.exists_measurable_extend (hEval x) (fun _ => ⟨(0 : ℝ)⟩)
  have hread (x : ℝ) (f : State) : L x (continuousStateClass f) = Real.log (f.1.1 x) :=
    congrFun (hLclass x) f
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) * a
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrTop : Tendsto r atTop atTop := by
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const ha
  let X (n : ℕ) (q : RadonQuotient) := (r n)⁻¹ * L (r n) q
  let Y (n : ℕ) (q : RadonQuotient) := (-(r n))⁻¹ * L (-(r n)) q
  have hX (n : ℕ) : Measurable (X n) := measurable_const.mul (hL (r n))
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.mul (hL (-(r n)))
  have hpres (n : ℕ) : MeasurePreserving (classSpatialShift (r n)) ν ν := by
    simpa only [r, Nat.cast_succ] using measurePreserving_classSpatialShift_nat hshift (n + 1)
  -- Reanchor the forward increment at its right endpoint to obtain the backward increment.
  have hlaw (n : ℕ) : ν.map (X n) = ν.map (Y n) := by
    have hgood : ∀ᵐ q ∂ν, has_class_log_slopes (classSpatialShift (r n) q) am ap :=
      (hpres n).quasiMeasurePreserving.ae hslopes
    have hreanchor : X n =ᵐ[ν] Y n ∘ classSpatialShift (r n) := by
      filter_upwards [hslopes, hgood] with q hq hq'
      obtain ⟨f, hf⟩ := hq.1
      obtain ⟨g, hg⟩ := hq'.1
      have hclass : classSpatialShift (r n) (continuousStateClass f) = continuousStateClass g :=
        (congrArg (classSpatialShift (r n)) hf).trans hg.symm
      have hlog := log_state_spatial_shift (r n) f g hclass (-(r n))
      rw [neg_add_cancel, f.2, Real.log_one, zero_sub] at hlog
      change (r n)⁻¹ * L (r n) q = (-(r n))⁻¹ * L (-(r n)) (classSpatialShift (r n) q)
      rw [← hg, ← hf, hread, hread, hlog, inv_neg, neg_mul_neg]
    rw [Measure.map_congr hreanchor, ← Measure.map_map (hY n) (hpres n).measurable,
      (hpres n).map_eq]
  -- Apply the two almost sure slope limits along the positive and negative lattices.
  have hlimits : ∀ᵐ q ∂ν,
      Tendsto (fun n => X n q) atTop (𝓝 ap) ∧ Tendsto (fun n => Y n q) atTop (𝓝 am) := by
    filter_upwards [hslopes] with q hq
    obtain ⟨f, hf⟩ := hq.1
    have hnorm : normalize f.1 = f := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change f.1.1 x / f.1.1 0 = f.1.1 x
      rw [f.2, div_one]
    obtain ⟨hm, hp⟩ := hq.2 f.1 (by rwa [hnorm])
    have hplus : Tendsto (fun n => (⟨r n, hr n⟩ : Set.Ioi (0 : ℝ))) atTop
        (comap Subtype.val atTop) := tendsto_comap_iff.mpr hrTop
    have hminus : Tendsto (fun n => (⟨-(r n), neg_lt_zero.mpr (hr n)⟩ : Set.Iio (0 : ℝ))) atTop
        (comap Subtype.val atBot) := tendsto_comap_iff.mpr (tendsto_neg_atTop_atBot.comp hrTop)
    constructor
    · simpa only [X, ← hf, hread, Function.comp_def] using hp.comp hplus
    · simpa only [Y, ← hf, hread, Function.comp_def] using hm.comp hminus
  have hlaw' (n : ℕ) :
      (⟨ν.map (X n), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨ν.map (Y n), inferInstance⟩ := Subtype.ext (hlaw n)
  have hmap := map_eq_of_ae_tendsto_of_map_eq
    (⟨ν, inferInstance⟩ : ProbabilityMeasure RadonQuotient)
    (⟨ν, inferInstance⟩ : ProbabilityMeasure RadonQuotient)
    X Y (fun _ => ap) (fun _ => am) hX hY measurable_const measurable_const
    hlaw' (hlimits.mono fun _ h => h.1) (hlimits.mono fun _ h => h.2)
  -- Equality of the limiting Dirac laws identifies their slopes.
  have hmap_measure : (Measure.map (fun _ : RadonQuotient => ap) ν) =
      Measure.map (fun _ : RadonQuotient => am) ν :=
    congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) hmap
  simpa only [Measure.map_const, measure_univ, one_smul, dirac_eq_dirac_iff] using hmap_measure.symm

universe u

set_option linter.unusedVariables false in
/-- `cor:erg.ii`: `equal_log_slopes_of_classSpatialShift` derives the omitted implication
that a nonzero shift preserving the law forces its two slopes to agree. With that equality,
the final use of `thm:unique.ii` supplies the equal-slope implication of `cor:erg.i` and
identifies the law as Brownian. The scalar classification provider is from
KM-PROVE-MAIN-SCALAR-CLASS. -/
theorem ergodic_scalar_eq_brownian_of_spatial_invariance_provider_of_deps
    (h_ergodic_scalar_classification_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
        (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q),
        ∃ S : QuotientEvolution Ω,
          (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
            is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
            ν = Measure.dirac cemeteryClass ∨
              (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
                (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
                ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
                  am = ap ∧ ν = brownianClassLaw Q am)))
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ T : ℝ → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
      (∀ a q q', is_class_spatial_shift a q q' ↔ T a q = q') ∧
      (∀ a, Measurable (T a)) ∧ ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (T a) ν ν) →
        ∃ lam : ℝ, (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) ∧
          ν = brownianClassLaw Q lam := by
  -- Use the quotient action and the same evolution as scalar classification.
  refine ⟨classSpatialShift, is_class_spatial_shift_iff, measurable_classSpatialShift, ?_⟩
  obtain ⟨S, hgraph, hmeas, hclass⟩ := h_ergodic_scalar_classification_provider M Q hQ
  refine ⟨S, hgraph, hmeas, ?_⟩
  rintro ν hν herg hcem ⟨a, ha, hpres⟩
  let : IsProbabilityMeasure ν := hν
  obtain ⟨_, am, ap, _, hslopes, hbrownian⟩ := (hclass ν hν herg).resolve_left hcem
  -- Use the given shift if positive and its inverse if negative.
  have hpositive : ∃ b > 0, MeasurePreserving (classSpatialShift b) ν ν := by
    rcases lt_or_gt_of_ne ha with han | hap
    · refine ⟨-a, neg_pos.mpr han, measurable_classSpatialShift (-a), ?_⟩
      calc
        ν.map (classSpatialShift (-a)) = (ν.map (classSpatialShift a)).map (classSpatialShift (-a)) :=
          congrArg (Measure.map (classSpatialShift (-a))) hpres.map_eq.symm
        _ = ν := by
          rw [Measure.map_map (measurable_classSpatialShift (-a)) hpres.measurable]
          simp only [Function.comp_def, ← classSpatialShift_add, neg_add_cancel,
            classSpatialShift_zero, Measure.map_id']
    · exact ⟨a, hap, hpres⟩
  obtain ⟨b, hb, hpb⟩ := hpositive
  have hequal := equal_log_slopes_of_classSpatialShift hb hpb hslopes
  subst ap
  -- Equal slopes satisfy the classification alternative, including slope zero.
  have hid : am ≠ -am ∨ am = 0 ∧ am = 0 := by
    by_cases hzero : am = 0
    · exact Or.inr ⟨hzero, hzero⟩
    · exact Or.inl fun hop => hzero (by linarith only [hop])
  exact ⟨am, hslopes, (hbrownian hid).2⟩

/-- A nonzero spatial shift invariant ergodic scalar law is Brownian (`cor:erg.ii`). -/
theorem ergodic_scalar_eq_brownian_of_spatial_invariance_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ T : ℝ → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
      (∀ a q q', is_class_spatial_shift a q q' ↔ T a q = q') ∧
      (∀ a, Measurable (T a)) ∧ ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (T a) ν ν) →
        ∃ lam : ℝ, (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) ∧
          ν = brownianClassLaw Q lam := by
  exact ergodic_scalar_eq_brownian_of_spatial_invariance_provider_of_deps
    ergodic_scalar_classification_provider M Q hQ

end KPZErgodicity

end
