module

public import KPZErgodicity.Main.Companions.Tuple.MarginalSlopes
public import KPZErgodicity.Main.Provider.RealizationTransfer.ErgodicTupleClassification
public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarEqBrownianOfSpatialInvariance
import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarEqBrownianOfEqualSlopes
import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory Filter AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

variable {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)

/-- Projection step for `inv-n.9` and `KPZinv-n.9` (1230, 1333).
A full tuple event concerning one coordinate holds under the marginal, even
when measurability of the predicate itself has not been established. -/
theorem marginal_ae {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} (ν : Measure (Fin m → X))
    [IsFiniteMeasure ν] (i : Fin m) {p : X → Prop} (h : ∀ᵐ q ∂ν, p (q i)) :
    ∀ᵐ x ∂ν.map (fun q => q i), p x := by
  -- Approximate a measurable full subset from inside by compact sets.
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [ae_iff]
  by_contra hn
  obtain ⟨K, hK, hcompact, hlt⟩ := hN.compl.exists_isCompact_sdiff_lt
    (measure_ne_top ν _) hn
  -- The compact image is measurable and entirely inside the good marginal event.
  let f : (Fin m → X) → X := fun q => q i
  have him := (hcompact.image (continuous_apply i)).measurableSet
  have hbound : ν (f ⁻¹' (f '' K)ᶜ) ≤ ν (Nᶜ \ K) := by
    apply measure_mono_ae
    have hout : ∀ᵐ q ∂ν, q ∉ N :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hz)
    filter_upwards [hout] with q hq hbad
    exact ⟨hq, fun hk => hbad ⟨q, hk, rfl⟩⟩
  refine (not_le_of_gt hlt) ((measure_mono (t := (f '' K)ᶜ) ?_).trans ?_)
  · rintro _ hx ⟨q, hq, rfl⟩
    exact hK hq (hsub hx)
  · rw [Measure.map_apply (measurable_pi_apply i) him.compl]
    exact hbound

private theorem marginal_ne_cemetery {m : ℕ} (ν : Measure (RadonTuple m)) (i : Fin m)
    (hc : ν {q | q i = cemeteryClass} = 0) :
    (ν.map fun q => q i) ≠ Measure.dirac cemeteryClass := by
  -- Evaluate both laws on the cemetery singleton.
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  have hz : (ν.map fun q => q i) {cemeteryClass} = 0 :=
    (Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)).trans hc
  intro he
  rw [he, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hz
  exact one_ne_zero hz

include hZ hB hQ

/-- Coupling uniqueness from `thm:inv-n` (1218–1243), parallel to the introduction
(83–85). Prescribing the exponential Brownian class marginals identifies the full
ergodic stationary law with the common Busemann tuple at time zero. -/
theorem ergodic_tuple_brownian_coupling_unique :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ S : QuotientEvolution Ω, IsSols Z S ∧
    ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
      is_ergodic_tuple_initial A.probability S ν →
      ∀ lam : Fin n → ℝ, (∀ i, (ν.map fun q => q i) = brownianClassLaw Q (lam i)) →
        ν = densityClassLaw (L lam) 0 := by
  obtain ⟨hm, hd, hfull, S, hS, htuple⟩ :=
    ergodic_tuple_classification_provider A Z hZ B hB n
  refine ⟨hm, hd, hfull, S, hS, ?_⟩
  intro ν hν herg lam hmarg
  -- Brownian profiles live on the continuous slice, which excludes the cemetery.
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  have hc (i : Fin n) : ν {q | q i = cemeteryClass} = 0 := by
    have he : continuousStateClass ⁻¹' {cemeteryClass} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr continuousStateClass_ne_cemeteryClass
    change ν ((fun q => q i) ⁻¹' {cemeteryClass}) = 0
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      hmarg, brownianClassLaw, Measure.map_apply continuous_continuousStateClass.measurable
      (measurableSet_singleton _), he, measure_empty]
  let : IsProbabilityMeasure ν := hν
  obtain ⟨_, am, ap, _, hs, hclass⟩ := htuple ν hν herg hc
  -- Push each deterministic slope event to its prescribed marginal.
  have hid (i : Fin n) : am i = lam i ∧ ap i = lam i := by
    apply brownian_class_determines_slopes Q hQ
    rw [← hmarg i]
    apply marginal_ae ν i
    exact hs.mono fun _ h => h i
  -- Equal slopes satisfy the classification alternative even at zero.
  have halt (i : Fin n) : am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0 := by
    rw [(hid i).1, (hid i).2]
    by_cases hz : lam i = 0
    · exact Or.inr ⟨hz, hz⟩
    · exact Or.inl fun he => hz (by linarith only [he])
  rw [← show am = lam from funext fun i => (hid i).1]
  exact (hclass halt).2

/-- Equal logarithmic slopes in each coordinate give Brownian marginals and
one joint law. This is the omitted tuple form of `cor:erg.i` after `thm:inv-n`
(1218–1243), using `inv-n.iib`. -/
theorem ergodic_tuple_eq_brownian_of_equal_slopes :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ S : QuotientEvolution Ω, IsSols Z S ∧
    ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
      is_ergodic_tuple_initial A.probability S ν →
      ∀ lam : Fin n → ℝ, (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (lam i) (lam i)) →
        (∀ i, (ν.map fun q => q i) = brownianClassLaw Q (lam i)) ∧
        ν = densityClassLaw (L lam) 0 := by
  obtain ⟨hm, hd, hfull, S, hS, htuple⟩ :=
    ergodic_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ
  let M := A.sheModel Z hZ
  let : IsProbabilityMeasure A.probability := M.isProbability
  obtain ⟨U, hU, _, hequal⟩ := ergodic_scalar_eq_brownian_of_equal_slopes_provider M Q hQ
  -- Both classifiers read the unique graph of the given Green field.
  have he : U = S := by
    funext ω st q
    exact (hU ω st q _).mp ((hS.1 ω st q _).mpr rfl)
  subst U
  refine ⟨hm, hd, hfull, S, hS, ?_⟩
  intro ν hν herg lam hs
  let : IsProbabilityMeasure ν := hν
  have hmarg (i : Fin n) : (ν.map fun q => q i) = brownianClassLaw Q (lam i) := by
    let μ := ν.map fun q => q i
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr hν
    have hcoord := ergodic_tuple_initial_coordinate S hS.2 herg i
    -- The equal-slope event already supplies a continuous representative.
    have hne : μ ≠ Measure.dirac cemeteryClass := by
      apply marginal_ne_cemetery ν i
      refine measure_mono_null ?_ (ae_iff.mp hs)
      intro q he hq
      obtain ⟨f, hf⟩ := (hq i).1
      exact continuousStateClass_ne_cemeteryClass f (hf.trans he)
    -- Project the slope event and apply the equal-slope marginal corollary.
    let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
    exact hequal μ inferInstance hcoord hne (lam i) (marginal_ae ν i (hs.mono fun _ h => h i))
  exact ⟨hmarg, htuple ν hν herg lam hmarg⟩

/-- The spatial translation alternative of `cor:erg.ii` for `thm:inv-n` (1218–1243).
A common nonzero shift gives equal slopes, Brownian marginals and the joint
Busemann law. -/
theorem ergodic_tuple_eq_brownian_of_spatial_invariance :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ T : ℝ → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
      (∀ a q q', is_class_spatial_shift a q q' ↔ T a q = q') ∧
      (∀ a, Measurable (T a)) ∧
    ∃ S : QuotientEvolution Ω, IsSols Z S ∧
    ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
      is_ergodic_tuple_initial A.probability S ν →
      (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
      (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (fun q i => T a (q i)) ν ν) →
      ∃ lam : Fin n → ℝ, (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (lam i) (lam i)) ∧
        (∀ i, (ν.map fun q => q i) = brownianClassLaw Q (lam i)) ∧
        ν = densityClassLaw (L lam) 0 := by
  obtain ⟨hm, hd, hfull, S, hS, htuple⟩ :=
    ergodic_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ
  let M := A.sheModel Z hZ
  let : IsProbabilityMeasure A.probability := M.isProbability
  obtain ⟨T, hT, ht, U, hU, _, hspatial⟩ :=
    ergodic_scalar_eq_brownian_of_spatial_invariance_provider M Q hQ
  -- The shift corollary and the joint classifier use the same quotient evolution.
  have he : U = S := by
    funext ω st q
    exact (hU ω st q _).mp ((hS.1 ω st q _).mpr rfl)
  subst U
  refine ⟨hm, hd, hfull, T, hT, ht, S, hS, ?_⟩
  rintro ν hν herg hc ⟨a, ha, hshift⟩
  let : IsProbabilityMeasure ν := hν
  have hcoordLaw (i : Fin n) : ∃ r : ℝ,
      (∀ᵐ q ∂ν, has_class_log_slopes (q i) r r) ∧
      (ν.map fun q => q i) = brownianClassLaw Q r := by
    let μ := ν.map fun q => q i
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr hν
    have hcoord := ergodic_tuple_initial_coordinate S hS.2 herg i
    have hne := marginal_ne_cemetery ν i (hc i)
    -- Project the same translation along evaluation, which intertwines the shifts.
    have hp : MeasurePreserving (T a) μ μ :=
      ErgodicTheory.measurePreserving_ae_factor ν _ _ (fun q => q i) hshift (ht a)
        (measurable_pi_apply i) (ae_of_all _ fun _ => rfl)
    obtain ⟨r, hs, hlaw⟩ := hspatial μ inferInstance hcoord hne ⟨a, ha, hp⟩
    exact ⟨r, ae_of_ae_map (measurable_pi_apply i).aemeasurable hs, hlaw⟩
  -- Assemble the deterministic drifts and apply uniqueness to the original coupling.
  choose lam hs hmarg using hcoordLaw
  exact ⟨lam, ae_all_iff.mpr hs, hmarg, htuple ν hν herg lam hmarg⟩

end KPZErgodicity.RealizationTransfer

end
