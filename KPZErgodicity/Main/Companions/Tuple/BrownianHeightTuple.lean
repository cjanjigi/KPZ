module

public import KPZErgodicity.Main.Companions.Tuple.BrownianTuple
public import KPZErgodicity.Main.Companions.Tuple.HeightMarginal
public import KPZErgodicity.Main.Provider.HeightClassification.ErgodicHeightEqBrownianOfSpatialInvariance
import KPZErgodicity.Main.Provider.HeightClassification.ErgodicHeightEqBrownianOfEqualSlopes
import KPZErgodicity.Main.State.QuotientReadouts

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

-- The exp/log identification gives the topology needed for compact approximation.
private theorem polish_height_state : PolishSpace HeightState := by
  let : PolishSpace State := normalized_profile_polish.1
  obtain ⟨_, _, _, _, hleft, hright, hexp, hlog⟩ := exp_log_homeomorphisms_provider
  let e : HeightState ≃ₜ State :=
    ⟨⟨expHeightState, logDensityState, hleft, hright⟩, hexp, hlog⟩
  exact e.isClosedEmbedding.polishSpace

include hZ hB hQ

/-- Coupling uniqueness from the introduction (83–85) and `thm:KPZinv-n`
(1321–1345). Every jointly ergodic stationary coupling with the given Brownian
marginals has the joint time-zero law of the same Busemann process. -/
theorem ergodic_height_tuple_brownian_coupling_unique :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    let M := A.sheModel Z hZ
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      is_ergodic_height_tuple_initial M ν →
      ∀ lam : Fin n → ℝ, (∀ i, (ν.map fun h => h i) = brownianHeightLaw Q (lam i)) →
        ν = heightClassLaw (heightPathLaw (L lam)) 0 := by
  obtain ⟨hm, hd, hfull, htuple⟩ :=
    ergodic_height_tuple_classification_provider A Z hZ B hB n
  refine ⟨hm, hd, hfull, ?_⟩
  intro _ ν hν herg lam hmarg
  let : IsProbabilityMeasure ν := hν
  obtain ⟨am, ap, _, hs, hclass⟩ := htuple ν hν herg
  -- Each prescribed height law fixes the two deterministic limits of its coordinate.
  let : PolishSpace HeightState := polish_height_state
  have hid (i : Fin n) : am i = lam i ∧ ap i = lam i := by
    apply brownian_height_determines_slopes Q hQ
    rw [← hmarg i]
    exact marginal_ae ν i (hs.mono fun _ h => h i)
  -- Equal slopes satisfy the classification alternative even at zero.
  have halt (i : Fin n) : am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0 := by
    rw [(hid i).1, (hid i).2]
    by_cases hz : lam i = 0
    · exact Or.inr ⟨hz, hz⟩
    · exact Or.inl fun he => hz (by linarith only [he])
  rw [← show am = lam from funext fun i => (hid i).1]
  exact (hclass halt).2

/-- Equal slopes in `KPZinv-n.9` identify every Brownian marginal and the
joint Busemann height law. This is the omitted tuple form of `cor:KPZPerg.i` derived
from `thm:KPZinv-n` (1321–1345). -/
theorem ergodic_height_tuple_eq_brownian_of_equal_slopes :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    let M := A.sheModel Z hZ
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      is_ergodic_height_tuple_initial M ν →
      ∀ lam : Fin n → ℝ, (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (lam i) (lam i)) →
        (∀ i, (ν.map fun h => h i) = brownianHeightLaw Q (lam i)) ∧
        ν = heightClassLaw (heightPathLaw (L lam)) 0 := by
  obtain ⟨hm, hd, hfull, htuple⟩ :=
    ergodic_height_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ
  refine ⟨hm, hd, hfull, ?_⟩
  intro M ν hν herg lam hs
  let : IsProbabilityMeasure ν := hν
  let : PolishSpace HeightState := polish_height_state
  have hmarg (i : Fin n) : (ν.map fun h => h i) = brownianHeightLaw Q (lam i) := by
    let μ := ν.map fun h => h i
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr hν
    have hcoord := ergodic_height_tuple_initial_coordinate M herg i
    -- The coordinate process is stationary and inherits the given slope event.
    exact ergodic_height_eq_brownian_of_equal_slopes_provider M Q hQ μ hcoord.1 hcoord
      (lam i) (marginal_ae ν i (hs.mono fun _ h => h i))
  exact ⟨hmarg, htuple ν hν herg lam hmarg⟩

/-- A common nonzero translation gives equal slopes, Brownian marginals and
the joint Busemann law. This is the tuple extension of `cor:KPZerg.ii`
from `thm:KPZinv-n` (1321–1345). -/
theorem ergodic_height_tuple_eq_brownian_of_spatial_invariance :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let L lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    let M := A.sheModel Z hZ
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      is_ergodic_height_tuple_initial M ν →
      (∃ a : ℝ, a ≠ 0 ∧ ∃ T : HeightState → HeightState,
        (∀ h h', is_class_spatial_shift a (heightStateClass h) (heightStateClass h') ↔ T h = h') ∧
        MeasurePreserving (fun h i => T (h i)) ν ν) →
      ∃ lam : Fin n → ℝ, (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (lam i) (lam i)) ∧
        (∀ i, (ν.map fun h => h i) = brownianHeightLaw Q (lam i)) ∧
        ν = heightClassLaw (heightPathLaw (L lam)) 0 := by
  obtain ⟨hm, hd, hfull, htuple⟩ :=
    ergodic_height_tuple_brownian_coupling_unique A Z hZ B hB n Q hQ
  refine ⟨hm, hd, hfull, ?_⟩
  intro M ν hν herg hshift
  obtain ⟨a, ha, T, hT, hp⟩ := hshift
  let : IsProbabilityMeasure ν := hν
  have hcoordLaw (i : Fin n) : ∃ r : ℝ,
      (∀ᵐ h ∂ν, has_height_slopes (h i) r r) ∧
      (ν.map fun h => h i) = brownianHeightLaw Q r := by
    let μ := ν.map fun h => h i
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr hν
    have hcoord := ergodic_height_tuple_initial_coordinate M herg i
    -- A diagonal shift induces the same measure-preserving shift on the marginal.
    have ht : Measurable T := by
      have hdiag : Measurable (fun h : HeightState => fun _ : Fin n => h) :=
        Measurable.of_eval fun _ => measurable_id
      exact (measurable_pi_apply i).comp (hp.measurable.comp hdiag)
    have hpres : MeasurePreserving T μ μ :=
      ErgodicTheory.measurePreserving_ae_factor ν _ _ (fun h => h i) hp ht
        (measurable_pi_apply i) (ae_of_all _ fun _ => rfl)
    obtain ⟨r, hs, hlaw⟩ := ergodic_height_eq_brownian_of_spatial_invariance_provider
      M Q hQ μ hcoord.1 hcoord ⟨a, ha, T, hT, hpres⟩
    exact ⟨r, ae_of_ae_map (measurable_pi_apply i).aemeasurable hs, hlaw⟩
  -- Choose the drifts together and identify the entire coupling with a single law.
  choose lam hs hmarg using hcoordLaw
  exact ⟨lam, ae_all_iff.mpr hs, hmarg, htuple ν hν herg lam hmarg⟩

end KPZErgodicity.RealizationTransfer

end
