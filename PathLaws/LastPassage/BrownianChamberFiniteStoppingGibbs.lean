module

public import PathLaws.LastPassage.BrownianChamberBlockGibbs

/-! Finite stopping-domain conditioning for compact chamber paths. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

open Polymer.OCY

/-- Restrict the compact chamber block Gibbs law to an exterior event.
Source: `brownianChamberDoob_block_gibbs`, Corwin–Hammond Lemma 2.5. -/
theorem brownianChamberDoob_block_gibbs_restrict (N : ℕ)
    (I : Finset (Fin (N + 1))) {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (x : BrownianChamber (N + 1))
    (A : Set (InteriorBlockObservation I T a b)) (hA : MeasurableSet A) :
    let Q := brownianChamberDoobPathLaw T x
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | chamberBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂(Q.map O).restrict A, 0 < F o (E o) ∧
        K o = (F o (E o))⁻¹ • (F o).restrict (E o)) ∧
      (Q.restrict (O ⁻¹' A)).map (fun X => (O X, U X)) =
        ((Q.map O).restrict A) ⊗ₘ K := by
  classical
  intro Q O U F E
  obtain ⟨K, hK, hmass, hjoint, _⟩ := brownianChamberDoob_block_gibbs N I hab hbt x
  let : IsMarkovKernel K := hK
  let : IsProbabilityMeasure Q := ⟨brownianChamberDoobPathLaw_mass T x⟩
  let : IsProbabilityMeasure (Q.map O) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_chamberBlockObserve I T a b).aemeasurable).2 inferInstance
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  refine ⟨K, hK, ae_restrict_of_ae hmass, ?_⟩
  -- Restrict the observed joint law on its exterior coordinate.
  have hmap : (Q.restrict (O ⁻¹' A)).map (fun X => (O X, U X)) =
      (Q.map (fun X => (O X, U X))).restrict (Prod.fst ⁻¹' A) := by
    rw [Measure.restrict_map (hO.prodMk hU) (hA.preimage measurable_fst)]
    rfl
  rw [hmap, hjoint]
  -- Restrict the first coordinate using the composition-product restriction law.
  have hr := congrArg (fun k : Kernel Unit (InteriorBlockObservation I T a b ×
      ({i // i ∈ I} → InteriorBlockWindow a b)) => k ())
    (Kernel.compProd_restrict_left (κ := Kernel.const Unit (Q.map O))
      (η := Kernel.prodMkLeft Unit K) hA)
  have hc : (Kernel.const Unit (Q.map O)).restrict hA =
      Kernel.const Unit ((Q.map O).restrict A) := by
    ext u s hs
    simp [Kernel.restrict_apply, hs]
  simpa [Measure.compProd, hc, Kernel.restrict_apply, Set.prod_univ] using hr.symm


/-- Finite stopping-domain atoms inherit the deterministic compact chamber Gibbs
kernels, and arbitrary nonnegative exterior–interior tests sum over the atoms.
Source: `brownianChamberDoob_block_gibbs_restrict`, Corwin–Hammond Lemma 2.5. -/
theorem brownianChamberDoob_finite_stopping_gibbs {ι : Type*} [Fintype ι]
    (N : ℕ) (I : Finset (Fin (N + 1))) {T : ℝ≥0}
    (a b : ι → ℝ≥0) (hab : ∀ i, a i < b i) (hbt : ∀ i, b i ≤ T)
    (x : BrownianChamber (N + 1))
    (choice : (Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) → ι)
    (A : ∀ i, Set (InteriorBlockObservation I T (a i) (b i)))
    (hA : ∀ i, MeasurableSet (A i))
    (hchoice : ∀ i, {X | choice X = i} = chamberBlockObserve I T (a i) (b i) ⁻¹' A i) :
    let Q := brownianChamberDoobPathLaw T x
    ∃ K : ∀ i, Kernel (InteriorBlockObservation I T (a i) (b i))
        ({j // j ∈ I} → InteriorBlockWindow (a i) (b i)),
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i, ∀ᵐ o ∂(Q.map (chamberBlockObserve I T (a i) (b i))).restrict (A i),
        let F := Measure.pi fun j =>
          (brownianBridgeLaw (show (a i : ℝ) < b i from hab i)
            (interiorBlockEndpoints (hab i) (hbt i) o j).1
            (interiorBlockEndpoints (hab i) (hbt i) o j).2 DL.standardWienerPathLaw :
              Measure (InteriorBlockWindow (a i) (b i)))
        let E := {z | chamberBlockInteriorOrder (hbt i) o z}
        0 < F E ∧ K i o = (F E)⁻¹ • F.restrict E) ∧
      (∀ i, (Q.restrict {X | choice X = i}).map
        (fun X => (chamberBlockObserve I T (a i) (b i) X, chamberBlockSegment I (hbt i) X)) =
        ((Q.map (chamberBlockObserve I T (a i) (b i))).restrict (A i)) ⊗ₘ K i) ∧
      (∀ (f : ∀ i, InteriorBlockObservation I T (a i) (b i) ×
          ({j // j ∈ I} → InteriorBlockWindow (a i) (b i)) → ℝ≥0∞),
        (∀ i, Measurable (f i)) →
        ∑ i, ∫⁻ X in {X | choice X = i},
          f i (chamberBlockObserve I T (a i) (b i) X, chamberBlockSegment I (hbt i) X) ∂Q =
        ∑ i, ∫⁻ o, ∫⁻ z, f i (o, z) ∂K i o
          ∂(Q.map (chamberBlockObserve I T (a i) (b i))).restrict (A i)) := by
  classical
  intro Q
  -- Apply the deterministic Gibbs law on each exterior-measurable atom.
  have hex i := brownianChamberDoob_block_gibbs_restrict N I (hab i) (hbt i) x (A i) (hA i)
  choose K hK hmass hjoint using hex
  refine ⟨K, hK, hmass, ?_, ?_⟩
  · intro i
    rw [hchoice i]
    exact hjoint i
  · intro f hf
    apply Finset.sum_congr rfl
    intro i _
    let : IsMarkovKernel (K i) := hK i
    let : IsProbabilityMeasure Q := ⟨brownianChamberDoobPathLaw_mass T x⟩
    let : IsProbabilityMeasure (Q.map (chamberBlockObserve I T (a i) (b i))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_chamberBlockObserve I T (a i) (b i)).aemeasurable).2 inferInstance
    have hobs := (measurable_chamberBlockObserve I T (a i) (b i)).prodMk
      (measurable_chamberBlockSegment (a := a i) I (hbt i))
    -- Change variables to the restricted joint law and disintegrate it.
    rw [← lintegral_map (hf i) hobs, hchoice i, hjoint i,
      Measure.lintegral_compProd (hf i)]

end PathLaws
