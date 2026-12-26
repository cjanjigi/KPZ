module

public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.GridCylinderIntegral
public import PathLaws.Frozen.KS.HalfLineGrid.MemInteriorMeshIndices
public import PathLaws.Frozen.KS.HalfLineGrid.InteriorMeshTimeMem
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set
open scoped ENNReal

private theorem real_withDensity_div_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : Set α) (hA : MeasurableSet A)
    (f : α → ℝ) (hI : IntegrableOn f A μ) (h0 : 0 ≤ᵐ[μ.restrict A] f)
    (D : ℝ) (hD : 0 < D) :
    (μ.withDensity (fun q => ENNReal.ofReal (f q / D))).real A * D =
      ∫ q in A, f q ∂μ := by
  have hdiv := hI.div_const D
  have hdiv0 : 0 ≤ᵐ[μ.restrict A] fun q => f q / D :=
    h0.mono fun _ h => div_nonneg h hD.le
  rw [measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hdiv hdiv0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hdiv0), integral_div,
    div_mul_cancel₀ _ hD.ne']

private noncomputable def intervalGrid (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ)) :
    Fin ((interiorMeshIndices ε 0 t).card + 2) → Icc (0 : ℝ) t := by
  intro i
  have hmono := gridTimes_strictMono ε 0 t
  refine ⟨gridTimes ε 0 t i, ?_, ?_⟩
  · simpa only [gridTimes, pinnedCoordinates_zero] using hmono.monotone (Fin.zero_le i)
  · simpa only [gridTimes, pinnedCoordinates_last] using hmono.monotone (Fin.le_last i)

private theorem intervalGrid_interior (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ))
    (i : Fin (interiorMeshIndices ε 0 t).card) :
    (intervalGrid ε t i.succ.castSucc : ℝ) =
      ((interiorMeshIndices ε 0 t).orderEmbOfFin rfl i : ℝ) * (ε : ℝ) := by
  simp only [intervalGrid, gridTimes, pinnedCoordinates_interior]

private theorem positivePrecutGridSurvival_eq_preimage (ε : Ioi (0 : ℝ))
    (t : Ioi (0 : ℝ)) :
    positivePrecutGridSurvival ε t =
      pathGrid (fun i => intervalGrid ε t i.castSucc) ⁻¹'
        positiveOrthant ((interiorMeshIndices ε 0 t).card + 1) := by
  let S := interiorMeshIndices ε 0 t
  ext Y
  change (∀ s : Icc (0 : ℝ) t, (s : ℝ) < t →
    (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s) ↔
      ∀ i : Fin (S.card + 1), 0 < Y (intervalGrid ε t i.castSucc)
  constructor
  · intro h i
    -- The first coordinate is zero and each remaining one is an interior mesh time.
    induction i using Fin.cases with
    | zero =>
      apply h
      · exact t.2
      · exact ⟨0, by simp [intervalGrid, gridTimes]⟩
    | succ i =>
      apply h
      · rw [intervalGrid_interior]
        exact (interiorMeshTime_mem (ε := ε) (t := t) i).2
      · exact ⟨S.orderEmbOfFin rfl i, intervalGrid_interior ε t i⟩
  · intro h s hs ⟨k, hk⟩
    -- A tested mesh time is either the initial coordinate or occurs in the sorted list.
    rcases s.2.1.eq_or_lt with hzero | hpos
    · have heq : intervalGrid ε t (0 : Fin (S.card + 1)).castSucc = s :=
        Subtype.ext hzero
      rw [← heq]
      exact h 0
    · have hkS : k ∈ S := (mem_interiorMeshIndices (ε := ε) (t := t) k).2
        (hk ▸ ⟨hpos, hs⟩)
      have hkr : k ∈ range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hkS
      obtain ⟨i, hi⟩ := hkr
      have heq : intervalGrid ε t i.succ.castSucc = s := by
        apply Subtype.ext
        rw [intervalGrid_interior]
        change ((S.orderEmbOfFin rfl i : ℤ) : ℝ) * (ε : ℝ) = (s : ℝ)
        rw [hi]
        exact hk.symm
      rw [← heq]
      exact h i.succ

private theorem gridGreenWeight_nonneg (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ t x : ℝ) (ht : 0 < t)
    (hz : ∀ (a b c d : ℝ) (h : a < c), 0 ≤ physicalGreen z c d a b h)
    (q : Fin ((interiorMeshIndices ε 0 ⟨t, ht⟩).card + 1) → ℝ) :
    0 ≤ gridGreenWeight ε z θ t x ht q := by
  unfold gridGreenWeight tiltedPinnedWeight tiltedGreenWeight
  exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hz _ _ _ _ _)

private theorem phiPlusGrid_eq_cylinder_at (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ t x : ℝ) (ht : 0 < t)
    (hz : ∀ (a b c d : ℝ) (h : a < c), 0 ≤ physicalGreen z c d a b h)
    (hD : Integrable (tiltedPartitionWeight z θ t x ht))
    (hDpos : 0 < tiltedPartition z θ t x ht hD)
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z θ t x ht hD hDpos Q}) :
    ∃ hΦ : IntegrableOn (gridGreenWeight ε z θ t x ht) (positiveOrthant _),
      phiPrecutGrid ε z θ t x ht hD hDpos Q =
        gridCylinderIntegral ε z θ t x ht hΦ ∧
      (0 < x → phiPlusGrid ε z θ t x ht hD hDpos Q =
        gridCylinderIntegral ε z θ t x ht hΦ) := by
  let T : Ioi (0 : ℝ) := ⟨t, ht⟩
  let n := (interiorMeshIndices ε 0 T).card
  let τ := intervalGrid ε T
  let w := gridGreenWeight ε z θ t x ht
  let D := tiltedPartition z θ t x ht hD
  let A := positiveOrthant (n + 1)
  -- Use the cylinder law retaining the initial and all strictly interior coordinates.
  have hτ : StrictMono τ := fun _ _ hij => gridTimes_strictMono ε 0 T hij
  have hτ0 : (τ 0).1 = 0 := rfl
  have hτt : (τ (Fin.last (n + 1))).1 = t := by
    change pinnedCoordinates 0 (T : ℝ)
      (fun i : Fin n => ((interiorMeshIndices ε 0 T).orderEmbOfFin rfl i : ℝ) * (ε : ℝ))
      (Fin.last (n + 1)) = (T : ℝ)
    exact pinnedCoordinates_last 0 (T : ℝ) _
  obtain ⟨_, hw, _, hMarg, _⟩ := Q.2.2 n τ hτ hτ0 hτt
  have hw' : Integrable w := hw
  have hMarg' : pathMarginal Q.1 (fun i : Fin (n + 1) => τ i.castSucc) =
      volume.withDensity (fun q => ENNReal.ofReal (w q / D)) := hMarg
  have hA : MeasurableSet A := by
    change MeasurableSet {q : Fin (n + 1) → ℝ | ∀ i, q i ∈ Ioi (0 : ℝ)}
    rw [show {q : Fin (n + 1) → ℝ | ∀ i, q i ∈ Ioi (0 : ℝ)} =
      ⋂ i : Fin (n + 1), (fun q : Fin (n + 1) → ℝ => q i) ⁻¹' Ioi 0 by
        ext q
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage]]
    exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)
  have heval : Measurable (pathGrid (fun i : Fin (n + 1) => τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  -- Restrict the marginal to the orthant, then cancel the partition.
  have hmass : Q.1.toMeasure (positivePrecutGridSurvival ε T) =
      (volume.withDensity (fun q => ENNReal.ofReal (w q / D))) A := by
    rw [positivePrecutGridSurvival_eq_preimage, ← Measure.map_apply heval hA]
    exact congrArg (fun μ => μ A) hMarg'
  have hΦ : IntegrableOn w A := hw'.integrableOn
  have hPrecut : phiPrecutGrid ε z θ t x ht hD hDpos Q =
      gridCylinderIntegral ε z θ t x ht hΦ := by
    change Q.1.toMeasure.real (positivePrecutGridSurvival ε T) * D = ∫ q in A, w q
    rw [measureReal_def, hmass, ← measureReal_def]
    exact real_withDensity_div_mul volume A hA w hΦ
      (ae_of_all _ (gridGreenWeight_nonneg ε z θ t x ht hz)) D hDpos
  refine ⟨hΦ, hPrecut, ?_⟩
  · intro hx
    -- A positive pinned endpoint satisfies the extra test on the closed grid.
    have heq : positiveGridSurvival ε T =ᵐ[Q.1.toMeasure] positivePrecutGridSurvival ε T := by
      filter_upwards [Q.2.1] with Y hpin
      apply propext
      change (∀ s : Icc (0 : ℝ) t, (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s) ↔
        (∀ s : Icc (0 : ℝ) t, (s : ℝ) < t →
          (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s)
      refine ⟨fun h s _ hk => h s hk, ?_⟩
      intro h s hk
      rcases s.2.2.lt_or_eq with hs | hs
      · exact h s hs hk
      · have hs' : s = ⟨t, ht.le, le_rfl⟩ := Subtype.ext hs
        rw [hs', hpin]
        exact hx
    unfold phiPlusGrid
    rw [measureReal_congr heq]
    exact hPrecut

/-- In the proof of Dunlap–Sørensen's `lem:hlSHE`, the cylinder law in `eq:Qdef`
gives the grid partition formula `eq:phiepsdef`. The terminal pin identifies
the pre-cut and closed-grid partitions at positive endpoints as in KS-E41.
Both identities hold on the common event of `GreensCDRP.isRnField_ae_positive`. -/
theorem phiPlusGrid_eq_cylinder_of_isTiltedPolymer_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ t x : ℝ) (ht : 0 < t)
      (hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht))
      (hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD)
      (Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) θ t x ht hD hDpos Q})
      (ε : Ioi (0 : ℝ)),
        ∃ hΦ : IntegrableOn (gridGreenWeight ε (Z ω) θ t x ht) (positiveOrthant _),
          phiPrecutGrid ε (Z ω) θ t x ht hD hDpos Q =
            gridCylinderIntegral ε (Z ω) θ t x ht hΦ ∧
          (0 < x → phiPlusGrid ε (Z ω) θ t x ht hD hDpos Q =
            gridCylinderIntegral ε (Z ω) θ t x ht hΦ) := by
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hpos
  intro θ t x ht hD hDpos Q ε
  have hz (a b c d : ℝ) (h : a < c) : 0 ≤ physicalGreen (Z ω) c d a b h :=
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos a b c d 1 h.le).le
  exact phiPlusGrid_eq_cylinder_at ε (Z ω) θ t x ht hz hD hDpos Q

end PathLaws.KS

end
