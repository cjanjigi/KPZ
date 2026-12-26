module

public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvivalEvents
import PathLaws.Frozen.KS.HalfLineGrid.TiltedPolymerQdef
import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridFourthMomentLeAux
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal PathLaws.KS

private theorem measurableSet_positiveSurvival (s : Ioi (0 : ℝ)) :
    MeasurableSet (positiveSurvival s) := by
  have heq : positiveSurvival s =
      {f : GreensCDRP.Path 0 s | range f ⊆ Ioi (0 : ℝ)} := by
    ext f
    exact range_subset_iff.symm
  rw [heq]
  exact (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (s : ℝ))
    (isOpen_Ioi (a := (0 : ℝ)))).measurableSet

private theorem integrable_survival_fourthMoment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : ℝ} {Q : Ω → PathLaw 0 s} (hQ : Measurable Q)
    {D : Ω → ℝ} (hD : Measurable D) (hD0 : ∀ ω, 0 ≤ D ω)
    (hD4 : Integrable (fun ω => |D ω| ^ (4 : ℕ)) μ)
    {B : Set (GreensCDRP.Path 0 s)} (hB : MeasurableSet B) :
    Integrable (fun ω => |(Q ω).toMeasure.real B * D ω| ^ (4 : ℕ)) μ ∧
      (∫ ω, |(Q ω).toMeasure.real B * D ω| ^ (4 : ℕ) ∂μ) ≤
        ∫ ω, |D ω| ^ (4 : ℕ) ∂μ := by
  -- Evaluate the measurable law at the event, and bound its probability by one.
  have hQm : Measurable (fun ω => (Q ω).toMeasure.real B) :=
    ((Measure.measurable_coe hB).comp (measurable_subtype_coe.comp hQ)).ennreal_toReal
  have hfm : Measurable (fun ω => |(Q ω).toMeasure.real B * D ω| ^ (4 : ℕ)) := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using (hQm.mul hD).norm.pow_const 4
  have hdom (ω : Ω) : |(Q ω).toMeasure.real B * D ω| ^ (4 : ℕ) ≤ |D ω| ^ (4 : ℕ) := by
    rw [abs_of_nonneg (mul_nonneg measureReal_nonneg (hD0 ω)), abs_of_nonneg (hD0 ω)]
    exact pow_le_pow_left₀ (mul_nonneg measureReal_nonneg (hD0 ω))
      (mul_le_of_le_one_left (hD0 ω) measureReal_le_one) _
  have hf := hD4.mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using hdom ω)
  exact ⟨hf, integral_mono hf hD4 hdom⟩

/-- The uniform fourth-moment bound in Dunlap–Sørensen's proof of `eq:stochtermconverges`,
with the whole-line pre-cut event of KS-E41 and the finite-time majorant of KS-E43.
The measurable conull realization comes from `tiltedPolymer_qdef`. -/
theorem phiPlusGrid_fourthMoment_le_provider (t θ : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
      (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (s y : ℝ) (hs : 0 < s), s ≤ t →
      ∃ Q : TiltedPolymerFamily P W hW Z hZ (σ₊.1 * θ) ⟨s, hs⟩ y,
        let P_E := P.comap (Subtype.val : Q.E → Ω)
        let f := fun n (ω : Q.E) =>
          |phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) s y hs
            (Q.hD ω) (Q.hDpos ω) ⟨Q.Q ω, Q.hQ ω⟩| ^ 4
        let g := fun ω : Q.E =>
          |phiHalfLine σ₊ (Z ω) θ ⟨s, hs⟩ y (Q.hD ω) (Q.hDpos ω) ⟨Q.Q ω, Q.hQ ω⟩| ^ 4
        Integrable g P_E ∧
        ∀ n, Integrable (f n) P_E ∧
          max (∫ ω, f n ω ∂P_E) (∫ ω, g ω ∂P_E) ≤ C * Real.exp (4 * θ * y) := by
  classical
  -- Fix the fourth-moment constant before choosing the conull realization.
  obtain ⟨C, hC0, hC⟩ := tiltedPartitionWeight_fourthMoment_le ⟨t, ht⟩ (σ₊.1 * θ)
  have hsign : σ₊.1 * θ = θ := one_mul θ
  refine ⟨C, ?_⟩
  intro Ω m P hP W hW Z hZ s y hs hst
  obtain ⟨hm, hbound⟩ := hC P W hW Z s y hs hZ hst
  rw [hsign] at hbound
  -- Use the common law of the sealed eq:Qdef and retain all its pointwise certificates.
  obtain ⟨E, hE, hEae, Q, hQm, hQ⟩ := tiltedPolymer_qdef P W hW Z hZ
  have hpoint (ω : E) := hQ ω (σ₊.1 * θ) s hs y
  choose hD hDpos hLaw _ using hpoint
  let P_E := P.comap (Subtype.val : E → Ω)
  let D (ω : E) := tiltedPartition (Z ω) (σ₊.1 * θ) s y hs (hD ω)
  -- Joint measurability of the spatial integrand gives a measurable partition.
  have hDm : Measurable D := by
    have hm' := hm.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd) :
      Measurable (fun p : ℝ × E => (p.1, (p.2 : Ω))))
    exact hm'.stronglyMeasurable.integral_prod_left'.measurable
  have hD0 (ω : E) : 0 ≤ D ω := (hDpos ω).le
  let F (ω : Ω) := (∫⁻ z, ENNReal.ofReal |tiltedPartitionWeight (Z ω) (σ₊.1 * θ) s y hs z|) ^ (4 : ℕ)
  -- The ambient estimate transfers unchanged to the conull carrier.
  have hDle : (∫⁻ ω, ENNReal.ofReal (|D ω| ^ (4 : ℕ)) ∂P_E) ≤
      ENNReal.ofReal (C * Real.exp (4 * θ * y)) := by
    calc
      _ ≤ ∫⁻ ω : E, F ω ∂P_E := by
        apply lintegral_mono
        intro ω
        change ENNReal.ofReal (|D ω| ^ (4 : ℕ)) ≤ F ω
        rw [ENNReal.ofReal_pow (abs_nonneg _)]
        dsimp only [F]
        apply pow_le_pow_left₀ zero_le
        simpa only [D, tiltedPartition, Real.enorm_eq_ofReal_abs] using
          enorm_integral_le_lintegral_enorm (tiltedPartitionWeight (Z ω) (σ₊.1 * θ) s y hs)
      _ = ∫⁻ ω, F ω ∂P := by
        rw [lintegral_subtype_comap hE F, Measure.restrict_eq_self_of_ae_mem hEae]
      _ ≤ _ := by simpa only [F, hsign] using hbound
  -- Finiteness of the nonnegative integral yields the real fourth moment.
  have hD4m : Measurable (fun ω => |D ω| ^ (4 : ℕ)) := by
    simpa only [Real.norm_eq_abs] using hDm.norm.pow_const 4
  have hD4 : Integrable (fun ω => |D ω| ^ (4 : ℕ)) P_E :=
    ⟨hD4m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _)).mpr (hDle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hD4le : (∫ ω, |D ω| ^ (4 : ℕ) ∂P_E) ≤ C * Real.exp (4 * θ * y) := by
    have hn : 0 ≤ C * Real.exp (4 * θ * y) :=
      mul_nonneg hC0 (Real.exp_nonneg _)
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _) hD4.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal hn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hDle
  -- The first moment of the partition follows from the fourth on this finite measure space.
  have hDint : Integrable D P_E := by
    refine ((integrable_const (1 : ℝ)).add hD4).mono' hDm.aestronglyMeasurable ?_
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs]
    by_cases h : |D ω| ≤ 1
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
    · exact (le_self_pow₀ (le_of_lt (lt_of_not_ge h)) (by decide : (4 : ℕ) ≠ 0)).trans
        (le_add_of_nonneg_left zero_le_one)
  let family : TiltedPolymerFamily P W hW Z hZ (σ₊.1 * θ) ⟨s, hs⟩ y :=
    ⟨E, hE, hEae, Q (σ₊.1 * θ) s hs y, hQm (σ₊.1 * θ) s hs y, hD, hDpos, hLaw, hDint⟩
  refine ⟨family, ?_⟩
  dsimp only
  -- Both survival terms use that same partition and differ only by their event.
  have hg := integrable_survival_fourthMoment_le family.hQm hDm hD0 hD4
    (measurableSet_positiveSurvival ⟨s, hs⟩)
  have hg' (ω : E) : phiHalfLine σ₊ (Z ω) θ ⟨s, Set.mem_Ioi.mpr hs⟩ y
      (hD ω) (hDpos ω) ⟨family.Q ω, hLaw ω⟩ =
      (family.Q ω).toMeasure.real (positiveSurvival ⟨s, Set.mem_Ioi.mpr hs⟩) * D ω := by
    unfold phiHalfLine
    rw [ite_eq_left (show σ₊.1 = 1 from rfl)]
  simp_rw [hg']
  refine ⟨hg.1, fun n => ?_⟩
  have hf := integrable_survival_fourthMoment_le family.hQm hDm hD0 hD4
    (positiveGridSurvival_events (dyadicMesh n) s hs).2.1
  exact ⟨hf.1, max_le (hf.2.trans hD4le) (hg.2.trans hD4le)⟩

end PathLaws.KS

end
