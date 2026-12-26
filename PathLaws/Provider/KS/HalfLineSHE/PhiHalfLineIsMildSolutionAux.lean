module

public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineSecondMomentBound
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGridEqCylinder
import PathLaws.Frozen.KS.HalfLineSHE.PhiPlusGridTendsto
import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer
import PathLaws.Frozen.KS.HalfLineSHE.PhiPlusGridFourthMomentLe
import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- At a positive terminal point, the pre-cut field in Dunlap–Sørensen's
`eq:phiepsmild` has the decreasing limit in `eq:limphi`.
Use `phiPlusGrid_eq_cylinder` for `eq:phiepsdef` (KS-E41) and
`phiPlusGrid_tendsto` for the closed-grid limit (KS-E42). -/
theorem phiPrecutGrid_dyadic_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂P,
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ₊.1 * θ) t x ht),
      ∃ hDpos : 0 < tiltedPartition (Z ω) (σ₊.1 * θ) t x ht hD,
      ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q},
        let Φ := fun n => phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q
        Antitone Φ ∧ Tendsto Φ atTop (𝓝 (phiHalfLine σ₊ (Z ω) θ ⟨t, ht⟩ x hD hDpos Q)) := by
  -- Intersect the fixed-point limit event with the common cylinder-formula event.
  obtain ⟨E, hEMeas, hE, R, hRMeas, hR⟩ := phiPlusGrid_eq_cylinder P W hW Z hZ
  filter_upwards [phiPlusGrid_tendsto P W hW Z hZ θ t x ht hx, hE] with ω hω hMem
  obtain ⟨hD, hDpos, Q, hAntitone, hLimit⟩ := hω
  let e : E := ⟨ω, hMem⟩
  obtain ⟨hDR, hDRpos, hQR, hCylinder⟩ := hR e (σ₊.1 * θ) t ht x
  -- Uniqueness lets both formulas use the law selected in the limit theorem.
  have hLaw := eq_of_isTiltedPolymer (Z ω) (σ₊.1 * θ) ⟨t, ht⟩ x hD hDpos
    Q.1 (R (σ₊.1 * θ) t ht x e) Q.2 hQR
  have hQ : Q = ⟨R (σ₊.1 * θ) t ht x e, hQR⟩ := Subtype.ext hLaw
  have hGrid (n : ℕ) :
      phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q =
        phiPlusGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q := by
    -- Both partitions are the same cylinder integral at a positive terminal point.
    obtain ⟨hInt, hPrecut, hClosed⟩ := hCylinder (dyadicMesh n)
    rw [hQ]
    exact hPrecut.trans (hClosed hx).symm
  refine ⟨hD, hDpos, Q, ?_⟩
  simp_rw [hGrid]
  exact ⟨hAntitone, hLimit⟩

private theorem integral_sq_sq_le_integral_fourth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hFour : Integrable (fun ω => |f ω| ^ 4) P) :
    Integrable (fun ω => |f ω| ^ 2) P ∧
      (∫ ω, |f ω| ^ 2 ∂P) ^ 2 ≤ ∫ ω, |f ω| ^ 4 ∂P := by
  let g : Ω → ℝ := fun ω => |f ω| ^ 2
  have hpow (ω : Ω) : g ω ^ 2 = |f ω| ^ 4 := (pow_mul (|f ω|) 2 2).symm
  -- Recover measurability of the square from the measurable fourth power.
  have hRoot (ω : Ω) : √(|f ω| ^ 4) = g ω := by
    rw [← hpow, Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)]
  have hg : AEStronglyMeasurable g P :=
    hFour.aemeasurable.sqrt.aestronglyMeasurable.congr (ae_of_all _ hRoot)
  -- The constant one and the fourth power give an integrable majorant.
  have hInt : Integrable g P := by
    refine ((integrable_const (1 : ℝ)).add hFour).mono' hg (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg (f ω)) _), Pi.add_apply, ← hpow]
    change g ω ≤ 1 + g ω ^ 2
    nlinarith [sq_nonneg (g ω - 1)]
  have hgSq : Integrable (fun ω => g ω ^ 2) P :=
    hFour.congr (ae_of_all _ fun ω => (hpow ω).symm)
  -- Nonnegative variance bounds the squared mean by the mean square.
  have hvar := variance_nonneg g P
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hg).mpr hgSq)] at hvar
  exact ⟨hInt, sub_nonneg.mp (by simpa only [Pi.pow_apply, hpow] using hvar)⟩

/-- The positive partition field has the exponential second-moment bound
used in the uniqueness argument preceding Dunlap–Sørensen
`cor:phipmmeasurable`. Use `phiPlusGrid_fourthMoment_le` (KS-E43) and
`eq_of_isTiltedPolymer` to transfer the fourth moment to the field before
bounding the second moment. -/
theorem positivePartition_secondMomentBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (U : halfLineDomain σ₊ → Ω → ℝ) (hU : IsHalfLinePolymerPartition P Z σ₊ θ U) :
    HasHalfLineSecondMomentBound P σ₊ θ U := by
  intro T hT
  obtain ⟨C, hC⟩ := phiPlusGrid_fourthMoment_le T θ hT
  refine ⟨√(max C 0), fun p hp => ?_⟩
  let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
  let x : ℝ := p.1.1.2
  obtain ⟨Q, hFour, hPrecut⟩ := hC P W hW Z hZ t x t.2 hp
  let g (ω : Q.E) :=
    phiHalfLine σ₊ (Z ω) θ t x (Q.hD ω) (Q.hDpos ω) ⟨Q.Q ω, Q.hQ ω⟩
  let μ := P.comap (Subtype.val : Q.E → Ω)
  have hg : Integrable (fun ω => |g ω| ^ 4) μ := hFour
  have hgLe : (∫ ω, |g ω| ^ 4 ∂μ) ≤ C * Real.exp (4 * θ * x) :=
    (le_max_right _ _).trans (hPrecut 0).2
  -- Identify the two versions of the tilted law on the probability-one subtype.
  have hRestrict : P.restrict Q.E = P := Measure.restrict_eq_self_of_ae_mem Q.hEae
  have hEq : (fun ω : Q.E => U p.1 ω) =ᵐ[μ] g := by
    have hAll : ∀ᵐ ω ∂P.restrict Q.E, ∀ h : ω ∈ Q.E, U p.1 ω = g ⟨ω, h⟩ := by
      rw [hRestrict]
      filter_upwards [hU.2 p] with ω hω
      intro h
      obtain ⟨hD, hDpos, R, hR⟩ := hω
      have hLaw := eq_of_isTiltedPolymer (Z ω) (σ₊.1 * θ) t x hD hDpos
        R.1 (Q.Q ⟨ω, h⟩) R.2 (Q.hQ ⟨ω, h⟩)
      rw [hR]
      exact congrArg (phiHalfLine σ₊ (Z ω) θ t x hD hDpos) (Subtype.ext hLaw)
    exact ((ae_restrict_iff_subtype Q.hE).mp hAll).mono fun ω h => h ω.2
  -- Push the integrable fourth moment back to the original probability space.
  let f (ω : Ω) := |U p.1 ω| ^ 4
  have hMap : μ.map (Subtype.val : Q.E → Ω) = P :=
    (map_comap_subtype_coe Q.hE P).trans hRestrict
  have hf : Integrable f P := by
    rw [← hMap]
    exact (MeasurableEmbedding.subtype_coe Q.hE).integrable_map_iff.mpr
      (hg.congr (hEq.symm.mono fun _ h => congrArg (fun z : ℝ => |z| ^ 4) h))
  have hfLe : (∫ ω, f ω ∂P) ≤ C * Real.exp (4 * θ * x) := by
    calc
      _ = ∫ ω : Q.E, f ω ∂μ := by
        rw [integral_subtype_comap Q.hE f, hRestrict]
      _ = ∫ ω, |g ω| ^ 4 ∂μ :=
        integral_congr_ae (hEq.mono fun _ h => congrArg (fun z : ℝ => |z| ^ 4) h)
      _ ≤ _ := hgLe
  -- The square of the second moment is bounded by the fourth moment.
  obtain ⟨hInt, hSq⟩ := integral_sq_sq_le_integral_fourth P (U p.1) hf
  refine ⟨hInt, ?_⟩
  change (∫ ω, |U p.1 ω| ^ 2 ∂P) ≤ √(max C 0) * Real.exp (2 * 1 * θ * x)
  apply (sq_le_sq₀ (integral_nonneg fun _ => sq_nonneg _) (by positivity)).mp
  calc
    _ ≤ C * Real.exp (4 * θ * x) := hSq.trans hfLe
    _ ≤ max C 0 * Real.exp (4 * θ * x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _), pow_two, ← Real.exp_add]
      congr 2
      ring

/-- A version with the prescribed traces and the same interior values almost surely
still represents the quenched partition of Dunlap–Sørensen `eq:phidef`.
The replacement field has the traces in `eq:hlSHE-ic` and `eq:hlSHE-bc`. -/
theorem halfLinePolymerPartition_of_pointwise_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → NormalizedGreenFunction) (σ : HalfLineSign) (θ : ℝ)
    (U V : halfLineDomain σ → Ω → ℝ) (hU : IsHalfLinePolymerPartition P Z σ θ U)
    (hTraces : HasHalfLineTraces σ θ V) (hEq : ∀ p : halfLineInterior σ, V p.1 =ᵐ[P] U p.1) :
    IsHalfLinePolymerPartition P Z σ θ V := by
  -- Retain the same tilted law and partition witnesses at each fixed point.
  refine ⟨hTraces, fun p => ?_⟩
  filter_upwards [hU.2 p, hEq p] with ω hPartition hPoint
  obtain ⟨hD, hDpos, Q, hQ⟩ := hPartition
  exact ⟨hD, hDpos, Q, hPoint.trans hQ⟩

end PathLaws.KS

end
