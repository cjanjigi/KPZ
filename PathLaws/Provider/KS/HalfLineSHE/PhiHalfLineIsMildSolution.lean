module

public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionPositive
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionAux3
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionAux4

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology
open scoped PathLaws.KS

private def reflectHalfLinePoint (p : halfLineDomain σ₋) : halfLineDomain σ₊ :=
  ⟨(p.1.1, -p.1.2), p.2.1, by simpa only [one_mul, neg_one_mul] using p.2.2.1,
    fun h => by
      have ht := congrArg Prod.fst h
      have hx := congrArg Prod.snd h
      exact p.2.2.2 (Prod.ext ht (neg_eq_zero.mp hx))⟩

private def reflectHalfLineInterior (p : halfLineInterior σ₋) : halfLineInterior σ₊ :=
  ⟨reflectHalfLinePoint p.1, p.2.1, by
    simpa only [reflectHalfLinePoint, one_mul, neg_one_mul] using p.2.2⟩

private theorem killedWalshIntegrand_spaceReflection {Ω : Type*}
    (U : halfLineDomain σ₊ → Ω → ℝ) (p : halfLineInterior σ₋) (q : Ω × (ℝ × ℝ)) :
    killedWalshIntegrand σ₋ (fun p => U (reflectHalfLinePoint p)) p q =
      killedWalshIntegrand σ₊ U (reflectHalfLineInterior p) (q.1, q.2.1, -q.2.2) := by
  unfold killedWalshIntegrand
  by_cases h : q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < -q.2.2
  · have hNegSide : q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ₋.1 * q.2.2 := by simpa only [neg_one_mul] using h
    have hPosSide : q.2.1 ∈ Ioo 0 (reflectHalfLineInterior p).1.1.1 ∧ 0 < σ₊.1 * -q.2.2 := by
      simpa only [reflectHalfLineInterior, reflectHalfLinePoint, one_mul] using h
    rw [dite_eq_left hNegSide, dite_eq_left hPosSide]
    simp only [reflectHalfLineInterior, reflectHalfLinePoint, neg_one_mul, one_mul]
  · have hNegSide : ¬ (q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ₋.1 * q.2.2) := by simpa only [neg_one_mul] using h
    have hPosSide : ¬ (q.2.1 ∈ Ioo 0 (reflectHalfLineInterior p).1.1.1 ∧ 0 < σ₊.1 * -q.2.2) := by
      simpa only [reflectHalfLineInterior, reflectHalfLinePoint, one_mul] using h
    rw [dite_eq_right hNegSide, dite_eq_right hPosSide]

private theorem killedInitialIntegrand_spaceReflection (θ : ℝ) (p : halfLineInterior σ₋) :
    killedInitialIntegrand σ₋ θ p =
      killedInitialIntegrand σ₊ θ (reflectHalfLineInterior p) ∘ (MeasurableEquiv.neg ℝ) := by
  funext y
  simp only [killedInitialIntegrand, reflectHalfLineInterior, reflectHalfLinePoint, neg_one_mul,
    one_mul, Function.comp_apply, MeasurableEquiv.neg_apply]
  rw [neg_mul, mul_neg]

private theorem negativePartition_continuousMildSolution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ V : halfLineDomain σ₋ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₋ θ V ∧ IsHalfLineContinuousMildSolution P W σ₋ θ V := by
  -- Apply the positive result with the reflected Green field and driving noise.
  obtain ⟨W', Z', hW', hZ', hCov, hRef⟩ := exists_reflected_normalizedGreenField P W hW Z hZ
  obtain ⟨U, hPart, hU⟩ := exists_positivePartition_continuousMildSolution P W' hW' Z' hZ' θ
  let V : halfLineDomain σ₋ → Ω → ℝ := fun p => U (reflectHalfLinePoint p)
  have hR : Continuous reflectHalfLinePoint := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg
  have hFil : noiseFiltration P W' 0 = noiseFiltration P W 0 :=
    funext fun t => funext fun h => noiseFiltration_eq_of_spaceReflection P W W' hW.1 hW'.1 hCov 0 t h
  -- Time stays fixed and the reflected spatial coordinate gives the prescribed traces.
  have hTrace : HasHalfLineTraces σ₋ θ V := by
    intro p ω
    obtain ⟨hI, hB⟩ := hPart.1 (reflectHalfLinePoint p) ω
    refine ⟨fun ht => ?_, fun hx => ?_⟩
    · simpa only [V, reflectHalfLinePoint, one_mul, neg_one_mul, neg_mul, mul_neg]
        using hI ht
    · exact hB (by simp only [reflectHalfLinePoint, hx, neg_zero])
  -- Reflect the quenched path law at each fixed interior point.
  have hVPart : IsHalfLinePolymerPartition P Z σ₋ θ V := by
    refine ⟨hTrace, fun p => ?_⟩
    filter_upwards [hPart.2 (reflectHalfLineInterior p)] with ω hω
    obtain ⟨hD', hDpos', Q', heq⟩ := hω
    obtain ⟨hD, hDpos, Q, hRefl⟩ :=
      phiHalfLine_reflect_partition (Z ω) (Z' ω) (hRef ω) θ ⟨p.1.1.1, p.2.1⟩ p.1.1.2 hD' hDpos' Q'
    exact ⟨hD, hDpos, Q, heq.trans hRefl.symm⟩
  -- Reflect the field in the same filtration and retain the exponential moment bound.
  have hField : IsHalfLineField P W σ₋ V := by
    refine ⟨hU.1.1.1.comp (measurable_fst.prodMk (hR.measurable.comp measurable_snd)), fun p => ?_⟩
    rw [← hFil]
    exact hU.1.1.2 (reflectHalfLinePoint p)
  have hGrowth : HasHalfLineSecondMomentBound P σ₋ θ V := by
    intro T hT
    obtain ⟨C, hC⟩ := hU.2.1 T hT
    refine ⟨C, fun p hp => ?_⟩
    simpa only [V, reflectHalfLineInterior, reflectHalfLinePoint, mul_one, neg_one_mul,
      mul_neg, neg_mul, mul_assoc] using hC (reflectHalfLineInterior p) hp
  -- The same time filtration supports both noises. Conjugate the Walsh operator.
  have hWalsh := hU.1.2.2
  rw [hFil] at hWalsh
  obtain ⟨J', hJ', hM⟩ := hWalsh
  obtain ⟨J, hJ, hTransfer⟩ := exists_walshIntegral_spaceReflection P W W' hCov
    (noiseFiltration P W 0) J' hJ'
  refine ⟨V, hVPart, ⟨hField, hTrace, J, hJ, ?_⟩, hGrowth, ?_⟩
  · intro p
    let p' := reflectHalfLineInterior p
    obtain ⟨hI', X', hX', hEval⟩ := hM p'
    let N : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
    have hN : MeasurePreserving N volume volume := Measure.measurePreserving_neg volume
    have hDom : N ⁻¹' {y | 0 < σ₊.1 * y} = {y | 0 < σ₋.1 * y} := by
      ext y
      simp only [mem_preimage, mem_ofPred, N, MeasurableEquiv.neg_apply, one_mul, neg_one_mul]
    have hN' : MeasurePreserving N (volume.restrict {y | 0 < σ₋.1 * y})
        (volume.restrict {y | 0 < σ₊.1 * y}) := by
      rw [← hDom]
      exact hN.restrict_preimage_emb N.measurableEmbedding _
    -- Spatial negation carries the negative initial integral onto the positive one.
    have hDet : (∫ y in {y | 0 < σ₋.1 * y}, killedInitialIntegrand σ₋ θ p y) =
        ∫ y in {y | 0 < σ₊.1 * y}, killedInitialIntegrand σ₊ θ p' y := by
      simp only [killedInitialIntegrand_spaceReflection, Function.comp_apply]
      exact hN'.integral_comp N.measurableEmbedding _
    have hI : IntegrableOn (killedInitialIntegrand σ₋ θ p) {y | 0 < σ₋.1 * y} := by
      rw [killedInitialIntegrand_spaceReflection]
      exact (hN'.integrable_comp_emb N.measurableEmbedding).mpr hI'
    obtain ⟨X, hX, hRead⟩ := hTransfer X'
    refine ⟨hI, X, ?_, ?_⟩
    · let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
      have hF : MeasurePreserving F volume volume := (MeasurePreserving.id (volume : Measure ℝ)).prod hN
      have hRω : MeasurePreserving (fun q : Ω × (ℝ × ℝ) => (q.1, F q.2))
          (P.prod volume) (P.prod volume) := (MeasurePreserving.id P).prod hF
      filter_upwards [hX, hRω.quasiMeasurePreserving.ae_eq_comp hX'] with q hXq hX'q
      exact hXq.trans (hX'q.trans (killedWalshIntegrand_spaceReflection U p q).symm)
    · rw [hDet, hRead]
      exact hEval
  · -- The continuous coordinate map preserves continuity on the same event.
    exact hU.2.2.mono fun ω hω => hω.comp hR

/-- The polymer partition in S, `eq:phidef`, solves the Dirichlet half-line SHE
of `lem:hlSHE` with the traces in `eq:hlSHE-ic` and `eq:hlSHE-bc`. -/
theorem phiHalfLine_isMildSolution_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (σ : HalfLineSign) :
    ∃ U : halfLineDomain σ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ θ U ∧ IsHalfLineContinuousMildSolution P W σ θ U := by
  rcases σ.2 with hp | hn
  · have hσ : σ = σ₊ := Subtype.ext hp
    subst σ
    exact exists_positivePartition_continuousMildSolution P W hW Z hZ θ
  · have hσ : σ = σ₋ := Subtype.ext hn
    subst σ
    exact negativePartition_continuousMildSolution P W hW Z hZ θ

end PathLaws.KS

end
