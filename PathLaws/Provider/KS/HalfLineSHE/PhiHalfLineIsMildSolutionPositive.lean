module

public import PathLaws.Frozen.KS.HalfLineSHE.WalshTermIntegral
public import PathLaws.Frozen.KS.HalfLineSHE.IsGridMildIdentity
public import PathLaws.Frozen.KS.HalfLineSHE.IsPrecutGridField
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField
public import PathLaws.Frozen.KS.HalfLineSHE.KilledWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineSecondMomentBound
import PathLaws.Frozen.KS.HalfLineSHE.GPlusGridInitialTendsto
import PathLaws.Frozen.KS.HalfLineSHE.PhiPlusGridWalshTendsto
import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionUniqueAux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import GreensCDRP.Walsh.Defs
import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer
import PathLaws.Frozen.KS.BridgeReflection.GPlusEqReflection
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionAux
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionAux2
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Walsh.IntegralUnique
import PathLaws.Frozen.BI.P8KilledHalfLine.KilledHalfLineDensitySubprobability
import PathLaws.Frozen.KS.HalfLineSHE.HalfLineMildSolutionExists
import PathLaws.Frozen.KS.HalfLineSHE.PositiveHalfLinePoint

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology
open scoped PathLaws.KS ENNReal NNReal

/-- The positive partition version satisfies the Dirichlet mild identity
in the last display of S, `lem:hlSHE`. The three dyadic limits in
`eq:limphi`, `eq:dettermconverges`, and `eq:stochtermconverges`
identify the two sides of `eq:phiepsmild` at each fixed endpoint.
The sealed `phiPlusGrid_walsh_tendsto` supplies the common Walsh operator
and stochastic convergence using fourth moments and uniform integrability. -/
theorem exists_positivePartition_mildSolution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : halfLineDomain σ₊ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₊ θ U ∧ IsHalfLineMildSolution P W σ₊ θ U ∧
        HasHalfLineSecondMomentBound P σ₊ θ U := by
  obtain ⟨U, hU, hField, E, hE, hEae, Q, hQm, hD, hDpos, hQ, Φ, hΦ, hGrid, J, hLimits⟩ :=
    phiPlusGrid_walsh_tendsto P W hW Z hZ θ
  refine ⟨U, hU, ⟨hField, hU.1, J.1, J.2, ?_⟩, positivePartition_secondMomentBound P W hW Z hZ θ U hU⟩
  intro p
  let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
  let x : Ioi (0 : ℝ) := ⟨p.1.1.2, by simpa only [mem_Ioi, one_mul] using p.2.2⟩
  obtain ⟨X, Y, hM, -, hWlim⟩ := hLimits p
  -- Apply the endpoint limit to the same grid fields and partition as the Walsh limit.
  have hL : ∀ᵐ ω ∂P, Tendsto (fun n => Φ n t x ω) atTop (𝓝 (U p.1 ω)) := by
    filter_upwards [hEae, hU.2 p, phiPrecutGrid_dyadic_tendsto P W hW Z hZ θ t x t.2 x.2]
      with ω hω hPart hLimit
    obtain ⟨hDU, hPU, QU, hValue⟩ := hPart
    obtain ⟨hDL, hPL, QL, -, hLimit⟩ := hLimit
    let e : E := ⟨ω, hω⟩
    -- Uniqueness of the tilted law identifies all three partition formulas.
    have hULaw := eq_of_isTiltedPolymer (Z ω) (σ₊.1 * θ) t x hDL hPL QU.1 QL.1 QU.2 QL.2
    have hUEq : U p.1 ω = phiHalfLine σ₊ (Z ω) θ t x hDL hPL QL :=
      hValue.trans (congrArg (phiHalfLine σ₊ (Z ω) θ t x hDL hPL) (Subtype.ext hULaw))
    have hGridEq (n : ℕ) :
        Φ n t x ω = phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x t.2 hDL hPL QL := by
      have hCompare (a : ℝ) (ha : a = σ₊.1 * θ)
          (hDa : Integrable (tiltedPartitionWeight (Z ω) a t x t.2))
          (hPa : 0 < tiltedPartition (Z ω) a t x t.2 hDa)
          (Qa : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) a t x t.2 hDa hPa Q}) :
          phiPrecutGrid (dyadicMesh n) (Z ω) a t x t.2 hDa hPa Qa =
            phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x t.2 hDL hPL QL := by
        subst a
        have hLaw := eq_of_isTiltedPolymer (Z ω) (σ₊.1 * θ) t x hDL hPL Qa.1 QL.1 Qa.2 QL.2
        exact congrArg (phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x t.2 hDL hPL)
          (Subtype.ext hLaw)
      exact ((hΦ n).2.2 t x e).trans
        (hCompare θ (one_mul θ).symm (hD t x e) (hDpos t x e) ⟨Q t x e, hQ t x e⟩)
    rw [hUEq]
    exact hLimit.congr (fun n => (hGridEq n).symm)
  -- Apply the deterministic convolution limit at initial time zero.
  obtain ⟨hInt, hIntGrid, hInit, hInitLim⟩ := GPlusGrid_initial_tendsto θ t x t.2 x.2
  have hp : positiveHalfLinePoint t x t.2 x.2 = p := Subtype.ext (Subtype.ext rfl)
  rw [hp] at hInit hInitLim
  let d (n : ℕ) := ∫ y in Ioi 0,
    gridInitialIntegrand (dyadicMesh n) θ t x t.2 (fun y => hGrid n t x 0 y t.2) y
  let d₀ := ∫ y in Ioi 0, killedInitialIntegrand σ₊ θ p y
  have hDet : Tendsto d atTop (𝓝 d₀) := hInitLim
  simp only [one_mul]
  change IntegrableOn (killedInitialIntegrand σ₊ θ p) (Ioi 0) ∧
    ∃ Y : walshDomain P 0 (noiseFiltration P W 0),
      ((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod volume] killedWalshIntegrand σ₊ U p ∧
      U p.1 =ᵐ[P] fun ω => d₀ + (J.1 Y : Ω → ℝ) ω
  refine ⟨hInit, Y.1, Y.2, ?_⟩
  -- Use a subsequence of the stochastic convergence in probability.
  obtain ⟨ns, hns, hnsae⟩ := hWlim.exists_seq_tendsto_ae'
  have hIdent (n : ℕ) : Φ n t x =ᵐ[P] fun ω => d n + walshTerm J (X n) ω := (hM n).2
  filter_upwards [hL, hnsae, ae_all_iff.mpr hIdent] with ω hLω hWω hGridω
  have hSum := ((hDet.comp hns).add hWω).congr fun n => (hGridω (ns n)).symm
  exact tendsto_nhds_unique (hLω.comp hns) hSum

private theorem lintegral_enorm_sq {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {f : A → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num) hf).symm

private theorem enorm_sq (b : ℝ) : ‖b‖ₑ ^ 2 = ENNReal.ofReal (b ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg b), sq_abs]

/-- The pointwise comparison used in the proof of `halfLineMildSolution_unique`,
the well-posedness input preceding Dunlap–Sørensen `cor:phipmmeasurable`.
Its pointwise lemma is private, and the sealed theorem requires continuity
of both fields. Here mildness and moment bounds let the same
`halfLineDifferenceMoment_eq_zero` estimate identify a continuous version. -/
private theorem positiveMildSolution_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (θ : ℝ)
    (U V : halfLineDomain σ₊ → Ω → ℝ)
    (hU : IsHalfLineMildSolution P W σ₊ θ U) (hV : IsHalfLineMildSolution P W σ₊ θ V)
    (hUb : HasHalfLineSecondMomentBound P σ₊ θ U) (hVb : HasHalfLineSecondMomentBound P σ₊ θ V)
    (p : halfLineInterior σ₊) : U p.1 =ᵐ[P] V p.1 := by
  classical
  obtain ⟨hUm, -, J, hJ, hUeq⟩ := hU
  obtain ⟨hVm, -, K, hK, hVeq⟩ := hV
  rw [walshIntegral_unique P W 0 (noiseFiltration P W 0) K J hK hJ] at hVeq
  let A : Set (Ω × (ℝ × ℝ)) := {z | 0 < z.2.1 ∧ 0 < z.2.2}
  let read (z : A) := (positiveHalfLinePoint z.1.2.1 z.1.2.2 z.2.1 z.2.2).1
  let D : Ω × (ℝ × ℝ) → ℝ := fun z =>
    if h : z ∈ A then U (read ⟨z, h⟩) z.1 - V (read ⟨z, h⟩) z.1 else 0
  have hDm : Measurable D := by
    have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_const measurable_snd.snd)
    have hRead : Measurable fun z : A => (z.1.1, read z) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
    exact ((hUm.1.comp hRead).sub (hVm.1.comp hRead)).dite measurable_const hA
  let f (s y : ℝ) := ∫⁻ ω, ‖D (ω, (s, y))‖ₑ ^ 2 ∂P
  have hfm : Measurable (fun q : ℝ × ℝ => f q.1 q.2) := (hDm.enorm.pow_const 2).lintegral_prod_left'
  -- Cancel the deterministic term and use the Walsh isometry on the difference.
  have hVol (t : ℝ) (ht : 0 < t) (x : ℝ) :
      f t x ≤ ∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * f s y := by
    as_aux_lemma =>
      by_cases hx : 0 < x
      · let q := positiveHalfLinePoint t x ht hx
        obtain ⟨-, X, hX, hUX⟩ := hUeq q
        obtain ⟨-, Y, hY, hVY⟩ := hVeq q
        let R : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) := X - Y
        have hDiff : (fun ω => D (ω, (t, x))) =ᵐ[P] (J (X - Y) : Ω → ℝ) := by
          rw [map_sub]
          filter_upwards [hUX, hVY, Lp.coeFn_sub (J X) (J Y)] with ω h1 h2 h3
          rw [show D (ω, (t, x)) = U q.1 ω - V q.1 ω from dite_eq_left ⟨ht, hx⟩,
            h1, h2, h3, Pi.sub_apply]
          ring
        have hReadout : f t x = ∫⁻ z, ‖R z‖ₑ ^ 2 ∂P.prod volume := by
          calc
            _ = ∫⁻ ω, ‖(J (X - Y) : Ω → ℝ) ω‖ₑ ^ 2 ∂P :=
              lintegral_congr_ae (hDiff.mono fun _ h => congrArg (fun b : ℝ => ‖b‖ₑ ^ 2) h)
            _ = _ := by
              rw [lintegral_enorm_sq _ (Lp.aestronglyMeasurable _),
                lintegral_enorm_sq _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def, ← Lp.enorm_def,
                LinearIsometry.enorm_map]
              rfl
        let a : ℝ × ℝ → ℝ≥0∞ := (Ioo 0 t ×ˢ univ).indicator
          (fun z => ENNReal.ofReal (heat (t - z.1) (x - z.2) ^ 2))
        have ha : Measurable a :=
          ((measurable_heat.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).pow_const 2).ennreal_ofReal.indicator
              (measurableSet_Ioo.prod MeasurableSet.univ)
        have hR : (R : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod volume]
            (fun z => killedWalshIntegrand σ₊ U q z - killedWalshIntegrand σ₊ V q z) :=
          (Lp.coeFn_sub _ _).trans (hX.sub hY)
        -- Bound the killed kernel by the free kernel in the open strip.
        have hLe : ∀ᵐ z ∂P.prod volume, ‖R z‖ₑ ^ 2 ≤ a z.2 * ‖D z‖ₑ ^ 2 := by
          filter_upwards [hR] with z hz
          rw [hz]
          by_cases hs : z.2.1 ∈ Ioo 0 t ∧ 0 < z.2.2
          · have hp : z.2.1 ∈ Ioo 0 q.1.1.1 ∧ 0 < σ₊.1 * z.2.2 := by simpa only [q, positiveHalfLinePoint, one_mul] using hs
            have hd : z ∈ A := ⟨hs.1.1, hs.2⟩
            have h0 : 0 ≤ GPlus t x z.2.1 z.2.2 hs.1.2 :=
              (PathLaws.killedHalfLineDensity_subprobability _ _).1 _
            have h1 : GPlus t x z.2.1 z.2.2 hs.1.2 ≤ heat (t - z.2.1) (x - z.2.2) := by
              rw [GPlus_eq_reflection, ite_eq_left ⟨hx.le, hs.2.le⟩, mul_one]
              exact sub_le_self _ (HeatKernel.heat_nonneg _ _)
            rw [killedWalshIntegrand, dite_eq_left hp, killedWalshIntegrand, dite_eq_left hp,
              ← mul_sub, enorm_mul, mul_pow, enorm_sq]
            simp only [one_mul, q, positiveHalfLinePoint, a, indicator_of_mem
              (show z.2 ∈ Ioo 0 t ×ˢ univ from ⟨hs.1, mem_univ _⟩)]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 2))
              (by rw [show D z = _ from dite_eq_left hd]; exact le_rfl)
          · have hp : ¬ (z.2.1 ∈ Ioo 0 q.1.1.1 ∧ 0 < σ₊.1 * z.2.2) := by
              simpa only [q, positiveHalfLinePoint, one_mul] using hs
            simp only [killedWalshIntegrand, dite_eq_right hp, sub_self, enorm_zero,
              zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
        rw [hReadout]
        refine (lintegral_mono_ae hLe).trans_eq ?_
        rw [lintegral_prod_symm' (fun z : Ω × (ℝ × ℝ) => a z.2 * ‖D z‖ₑ ^ 2)
          ((ha.comp measurable_snd).mul (hDm.enorm.pow_const 2))]
        have hSpace (z : ℝ × ℝ) : (∫⁻ ω, a z * ‖D (ω, z)‖ₑ ^ 2 ∂P) = a z * f z.1 z.2 :=
          lintegral_const_mul _ ((hDm.comp measurable_prodMk_right).enorm.pow_const 2)
        simp only [hSpace]
        rw [Measure.volume_eq_prod, lintegral_prod (fun z => a z * f z.1 z.2) (ha.mul hfm).aemeasurable,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Ioo 0 t
        · simp only [a, Set.mem_prod, hs, mem_univ, and_self, indicator_of_mem]
        · simp only [a, Set.mem_prod, hs, false_and, not_false_eq_true, indicator_of_notMem,
            zero_mul, lintegral_zero]
      · have hZero (ω : Ω) : D (ω, (t, x)) = 0 := dite_eq_right fun h => hx h.2
        simp only [f, hZero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  -- Use the finite-horizon growth bound to start the sealed uniqueness iteration.
  let T := p.1.1.1
  obtain ⟨cU, hcU⟩ := hUb T p.2.1
  obtain ⟨cV, hcV⟩ := hVb T p.2.1
  let C := max (2 * (cU + cV)) 0
  have hb (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) :
      f s y ≤ ENNReal.ofReal (C * Real.exp (2 * θ * y)) := by
    by_cases hy : 0 < y
    · let q := positiveHalfLinePoint s y hs.1 hy
      obtain ⟨hiU, hvU⟩ := hcU q hs.2
      obtain ⟨hiV, hvV⟩ := hcV q hs.2
      obtain ⟨-, hM⟩ := positiveDifference_secondMoment_le P (U q.1) (V q.1)
        (cU := cU) (cV := cV) (w := Real.exp (2 * θ * y))
        (hUm.1.comp measurable_prodMk_right) (hVm.1.comp measurable_prodMk_right) hiU hiV
        (by simpa only [mul_one, q, positiveHalfLinePoint] using hvU)
        (by simpa only [mul_one, q, positiveHalfLinePoint] using hvV)
      have hD (ω : Ω) : D (ω, (s, y)) = U q.1 ω - V q.1 ω := dite_eq_left ⟨hs.1, hy⟩
      simp only [f, hD]
      exact hM.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · have hZero (ω : Ω) : D (ω, (s, y)) = 0 := dite_eq_right fun h => hy h.2
      simp only [f, hZero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  have hZeroInt : f p.1.1.1 p.1.1.2 = 0 :=
    halfLineDifferenceMoment_eq_zero (2 * θ) T C (le_max_right _ _) (fun q => f q.1 q.2)
      hb (fun t ht x => hVol t ht.1 x) T ⟨p.2.1, le_rfl⟩ p.1.1.2
  have hAE := (lintegral_eq_zero_iff ((hDm.comp measurable_prodMk_right).enorm.pow_const 2)).mp hZeroInt
  filter_upwards [hAE] with ω hω
  have hx : 0 < p.1.1.2 := by simpa only [one_mul] using p.2.2
  have hD : D (ω, p.1.1) = U p.1 ω - V p.1 ω := by
    exact dite_eq_left (show (ω, p.1.1) ∈ A from ⟨p.2.1, hx⟩)
  change ‖D (ω, p.1.1)‖ₑ ^ 2 = 0 at hω
  simpa only [hD, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), enorm_eq_zero, sub_eq_zero] using hω

/-- The positive partition in S, `lem:hlSHE`, has the continuous Picard version
of `halfLineMildSolution_exists` by the well-posedness argument preceding
`cor:phipmmeasurable`. -/
theorem exists_positivePartition_continuousMildSolution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : halfLineDomain σ₊ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₊ θ U ∧ IsHalfLineContinuousMildSolution P W σ₊ θ U := by
  obtain ⟨U, hPart, hMild, hB⟩ := exists_positivePartition_mildSolution P W hW Z hZ θ
  obtain ⟨V, hV⟩ := halfLineMildSolution_exists P W hW θ σ₊
  -- Compare at each fixed interior point, then use the Picard field with both traces.
  have hEq (p : halfLineInterior σ₊) : V p.1 =ᵐ[P] U p.1 :=
    (positiveMildSolution_pointwise P W θ U V hMild hV.1 hB hV.2.1 p).symm
  exact ⟨V, halfLinePolymerPartition_of_pointwise_ae_eq P Z σ₊ θ U V hPart hV.1.2.1 hEq, hV⟩
end PathLaws.KS

end
