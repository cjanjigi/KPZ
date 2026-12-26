module

public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineRawNoiseSigma
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.Superposition
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Covariance
import GreensCDRP.Frozen.Continuity.NormalizedGreenFieldQuarticBoundsAe
import GreensCDRP.KarlinMcGregor.TransitionMarginals
import GreensCDRP.KarlinMcGregor.BoundaryDomains
import GreensCDRP.InitialConditions.PreservationICM
import GreensCDRP.Polymer.OneSidedConditioning
import GreensCDRP.Polymer.InteriorGreenTest
import GreensCDRP.Topology.ICM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import GreensCDRP.Frozen.Polymer.P2pPolymerLintegralPathHolderSeminormLeAe
import GreensCDRP.Polymer.MixtureIntegral
import GreensCDRP.Polymer.HolderMeasurable
import GreensCDRP.Convergence.ICMPolynomialGaussianBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The two raw noise sigma-algebras in Dunlap–Sørensen, `cor:phipmmeasurable`,
are independent. As in `GreensCDRP.indep_noiseSigma_noiseSigma_top`, the joint
Gaussian family has zero cross-covariances because the overlaps are null. -/
theorem indep_halfLineRawNoiseSigma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) :
    Indep (halfLineRawNoiseSigma W σ₊) (halfLineRawNoiseSigma W σ₋) P := by
  let f (σ : HalfLineSign) (A : HalfLineNoiseSet σ) :
      Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
    indicatorConstLp 2 A.2.2.1 A.2.2.2 (1 : ℝ)
  -- The two support sets meet only where the spatial coordinate is zero.
  have haxis : (volume : Measure (ℝ × ℝ)) (univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have horth (A : HalfLineNoiseSet σ₊) (B : HalfLineNoiseSet σ₋) :
      inner ℝ (f σ₊ A) (f σ₋ B) = 0 := by
    have hsub : A.1 ∩ B.1 ⊆ univ ×ˢ ({0} : Set ℝ) := by
      intro p hp
      have hpPos := (A.2.1 hp.1).2.1
      have hpNeg := (B.2.1 hp.2).2.1
      change 0 ≤ (1 : ℝ) * p.2 at hpPos
      change 0 ≤ (-1 : ℝ) * p.2 at hpNeg
      exact ⟨mem_univ _, mem_singleton_iff.mpr (by linarith only [hpPos, hpNeg])⟩
    change inner ℝ (indicatorConstLp 2 A.2.2.1 A.2.2.2 (1 : ℝ))
      (indicatorConstLp 2 B.2.2.1 B.2.2.2 (1 : ℝ)) = 0
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one A.2.2.1 B.2.2.1 A.2.2.2 B.2.2.2,
      measureReal_def, measure_mono_null hsub haxis, ENNReal.toReal_zero]
  -- The increments are restrictions of a single Gaussian process.
  let X (σ : HalfLineSign) (A : HalfLineNoiseSet σ) := W (f σ A)
  have hG : IsGaussianProcess (Sum.elim (X σ₊) (X σ₋)) P := by
    have h := hW.2.1.comp_right (Sum.elim (f σ₊) (f σ₋))
    have he : W ∘ Sum.elim (f σ₊) (f σ₋) = Sum.elim (X σ₊) (X σ₋) := by
      funext i
      cases i <;> rfl
    rwa [he] at h
  have hcov (A : HalfLineNoiseSet σ₊) (B : HalfLineNoiseSet σ₋) :
      cov[X σ₊ A, X σ₋ B; P] = 0 := by
    change cov[W (f σ₊ A), W (f σ₋ B); P] = 0
    rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval (f σ₊ A)).memLp_two
      (hW.2.1.hasGaussianLaw_eval (f σ₋ B)).memLp_two,
      (hW.2.2.1 (f σ₊ A)).2, (hW.2.2.1 (f σ₋ B)).2]
    change (∫ ω, W (f σ₊ A) ω * W (f σ₋ B) ω ∂P) - 0 * 0 = 0
    rw [(hW.2.2.2.2 (f σ₊ A) (f σ₋ B)).2, horth, mul_zero, sub_zero]
  have hind := hG.indepFun_of_covariance_eq_zero
    (fun A => (hW.1 (f σ₊ A)).aemeasurable)
    (fun B => (hW.1 (f σ₋ B)).aemeasurable) hcov
  -- Reading the entire family generates exactly the sigma-algebra of the increments.
  rw [IndepFun_iff_Indep] at hind
  have hcomap (σ : HalfLineSign) :
      MeasurableSpace.comap (fun ω A => X σ A ω) MeasurableSpace.pi =
        halfLineRawNoiseSigma W σ := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, halfLineRawNoiseSigma]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rwa [hcomap, hcomap] at hind

/-- The mild and moment identities used for Dunlap–Sørensen, `cor:phipmmeasurable`,
transfer to the indistinguishable raw version supplied by
`PathLaws.KS.halfLineMildSolution_measurable`. -/
theorem isHalfLineContinuousMildSolution_of_indistinguishable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (σ : HalfLineSign) (θ : ℝ)
    {U V : halfLineDomain σ → Ω → ℝ}
    (hU : IsHalfLineContinuousMildSolution P W σ θ U)
    (hV : IsHalfLineField P W σ V) (htrace : HasHalfLineTraces σ θ V)
    (he : ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω) :
    IsHalfLineContinuousMildSolution P W σ θ V := by
  obtain ⟨⟨_, _, J, hJ, hmild⟩, hmoment, hcont⟩ := hU
  refine ⟨⟨hV, htrace, J, hJ, ?_⟩, ?_, ?_⟩
  · intro p
    obtain ⟨hi, X, hX, hread⟩ := hmild p
    -- A common sample equality gives equality of the integrands for product measure.
    have hprod : ∀ᵐ q ∂P.prod (volume : Measure (ℝ × ℝ)), ∀ p, U p q.1 = V p q.1 :=
      Measure.quasiMeasurePreserving_fst.ae he
    have hk : killedWalshIntegrand σ U p =ᵐ[P.prod volume] killedWalshIntegrand σ V p := by
      filter_upwards [hprod] with q hq
      unfold killedWalshIntegrand
      split
      · rw [hq]
      · rfl
    have heRead : V p.1 =ᵐ[P] U p.1 := he.mono fun ω hω => (hω p.1).symm
    exact ⟨hi, X, hX.trans hk, heRead.trans hread⟩
  · intro T hT
    obtain ⟨C, hC⟩ := hmoment T hT
    refine ⟨C, fun p hp => ?_⟩
    obtain ⟨hi, hle⟩ := hC p hp
    have hs : (fun ω => |U p.1 ω| ^ 2) =ᵐ[P] fun ω => |V p.1 ω| ^ 2 :=
      he.mono fun ω hω => congrArg (fun u : ℝ => |u| ^ 2) (hω p.1)
    exact ⟨hi.congr hs, (integral_congr_ae hs).symm.trans_le hle⟩
  · filter_upwards [hcont, he] with ω hc hω
    exact hc.congr hω

/-- A test of the polymer prefix at a fixed cut, weighted by the full partition,
depends continuously on the terminal parameters beyond that cut. This uses
`GreensCDRP.m2mPolymer_condExp_prefix_ae` and `GreensCDRP.kmg_backward_marginal`
for the truncated survival test in Dunlap–Sørensen, `eq:phidef`. -/
theorem continuous_partitionWeighted_prefix_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r : ℝ) (hr : 0 < r) (μ : ↥icm)
      (R : ℝ → PathLaw 0 r)
      (_ : ∀ y, ∃ H, IsM2MPolymer (Z ω) 1 0 r hr μ.1 (Measure.dirac y) H (R y))
      (F : GreensCDRP.Path 0 r → ℝ) (_ : Measurable F) (_ : ∀ X, |F X| ≤ 1)
      (M : (p : Ioi r × ℝ) → PathLaw 0 p.1.1)
      (_ : ∀ p, ∃ H, IsM2MPolymer (Z ω) 1 0 p.1.1 (hr.trans p.1.2)
        μ.1 (Measure.dirac p.2) H (M p)),
      (∀ p : Ioi r × ℝ, Integrable (fun X => F (restrictPath le_rfl p.1.2.le X))
        (M p).toMeasure) ∧
      Continuous (fun p : Ioi r × ℝ =>
        (superposition (Z ω) 1 0 p.1.1 p.2 (hr.trans p.1.2) μ.1).toReal *
          ∫ X, F (restrictPath le_rfl p.1.2.le X) ∂(M p).toMeasure) := by
  filter_upwards [m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ,
    kmg_backward_marginal Ω P W hW Z hZ, kmg_domains_ae Ω P W hW Z hZ,
    isRnField_superposition_withDensity_mem_icm Ω P W hW Z hZ,
    normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ] with ω hprefix hmarg hdom hpres hgrowth
  intro r hr μ R hR F hF hFbound M hM
  let ν : ↥icm := ⟨volume.withDensity (fun y => superposition (Z ω) 1 0 r y hr μ.1),
    (hpres μ.1 μ.1 μ.2 μ.2 0 r 1 hr).1⟩
  let g (y : ℝ) := pathExpectation (R y) F
  let I (p : Ioi r × ℝ) (y : ℝ) :=
    greenFunction (Z ω) 1 r y p.1.1 p.2 p.1.2 * g y
  have hpref (p : Ioi r × ℝ) :=
    hprefix 1 0 r p.1.1 hr p.1.2 μ
      ⟨Measure.dirac p.2, by
        refine ⟨Measure.dirac_ne_zero, fun b _ => ?_⟩
        rw [lintegral_dirac]
        exact ENNReal.ofReal_lt_top⟩
      (M p) (hM p) R hR F hF ⟨1, hFbound⟩
  have hgm : Measurable g := (hpref (⟨r + 1, by simp⟩, 0)).2.2.1
  have hg (y : ℝ) : |g y| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa only [g, pathExpectation, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (R y).toMeasure)
        (ae_of_all _ fun X => (Real.norm_eq_abs (F X)).symm ▸ hFbound X))
  have hIc (y : ℝ) : Continuous (fun p => I p y) := by
    exact ((continuous_greenFunction_strict_parameters (Z ω)).comp
      (show Continuous (fun p : Ioi r × ℝ =>
        (⟨(1, r, y, p.1.1, p.2), p.1.2⟩ :
          {q : ℝ × ℝ × ℝ × ℝ × ℝ // q.2.1 < q.2.2.2.1})) by fun_prop)).mul continuous_const
  have hquartic (T B : ℝ) (hT : 1 < T) (hB : 1 < B) :
      ∃ C : ℝ, 0 < C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
        s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
        |normalizedGreen (Z ω) β s y t x h| ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    obtain ⟨C, hC, hbound⟩ := hgrowth T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
    refine ⟨C, hC, fun s y t x β h hs ht hb => ?_⟩
    obtain ⟨hlo, hhi⟩ := hbound s y t x β h hs ht hb
    exact (abs_of_nonneg ((by positivity : 0 ≤ C⁻¹ * (1 + |x| ^ (4 : ℝ) +
      |y| ^ (4 : ℝ))⁻¹).trans hlo)).symm ▸ hhi
  have hIm (p : Ioi r × ℝ) : Measurable (I p) :=
    (measurable_segment_green (Z ω) 1 r p.1.1 p.1.2 id
      (fun _ => p.2) measurable_id measurable_const).mul hgm
  -- On a neighborhood beyond the cut, one positive-gap Gaussian dominates the numerator.
  have hIt : Continuous (fun p => ∫ y, I p y ∂ν.1) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let T := r + p.1.1 + 2
    let L := |p.2| + 1
    let a := (p.1.1 - r) / 2
    have hgap : r < p.1.1 := p.1.2
    have hT : 1 < T := by dsimp [T]; linarith only [hr, hgap]
    have hL : 0 < L := by dsimp [L]; positivity
    have ha : 0 < a := half_pos (sub_pos.mpr hgap)
    obtain ⟨C, hC, henv⟩ := exists_green_gap_envelope (Z ω) T 2 L a
      (zero_lt_one.trans hT) hL ha (hquartic T 2 hT (by norm_num))
    let b := 1 / (16 * T)
    have hb : 0 < b := by dsimp [b]; positivity
    have hbound := (integrable_exp_of_mem_icm_union_zero (Or.inl ν.2) hb).const_mul C
    refine continuousAt_of_dominated (F := I) (Eventually.of_forall fun q => (hIm q).aestronglyMeasurable)
      ?_ hbound (ae_of_all _ fun y => (hIc y).continuousAt)
    have htt : |p.1.1| < T := by rw [abs_of_pos (hr.trans hgap)]; dsimp [T]; linarith only [hr]
    have hrt : |r| ≤ T := by rw [abs_of_pos hr]; dsimp [T]; linarith only [hr, hgap]
    have hal : a < p.1.1 - r := half_lt_self (sub_pos.mpr hgap)
    have htime : Continuous (fun q : Ioi r × ℝ => q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    filter_upwards [htime.abs.continuousAt.eventually_lt_const htt,
      continuous_snd.abs.continuousAt.eventually_lt_const (show |p.2| < L by dsimp [L]; linarith),
      (htime.sub continuous_const).continuousAt.eventually_const_lt hal] with q hq hx hgapq
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, show I q y = _ * g y from rfl, abs_mul]
      have he := (henv r q.1.1 1 q.2 y q.1.2 (abs_le.mp hrt) (abs_le.mp hq.le)
        (by norm_num) (abs_le.mp hx.le) hgapq.le).2
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg y)).trans (by
        simpa only [b, one_div, div_eq_mul_inv, one_mul, mul_comm] using he)
  refine ⟨fun p => (hpref p).1, hIt.congr ?_⟩
  intro p
  let ev : GreensCDRP.Path 0 p.1.1 → ℝ := fun X => X ⟨r, hr.le, p.1.2.le⟩
  have hev : Measurable ev := ContinuousMap.measurable_eval _
  let hd := (hdom 1 0 r p.1.1 hr p.1.2 μ μ).2
  let k := kmgBackwardKernel (Z ω) 1 0 r p.1.1 hr p.1.2 μ hd p.2
  let d := (superposition (Z ω) 1 0 p.1.1 p.2 (hr.trans p.1.2) μ.1).toReal
  have hdpos : 0 < d := ENNReal.toReal_pos (hd.2 p.2).1.ne' (hd.2 p.2).2.ne
  obtain ⟨hkm, hk0, _, _, hmap⟩ := hmarg 1 0 r p.1.1 p.2 hr p.1.2 μ hd (M p) (hM p)
  have hms : (⨆ v : {v : Icc (0 : ℝ) p.1.1 //
      (⟨r, hr.le, p.1.2.le⟩ : Icc 0 p.1.1) ≤ v},
      (borel ℝ).comap (fun X : GreensCDRP.Path 0 p.1.1 => X v.1)) ≤
      (inferInstance : MeasurableSpace (GreensCDRP.Path 0 p.1.1)) := by
    apply iSup_le
    intro v
    rw [← (BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ)]
    exact (ContinuousMap.measurable_eval (Y := ℝ) v.1).comap_le
  have hmean : (∫ X, F (restrictPath le_rfl p.1.2.le X) ∂(M p).toMeasure) =
      ∫ X, g (ev X) ∂(M p).toMeasure :=
    (integral_condExp (μ := (M p).toMeasure)
      (f := fun X => F (restrictPath le_rfl p.1.2.le X)) hms).symm.trans
        (integral_congr_ae (hpref p).2.2.2.2)
  -- Conditioning puts the cut coordinate under the backward kernel.
  change (∫ y, I p y ∂ν.1) = d * _
  rw [hmean, ← integral_map hev.aemeasurable hgm.aestronglyMeasurable, hmap]
  have hfden : Measurable (ENNReal.ofReal ∘ k) := hkm.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume) hfden
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g, ← integral_const_mul]
  -- Multiplying by the full partition cancels the backward normalizer.
  change (∫ y, I p y ∂ν.1) = ∫ y, d * ((ENNReal.ofReal (k y)).toReal • g y)
  rw [integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change _ • I p y = d * (ENNReal.ofReal (k y)).toReal • g y
      rw [ENNReal.toReal_ofReal (show 0 ≤ k y from hk0 y), smul_eq_mul, smul_eq_mul]
      change _ * (_ * _) = d * ((_ * _ / d) * _)
      field_simp
  · let : SigmaFinite μ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl μ.2)
    exact (measurable_segment_green (Z ω) 1 0 r hr Prod.snd Prod.fst
      measurable_snd measurable_fst).ennreal_ofReal.lintegral_prod_right'
  · exact ae_of_all _ fun y => (hd.1 y).2

/-- The partition-weighted polymer Hölder moment is bounded on any interior box
of terminal parameters. The mixture formula `GreensCDRP.lintegral_isM2MPolymer_provider`
integrates `GreensCDRP.p2pPolymer_lintegral_pathHolderSeminorm_le_ae` against the
Green endpoint weights, for the survival approximation in `eq:phidef`. -/
theorem partitionWeighted_holder_le_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (μ : ↥icm) (T L a : ℝ), 1 < T → 0 < L → 0 < a →
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (t x : ℝ) (ht : 0 < t),
        a ≤ t → t ≤ T → |x| ≤ L → ∀ (M : PathLaw 0 t),
          (∃ Q, IsM2MPolymer (Z ω) 1 0 t ht μ.1 (Measure.dirac x) Q M) →
          superposition (Z ω) 1 0 t x ht μ.1 *
            (∫⁻ X, pathHolderSeminorm (1 / 4) X ∂M.toMeasure) ≤ C := by
  filter_upwards [p2pPolymer_lintegral_pathHolderSeminorm_le_ae Ω P W hW Z hZ,
    normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ] with ω hholder hgrowth
  intro μ T L a hT hL ha
  have hB : (1 : ℝ) < 2 := by norm_num
  obtain ⟨J, hJ, hj⟩ := hholder T 2 (1 / 4) (1 / 2) a hT hB (by norm_num) (by norm_num) ha
  obtain ⟨K, hK, hk⟩ := hgrowth T 2 (zero_lt_one.trans hT) (by norm_num)
  obtain ⟨D, hD, henv⟩ := exists_green_gap_envelope (Z ω) T 2 L a
    (zero_lt_one.trans hT) hL ha ⟨K, hK, fun s y t x β h hs ht hb => by
      obtain ⟨hlo, hhi⟩ := hk s y t x β h hs ht hb
      unfold normalizedGreen
      rw [abs_of_nonneg ((by positivity : 0 ≤ K⁻¹ *
        (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹).trans hlo)]
      exact hhi⟩
  let b := 1 / (16 * T)
  have hb : 0 < b := by dsimp [b]; positivity
  have hgauss : (∫⁻ y, ENNReal.ofReal ((1 + |y| ^ (26 : ℝ)) *
      Real.exp (-(b * y ^ 2))) ∂μ.1) < ∞ := by
    let : TopologicalSpace ↥icm := TopologicalSpace.induced
      (fun m : ↥icm => (⟨m.1, Or.inl m.2⟩ : ↥(icm ∪ {0}))) icmTopology
    simpa only [ciSup_const] using
      (iSup_lintegral_polynomial_gauss_lt_top_of_tendsto_icm (fun _ : ℕ => μ) μ
        tendsto_const_nhds 26 b (by norm_num) hb)
  let A := D * J * (1 + L ^ (26 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let f (y : ℝ) := (1 + |y| ^ (26 : ℝ)) * Real.exp (-(b * y ^ 2))
  refine ⟨ENNReal.ofReal A * (∫⁻ y, ENNReal.ofReal (f y) ∂μ.1),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss, ?_⟩
  intro t x ht hat htT hx M hM
  obtain ⟨Q, hQ⟩ := hM
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hbox : t ∈ Icc (-T) T := ⟨by linarith, htT⟩
  have htemp : (1 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hpart : measureToMeasurePartitionFunction (Z ω) 1 0 t ht μ.1 (Measure.dirac x) =
      superposition (Z ω) 1 0 t x ht μ.1 := by
    simp only [measureToMeasurePartitionFunction, lintegral_dirac]
  rw [lintegral_isM2MPolymer_provider (Z ω) 1 0 t ht μ.1 (Measure.dirac x) Q M hQ _
    (measurable_pathHolder 0 t (1 / 4)), ← hpart, ← mul_assoc,
    ENNReal.mul_inv_cancel hQ.2.2.1.ne' hQ.2.2.2.1.ne, one_mul]
  simp only [lintegral_dirac]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal A * ENNReal.ofReal (f y) ∂μ.1 := by
      apply lintegral_mono
      intro y
      have he := (henv 0 t 1 x y ht hzero hbox htemp (abs_le.mp hx) (by simpa using hat)).2
      have hjy := hj 1 0 y t x ht hzero hbox htemp (by simpa using hat) (Q y x) (hQ.2.1 y x)
      have hjy' : (∫⁻ X, pathHolderSeminorm (1 / 4) X ∂(Q y x).toMeasure) ≤
          ENNReal.ofReal (J * ((1 + L ^ (26 : ℝ)) * (1 + |y| ^ (26 : ℝ)))) := by
        apply hjy.trans
        rw [show (4 + 2 * (1 / 2)) / (1 - 2 * (1 / 4)) + 16 = (26 : ℝ) by norm_num]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hJ.le
        have hpow := Real.rpow_le_rpow (abs_nonneg x) hx (by norm_num : (0 : ℝ) ≤ 26)
        have hmul : 0 ≤ L ^ (26 : ℝ) * |y| ^ (26 : ℝ) := by positivity
        nlinarith only [hpow, hmul]
      calc
        _ ≤ ENNReal.ofReal (D * Real.exp (-(y ^ 2 / (16 * T)))) *
            ENNReal.ofReal (J * ((1 + L ^ (26 : ℝ)) * (1 + |y| ^ (26 : ℝ)))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)) hjy'
        _ = ENNReal.ofReal A * ENNReal.ofReal (f y) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.exp (-(y ^ 2 / (16 * T)))),
            ← ENNReal.ofReal_mul hA]
          dsimp only [A, f, b]
          rw [show 1 / (16 * T) * y ^ 2 = y ^ 2 / (16 * T) by ring]
          ring_nf
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The signed strict survival test of Dunlap–Sørensen, `eq:phidef`,
requires every path value to be strictly in the chosen half-line. -/
def signedSurvival (σ : HalfLineSign) (t : ℝ) : Set (GreensCDRP.Path 0 t) :=
  {X | ∀ u, 0 < σ.1 * X u}

/-- The test in `eq:phidef` is Borel by the compact-open topology on paths. -/
theorem measurableSet_signedSurvival (σ : HalfLineSign) (t : ℝ) :
    MeasurableSet (signedSurvival σ t) := by
  have he : signedSurvival σ t =
      {X : GreensCDRP.Path 0 t | range X ⊆ (fun v : ℝ => σ.1 * v) ⁻¹' Ioi 0} := by
    ext X
    simp only [signedSurvival, mem_ofPred_eq, range_subset_iff, mem_preimage, mem_Ioi]
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_range_subset
    (isOpen_Ioi.preimage (continuous_const.mul continuous_id))).measurableSet

/-- If a path survives to the cut but not to the terminal time, its oscillation
on the final interval is at least the signed endpoint height. Markov's
inequality for the Hölder seminorm bounds the difference of the two weighted
survival readouts in Dunlap–Sørensen, `eq:phidef`. -/
theorem partitionWeighted_survival_sub_le
    (σ : HalfLineSign) (r t x d D : ℝ) (hr : 0 < r) (hrt : r < t)
    (hd : 0 < d) (hx : d ≤ σ.1 * x) (hD : 0 ≤ D)
    (M : PathLaw 0 t) (hpin : ∀ᵐ X ∂M.toMeasure, X ⟨t, (hr.trans hrt).le, le_rfl⟩ = x)
    (C : ℝ≥0∞) (hC : C < ∞)
    (hbound : ENNReal.ofReal D * (∫⁻ X, pathHolderSeminorm (1 / 4) X ∂M.toMeasure) ≤ C) :
    Integrable (fun X => (signedSurvival σ r).indicator (fun _ => (1 : ℝ))
      (restrictPath le_rfl hrt.le X)) M.toMeasure ∧
    |D * (∫ X, (signedSurvival σ r).indicator (fun _ => (1 : ℝ))
        (restrictPath le_rfl hrt.le X) ∂M.toMeasure) -
      D * M.toMeasure.real (signedSurvival σ t)| ≤ C.toReal * ((t - r) ^ (1 / 4 : ℝ) / d) := by
  let A := signedSurvival σ t
  let B := (restrictPath (s := 0) le_rfl hrt.le) ⁻¹' signedSurvival σ r
  have hA : MeasurableSet A := measurableSet_signedSurvival σ t
  have hB : MeasurableSet B :=
    (measurableSet_signedSurvival σ r).preimage
      (ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _)
  have hAB : A ⊆ B := by
    intro X hX u
    exact hX ⟨u.1, u.2.1, u.2.2.trans hrt.le⟩
  have hF : (fun X => (signedSurvival σ r).indicator (fun _ => (1 : ℝ))
      (restrictPath le_rfl hrt.le X)) = B.indicator (fun _ => 1) := rfl
  refine ⟨by rw [hF]; exact (integrable_const _).indicator hB, ?_⟩
  let δ := (t - r) ^ (1 / 4 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (sub_pos.mpr hrt) _
  have hq : 0 < d / δ := div_pos hd hδ
  let q := ENNReal.ofReal (d / δ)
  let S := {X : GreensCDRP.Path 0 t | q ≤ pathHolderSeminorm (1 / 4) X}
  have hsub : ∀ᵐ X ∂M.toMeasure, X ∈ B \ A → X ∈ S := by
    filter_upwards [hpin] with X hX hbad
    obtain ⟨u, hu⟩ : ∃ u : Icc (0 : ℝ) t, σ.1 * X u ≤ 0 := by
      have hn := hbad.2
      change ¬ (∀ u : Icc (0 : ℝ) t, 0 < σ.1 * X u) at hn
      push Not at hn
      exact hn
    have hru : r < u.1 := by
      by_contra! hle
      exact (not_lt_of_ge hu) (hbad.1 ⟨u.1, u.2.1, hle⟩)
    let v : Icc (0 : ℝ) t := ⟨t, (hr.trans hrt).le, le_rfl⟩
    have huv : u ≠ v := by
      intro he
      rw [he, hX] at hu
      exact (hd.trans_le hx).not_ge hu
    have hgap : 0 < |u.1 - v.1| := abs_pos.mpr (fun he => huv (Subtype.ext (sub_eq_zero.mp he)))
    have hgap' : |u.1 - v.1| ≤ t - r := by
      change |u.1 - t| ≤ t - r
      rw [abs_of_nonpos (sub_nonpos.mpr u.2.2)]
      linarith only [hru]
    have hpow := Real.rpow_le_rpow hgap.le hgap' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hinc : d ≤ |X u - X v| := by
      rw [hX]
      rcases σ.2 with h | h
      · rw [h, one_mul] at hu hx
        exact (show d ≤ -(X u - x) by linarith only [hu, hx]).trans (neg_le_abs _)
      · rw [h, neg_one_mul] at hu hx
        exact (show d ≤ X u - x by linarith only [hu, hx]).trans (le_abs_self _)
    have hratio : d / δ ≤ |X u - X v| / |u.1 - v.1| ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hinc hδ.le |>.trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hgap _) hpow)
    exact (ENNReal.ofReal_le_ofReal hratio).trans
      (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl)))
  have hμ := measure_mono_ae hsub
  have htail : q * (ENNReal.ofReal D * M.toMeasure (B \ A)) ≤ C := by
    rw [mul_left_comm]
    exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl hμ).trans
      (mul_meas_ge_le_lintegral (measurable_pathHolder 0 t (1 / 4)) q))).trans hbound
  have hreal := ENNReal.toReal_mono hC.ne htail
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hD] at hreal
  rw [hF, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, ← mul_sub]
  have hdiff : M.toMeasure.real B - M.toMeasure.real A = M.toMeasure.real (B \ A) := by
    rw [measureReal_sdiff' hA, union_eq_self_of_subset_right hAB]
  change |D * (M.toMeasure.real B - M.toMeasure.real A)| ≤ _
  rw [hdiff, measureReal_def, abs_of_nonneg (mul_nonneg hD ENNReal.toReal_nonneg)]
  calc
    _ ≤ C.toReal / (d / δ) := (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hreal)
    _ = _ := by rw [div_div_eq_mul_div, mul_div_assoc]

end PathLaws.KS

end
