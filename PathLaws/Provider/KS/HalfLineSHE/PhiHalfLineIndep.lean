module

public import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIndepAux
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsCommonHalfLinePolymerPartition
import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLineIsMildSolution
import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolutionAux
import PathLaws.Frozen.KS.HalfLineSHE.HalfLineMildSolutionMeasurable
import PathLaws.Frozen.KS.HalfLineSHE.HalfLineMildSolutionUnique
import PathLaws.Frozen.KS.HalfLineGrid.TiltedPolymerQdef
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedInitialMeasure
import GreensCDRP.Frozen.Polymer.P2PExistsUnique
import GreensCDRP.Frozen.Polymer.M2MExistsUniqueWithFiniteDimLaw
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Frozen.Setting.DiracEndpointsMemIcmm
import GreensCDRP.KPZ.AsymptoticSlopeData
import GreensCDRP.Polymer.OneSidedConditioningAux
import GreensCDRP.Polymer.GridDeletionAux
import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The raw-local versions in Dunlap–Sørensen, `cor:phipmmeasurable`, are
independent and retain their pointwise polymer identities from
`PathLaws.KS.phiHalfLine_isMildSolution`. The versions come from
`PathLaws.KS.halfLineMildSolution_measurable`, and
`PathLaws.KS.halfLineMildSolution_unique` gives indistinguishability. -/
theorem exists_raw_halfLinePolymerPartitions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : (σ : HalfLineSign) → halfLineDomain σ → Ω → ℝ,
      (∀ σ, IsHalfLineContinuousMildSolution P W σ θ (U σ) ∧
        Measurable[halfLineRawNoiseSigma W σ] (fun ω p => U σ p ω)) ∧
      (∀ σ V, IsHalfLineContinuousMildSolution P W σ θ V →
        ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U σ p ω = V p ω) ∧
      IndepFun (fun ω p => U σ₊ p ω) (fun ω p => U σ₋ p ω) P ∧
      (∀ σ, IsHalfLinePolymerPartition P Z σ θ (U σ)) := by
  classical
  -- Use the pointwise partition identification from the corrected grid limit.
  choose V hpartition hmild using phiHalfLine_isMildSolution P W hW Z hZ θ
  -- Take the indistinguishable version measurable for each raw noise.
  choose U hfield htrace hraw he using
    fun σ => (halfLineMildSolution_measurable P W hW θ σ (V σ) (hmild σ)).2
  have hU (σ : HalfLineSign) : IsHalfLineContinuousMildSolution P W σ θ (U σ) :=
    isHalfLineContinuousMildSolution_of_indistinguishable P W σ θ
      (hmild σ) (hfield σ) (htrace σ) (he σ)
  refine ⟨U, fun σ => ⟨hU σ, hraw σ⟩, ?_, ?_, ?_⟩
  · -- Apply uniqueness in the same continuous mild-solution class.
    intro σ Y hY
    exact halfLineMildSolution_unique P W θ σ (U σ) Y (hU σ) hY
  · -- Raw locality transfers independence of the two sigma-algebras to the fields.
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (indep_halfLineRawNoiseSigma P W hW)
      (hraw σ₊).comap_le (hraw σ₋).comap_le
  · intro σ
    apply halfLinePolymerPartition_of_pointwise_ae_eq P Z σ θ (V σ) (U σ)
      (hpartition σ) (htrace σ)
    intro p
    filter_upwards [he σ] with ω hω
    exact (hω p.1).symm

/-- The tilted laws in `PathLaws.KS.tiltedPolymer_qdef` can be used for both signs
of `eq:phidef` on a single conull set. On that set their readouts agree with
the pointwise versions of `PathLaws.KS.phiHalfLine_isMildSolution` at all points
in any specified countable collection for each sign. -/
theorem exists_common_tiltedLaws_agree_on_countable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (U : (σ : HalfLineSign) → halfLineDomain σ → Ω → ℝ)
    (hU : ∀ σ, IsHalfLinePolymerPartition P Z σ θ (U σ))
    (D : (σ : HalfLineSign) → Set (halfLineInterior σ)) (hcount : ∀ σ, (D σ).Countable) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (σ : HalfLineSign) → (p : halfLineInterior σ) → E → PathLaw 0 p.1.1.1,
        (∀ σ p, Measurable (Q σ p)) ∧
        ∀ (ω : E) (σ : HalfLineSign) (p : halfLineInterior σ),
          let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
          let x := p.1.1.2
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ.1 * θ) t x t.2),
          ∃ hDpos : 0 < tiltedPartition (Z ω) (σ.1 * θ) t x t.2 hD,
          ∃ hQ : IsTiltedPolymer (Z ω) (σ.1 * θ) t x t.2 hD hDpos (Q σ p ω),
            p ∈ D σ → U σ p.1 ω = phiHalfLine σ (Z ω) θ t x hD hDpos ⟨Q σ p ω, hQ⟩ := by
  classical
  -- Choose the environment event before taking any interior endpoints.
  obtain ⟨A, hA, hAae, Q, hQm, hQ⟩ := tiltedPolymer_qdef P W hW Z hZ
  have : Countable HalfLineSign := by
    change Countable ↥(({1} : Set ℝ) ∪ {-1})
    exact ((countable_singleton 1).union (countable_singleton (-1 : ℝ))).to_subtype
  -- The pointwise identities may be intersected along countably many endpoints.
  have hmatch (σ : HalfLineSign) : ∀ᵐ ω ∂P, ∀ p : D σ,
      let t : Ioi (0 : ℝ) := ⟨p.1.1.1.1, p.1.2.1⟩
      let x := p.1.1.1.2
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ.1 * θ) t x t.2),
      ∃ hDpos : 0 < tiltedPartition (Z ω) (σ.1 * θ) t x t.2 hD,
      ∃ R : {R : PathLaw 0 t // IsTiltedPolymer (Z ω) (σ.1 * θ) t x t.2 hD hDpos R},
        U σ p.1.1 ω = phiHalfLine σ (Z ω) θ t x hD hDpos R := by
    have : Countable ↥(D σ) := (hcount σ).to_subtype
    exact ae_all_iff.mpr fun p => (hU σ).2 p.1
  obtain ⟨N, hNsub, hN, hNnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr hmatch))
  let E := A ∩ Nᶜ
  have hEae : ∀ᵐ ω ∂P, ω ∈ E :=
    hAae.and (measure_eq_zero_iff_ae_notMem.mp hNnull)
  let incl : E → A := fun ω => ⟨ω.1, ω.2.1⟩
  have hincl : Measurable incl :=
    (measurable_subtype_coe : Measurable (Subtype.val : E → Ω)).subtype_mk
  refine ⟨E, hA.inter hN.compl, hEae,
    fun σ p ω => Q (σ.1 * θ) p.1.1.1 p.2.1 p.1.1.2 (incl ω),
    fun σ p => (hQm (σ.1 * θ) p.1.1.1 p.2.1 p.1.1.2).comp hincl, ?_⟩
  intro ω σ p
  obtain ⟨hD, hDpos, hLaw, huniq⟩ := hQ (incl ω) (σ.1 * θ) p.1.1.1 p.2.1 p.1.1.2
  refine ⟨hD, hDpos, hLaw, fun hp => ?_⟩
  have hω := not_not.mp (fun h => ω.2.2 (hNsub h))
  obtain ⟨_, _, R, hR⟩ := hω σ ⟨p, hp⟩
  -- Proof irrelevance aligns the denominators. Cylinder uniqueness aligns the laws.
  have he := huniq R.1 R.2
  exact hR.trans (congrArg (phiHalfLine σ (Z ω) θ ⟨p.1.1.1, p.2.1⟩ p.1.1.2 hD hDpos)
    (Subtype.ext he))

private theorem tiltedInitialMeasure_mem_icm (θ : ℝ) : tiltedInitialMeasure θ ∈ icm := by
  apply withDensity_exp_mem_icm_of_mem_hoa (lm := θ) (lp := θ)
  refine ⟨by fun_prop, fun R => ⟨|θ| * |R|, fun y hy => ?_⟩, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_le.mpr
      ⟨by linarith only [hy.1, le_abs_self R], by linarith only [hy.2, le_abs_self R]⟩)) (abs_nonneg θ)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    exact (mul_div_cancel_right₀ θ hy.ne).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (mul_div_cancel_right₀ θ hy.ne').symm

private theorem eq_of_sorted_grid_map_eq {t : ℝ} (ht : 0 < t) (Q M : PathLaw 0 t)
    (heq : ∀ (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t), StrictMono τ →
      (τ 0).1 = 0 → (τ (Fin.last (n + 1))).1 = t →
      Q.toMeasure.map (pathGrid τ) = M.toMeasure.map (pathGrid τ)) : Q = M := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Icc (0 : ℝ) t)) dense_univ
  intro F
  obtain ⟨n, τ, hτ, hleft, hright, hcover⟩ :=
    exists_sorted_path_grid 0 t ht (F.image fun r => r.1)
  have hex (r : F) : ∃ i, τ i = r.1.1 :=
    hcover _ (Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩)
  choose idx hidx using hex
  let proj (q : Fin (n + 2) → ℝ) (r : F) := q (idx r)
  have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
  have hgrid : Measurable (pathGrid τ) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have h := congrArg (Measure.map proj)
    (heq n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright))
  rw [Measure.map_map hproj hgrid, Measure.map_map hproj hgrid] at h
  simpa only [proj, pathGrid, Function.comp_def, hidx] using h

/-- The normalization and measure-to-measure characterization of the tilted law
of Dunlap–Sørensen, `eq:Qdef`, follow by specializing
`GreensCDRP.existsUnique_m2mPolymer_with_finiteDimLaw_ae` to the tilted
initial measure and a terminal Dirac mass. -/
theorem tiltedPolymer_m2m_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ t x : ℝ) (ht : 0 < t)
      (hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht))
      (hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD) (Q : PathLaw 0 t),
      IsTiltedPolymer (Z ω) θ t x ht hD hDpos Q →
        (superposition (Z ω) 1 0 t x ht (tiltedInitialMeasure θ)).toReal =
          tiltedPartition (Z ω) θ t x ht hD ∧
        ∃ H, IsM2MPolymer (Z ω) 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x) H Q := by
  classical
  filter_upwards [existsUnique_p2pPolymer_ae Ω P W hW Z hZ,
    existsUnique_m2mPolymer_with_finiteDimLaw_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hp2p hm2m hgreen
  intro θ t x ht hD hDpos Q hQ
  let μ := tiltedInitialMeasure θ
  have hμ : μ ∈ icm := tiltedInitialMeasure_mem_icm θ
  have hpair : (μ, Measure.dirac x) ∈ icmm 4 :=
    (dirac_endpoints_mem_icmm x x μ μ hμ hμ 4).1
  let : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hμ)
  choose H hH using fun y z => (hp2p 0 y t z 1 ht).exists
  obtain ⟨M, hM, _, hgrid⟩ := hm2m 1 0 t ht μ (Measure.dirac x) hpair H hH
  let D := tiltedPartition (Z ω) θ t x ht hD
  have hG0 (s y b z : ℝ) (hsb : s < b) : 0 ≤ greenFunction (Z ω) 1 s y b z hsb := by
    exact (segment_green_pos (Z ω) 1 s y b z hsb (hgreen s y b z 1 hsb.le)).le
  -- Integrate the initial exponential density and evaluate the terminal Dirac mass.
  have hden : measureToMeasurePartitionFunction (Z ω) 1 0 t ht μ (Measure.dirac x) =
      ENNReal.ofReal D := by
    rw [measureToMeasurePartitionFunction, lintegral_dirac, superposition]
    change (∫⁻ y, ENNReal.ofReal (greenFunction (Z ω) 1 0 y t x ht) ∂tiltedInitialMeasure θ) = _
    have hg : Measurable (fun y => ENNReal.ofReal (greenFunction (Z ω) 1 0 y t x ht)) :=
      (measurable_segment_green (Z ω) 1 0 t ht id (fun _ => x)
        measurable_id measurable_const).ennreal_ofReal
    have hθ : Measurable (fun y => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
    change _ = ENNReal.ofReal (∫ y, tiltedPartitionWeight (Z ω) θ t x ht y)
    rw [tiltedInitialMeasure, lintegral_withDensity_eq_lintegral_mul _ hθ hg,
      ofReal_integral_eq_lintegral_ofReal hD]
    · exact lintegral_congr fun y => (ENNReal.ofReal_mul (Real.exp_pos (θ * y)).le).symm
    · exact ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (hG0 0 y t x ht)
  have hreal : (superposition (Z ω) 1 0 t x ht μ).toReal = D := by
    rw [← ENNReal.toReal_ofReal (show 0 ≤ D from hDpos.le), ← hden,
      measureToMeasurePartitionFunction, lintegral_dirac]
  refine ⟨hreal, H, ?_⟩
  suffices Q = M by rwa [this]
  -- Test both full grids against the same nonnegative function after adjoining the terminal pin.
  apply eq_of_sorted_grid_map_eq ht
  intro n τ hτ hlo hhi
  apply Measure.ext_of_lintegral
  intro f hf
  let τ' := fun i : Fin (n + 1) => τ i.castSucc
  let G (u : Fin (n + 2) → ℝ) := ∏ i : Fin (n + 1),
    greenFunction (Z ω) 1 (τ i.castSucc).1 (u i.castSucc) (τ i.succ).1 (u i.succ)
      (hτ Fin.castSucc_lt_succ)
  let w (q : Fin (n + 1) → ℝ) :=
    tiltedPinnedWeight (Z ω) θ x (fun i => (τ i).1) ((Subtype.strictMono_coe _).comp hτ) q
  let pad (q : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.snoc q x
  have hp : Measurable pad := (continuous_id.finSnoc
    (A := fun _ : Fin (n + 2) => ℝ) continuous_const).measurable
  have hG : Measurable G := Finset.measurable_prod _ fun i _ =>
    measurable_segment_green (Z ω) 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
  have hw (q : Fin (n + 1) → ℝ) : w q = Real.exp (θ * q 0) * G (pad q) := by
    simp only [w, tiltedPinnedWeight, tiltedGreenWeight, pad]
    rfl
  have wm : Measurable w := by
    rw [show w = (fun q => Real.exp (θ * q 0) * G (pad q)) from funext hw]
    exact ((measurable_const.mul (measurable_pi_apply 0)).exp).mul (hG.comp hp)
  have hgridm (k : ℕ) (a : Fin k → Icc (0 : ℝ) t) : Measurable (pathGrid a) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  obtain ⟨_, _, _, hm, _⟩ := hQ.2 n τ hτ hlo hhi
  let integrand (q : Fin (n + 1) → ℝ) := ENNReal.ofReal (w q / D) * f (pad q)
  have hint : Measurable integrand :=
    (wm.div_const _).ennreal_ofReal.mul (hf.comp hp)
  -- The law of the grid before its last coordinate, together with the terminal pin,
  -- determines the integral of the full-grid test.
  have hfromQ : (∫⁻ Y, f (pathGrid τ Y) ∂Q.toMeasure) = ∫⁻ q, integrand q := by
    have hpin : pathGrid τ =ᵐ[Q.toMeasure] pad ∘ pathGrid τ' := by
      filter_upwards [hQ.1] with Y hY
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Y (τ (Fin.last (n + 1))) = pad (pathGrid τ' Y) (Fin.last (n + 1))
        rw [show τ (Fin.last (n + 1)) = ⟨t, ht.le, le_rfl⟩ from Subtype.ext hhi]
        simpa only [pad, Fin.snoc_last] using hY
      · simp only [pathGrid, Function.comp_apply, pad, Fin.snoc_castSucc, τ']
    calc
      _ = ∫⁻ Y, f (pad (pathGrid τ' Y)) ∂Q.toMeasure := lintegral_congr_ae (hpin.fun_comp f)
      _ = ∫⁻ q, f (pad q) ∂Q.toMeasure.map (pathGrid τ') :=
        (lintegral_map (hf.comp hp) (hgridm _ τ')).symm
      _ = _ := by
        rw [show Q.toMeasure.map (pathGrid τ') =
          volume.withDensity (fun q => ENNReal.ofReal (w q / D)) from hm]
        exact lintegral_withDensity_eq_lintegral_mul _ (wm.div_const _).ennreal_ofReal (hf.comp hp)
  -- For the measure-to-measure law, integrate the same grid with its endpoint measures.
  have hfromM := m2m_grid_lintegral_local (Z ω) 1 0 t ht μ (Measure.dirac x) hpair
    M τ hτ hlo hhi (hgrid n τ hτ hlo hhi) f hf
  rw [lintegral_map hf (hgridm _ τ), lintegral_map hf (hgridm _ τ), hfromQ, hfromM,
    grid_lintegral_split 0 integrand hint]
  have hcons : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) :=
    (continuous_fst.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_snd).measurable
  have hprod : AEMeasurable (fun p : ℝ × (Fin n → ℝ) => integrand (Fin.cons p.1 p.2))
      ((volume : Measure ℝ).prod volume) := (hint.comp hcons).aemeasurable
  simp only [Fin.insertNth_zero', lintegral_dirac]
  rw [(lintegral_prod_symm _ hprod).symm, lintegral_prod _ hprod]
  have hpad : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 (Fin.snoc p.2 x) : Fin (n + 2) → ℝ)) :=
    (continuous_fst.finCons (A := fun _ : Fin (n + 2) => ℝ)
      (continuous_snd.finSnoc continuous_const)).measurable
  change _ = ∫⁻ y, ∫⁻ v : Fin n → ℝ, ENNReal.ofReal (G (Fin.cons y (Fin.snoc v x))) /
    _ * f (Fin.cons y (Fin.snoc v x)) ∂volume ∂μ
  have houter := (((hG.comp hpad).ennreal_ofReal.div_const
    (measureToMeasurePartitionFunction (Z ω) 1 0 t ht μ (Measure.dirac x))).mul
    (hf.comp hpad)).lintegral_prod_right' (ν := (volume : Measure (Fin n → ℝ)))
  change _ = ∫⁻ y, ∫⁻ v : Fin n → ℝ, ENNReal.ofReal (G (Fin.cons y (Fin.snoc v x))) /
    measureToMeasurePartitionFunction (Z ω) 1 0 t ht μ (Measure.dirac x) *
      f (Fin.cons y (Fin.snoc v x)) ∂volume
        ∂(volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (Real.exp (θ * u)))
  have hθ : Measurable (fun y => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul volume hθ houter).symm
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [show integrand (Fin.cons y v) =
      ENNReal.ofReal (w (Fin.cons y v) / D) * f (Fin.cons y (Fin.snoc v x)) by
      simp only [integrand, pad, Fin.cons_snoc_eq_snoc_cons],
    hw, Fin.cons_zero]
  simp only [pad, ← Fin.cons_snoc_eq_snoc_cons]
  rw [ENNReal.ofReal_div_of_pos (show 0 < D from hDpos),
    ENNReal.ofReal_mul (Real.exp_pos _).le, hden]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem signedSurvival_eq (σ : HalfLineSign) (t : Ioi (0 : ℝ)) :
    signedSurvival σ t = if σ.1 = 1 then positiveSurvival t else negativeSurvival t := by
  rcases σ.2 with h | h
  · simp only [signedSurvival, positiveSurvival, h, ite_true, one_mul]
  · simp only [signedSurvival, negativeSurvival, h, neg_one_mul, Left.neg_pos_iff,
      show (-1 : ℝ) ≠ 1 by norm_num, ite_false]

/-- The common tilted laws of `PathLaws.KS.tiltedPolymer_qdef` give continuous
quenched readouts of `eq:phidef` in Dunlap–Sørensen. The continuous
partition-weighted prefix readouts approximate full survival locally at
every signed interior endpoint. -/
theorem continuous_phiHalfLine_readout_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ : ℝ) (E : Set Ω)
    (Q : (σ : HalfLineSign) → (p : halfLineInterior σ) → E → PathLaw 0 p.1.1.1)
    (hD : ∀ (ω : E) (σ : HalfLineSign) (p : halfLineInterior σ),
      Integrable (tiltedPartitionWeight (Z ω) (σ.1 * θ) p.1.1.1 p.1.1.2 p.2.1))
    (hpos : ∀ (ω : E) (σ : HalfLineSign) (p : halfLineInterior σ),
      0 < tiltedPartition (Z ω) (σ.1 * θ) p.1.1.1 p.1.1.2 p.2.1 (hD ω σ p))
    (hQ : ∀ (ω : E) (σ : HalfLineSign) (p : halfLineInterior σ),
      IsTiltedPolymer (Z ω) (σ.1 * θ) p.1.1.1 p.1.1.2 p.2.1
        (hD ω σ p) (hpos ω σ p) (Q σ p ω)) :
    ∀ᵐ ω ∂P, ∀ he : ω ∈ E, ∀ σ,
      Continuous (fun p : halfLineInterior σ =>
        phiHalfLine σ (Z ω) θ ⟨p.1.1.1, p.2.1⟩ p.1.1.2
          (hD ⟨ω, he⟩ σ p) (hpos ⟨ω, he⟩ σ p)
          ⟨Q σ p ⟨ω, he⟩, hQ ⟨ω, he⟩ σ p⟩) := by
  classical
  obtain ⟨A, _, hA, R, _, hR⟩ := tiltedPolymer_qdef P W hW Z hZ
  filter_upwards [hA, tiltedPolymer_m2m_ae P W hW Z hZ,
    continuous_partitionWeighted_prefix_ae P W hW Z hZ,
    partitionWeighted_holder_le_ae P W hW Z hZ] with ω hω hm2m hprefix hholder
  intro he σ
  let κ := σ.1 * θ
  let μ : ↥icm := ⟨tiltedInitialMeasure κ, tiltedInitialMeasure_mem_icm κ⟩
  let M (t : ℝ) (ht : 0 < t) (x : ℝ) := R κ t ht x ⟨ω, hω⟩
  choose D hDp hRlaw hRuniq using hR ⟨ω, hω⟩ κ
  have hm (t : ℝ) (ht : 0 < t) (x : ℝ) :=
    hm2m κ t x ht (D t ht x) (hDp t ht x) (M t ht x) (hRlaw t ht x)
  let τ (p : halfLineInterior σ) := p.1.1.1
  let ξ (p : halfLineInterior σ) := p.1.1.2
  have hτ : Continuous τ := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hξ : Continuous ξ := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let N (p : halfLineInterior σ) :=
    (superposition (Z ω) 1 0 (τ p) (ξ p) p.2.1 μ.1).toReal
  let V (p : halfLineInterior σ) :=
    N p * (M (τ p) p.2.1 (ξ p)).toMeasure.real (signedSurvival σ (τ p))
  -- Cylinder uniqueness identifies the indicated readout with the same law at each endpoint.
  refine Continuous.congr (f := V) ?_ (fun p => ?_)
  swap
  · have heq := hRuniq (τ p) p.2.1 (ξ p) (Q σ p ⟨ω, he⟩) (hQ ⟨ω, he⟩ σ p)
    change N p * _ =
      (Q σ p ⟨ω, he⟩).toMeasure.real
        (if σ.1 = 1 then positiveSurvival ⟨τ p, p.2.1⟩ else negativeSurvival ⟨τ p, p.2.1⟩) *
          tiltedPartition (Z ω) κ (τ p) (ξ p) p.2.1 (hD ⟨ω, he⟩ σ p)
    rw [show Q σ p ⟨ω, he⟩ = M (τ p) p.2.1 (ξ p) from heq, ← signedSurvival_eq,
      ← (hm (τ p) p.2.1 (ξ p)).1]
    exact mul_comm _ _
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let T := τ p + 2
  let L := |ξ p| + 1
  let a := τ p / 2
  let d := σ.1 * ξ p / 2
  have hd : 0 < d := half_pos p.2.2
  have ha : 0 < a := half_pos p.2.1
  obtain ⟨C, hC, hbound⟩ := hholder μ T L a (by dsimp [T]; linarith [p.2.1])
    (by dsimp [L]; positivity) ha
  -- Choose a short final interval whose Hölder error is below ε/3.
  let err (u : ℝ) := C.toReal * (u ^ (1 / 4 : ℝ) / d)
  have herr : Continuous err :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).div_const d)
  have herr0 : err 0 = 0 := by
    simp only [err, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_div, mul_zero]
  have hev := herr.continuousAt (x := 0)
  rw [ContinuousAt, herr0] at hev
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hev.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  let δ := min (τ p / 4) (η / 4)
  have hδ : 0 < δ := lt_min (by exact div_pos p.2.1 (by norm_num)) (by positivity)
  let r := τ p - δ
  have hr : 0 < r := by
    have hb : δ ≤ τ p / 4 := min_le_left _ _
    dsimp [r]
    linarith only [hb, p.2.1]
  have hpr : r < τ p := sub_lt_self _ hδ
  let F : GreensCDRP.Path 0 r → ℝ := (signedSurvival σ r).indicator (fun _ => 1)
  have hFm : Measurable F := measurable_const.indicator (measurableSet_signedSurvival σ r)
  have hFb (X : GreensCDRP.Path 0 r) : |F X| ≤ 1 := by
    by_cases h : X ∈ signedSurvival σ r <;> simp [F, h]
  let Mr (p : Ioi r × ℝ) := M p.1.1 (hr.trans p.1.2) p.2
  let G (q : Ioi r × ℝ) :=
    (superposition (Z ω) 1 0 q.1.1 q.2 (hr.trans q.1.2) μ.1).toReal *
      ∫ X, F (restrictPath le_rfl q.1.2.le X) ∂(Mr q).toMeasure
  -- Conditioning at the fixed cut gives a continuous readout on its full future.
  have hGc : Continuous G :=
    (hprefix r hr μ (M r hr) (fun y => (hm r hr y).2) F hFm hFb Mr
      (fun q => (hm q.1.1 (hr.trans q.1.2) q.2).2)).2
  have herr_le (q : halfLineInterior σ) (hqr : r < τ q) (hηq : τ q - r < η)
      (haq : a ≤ τ q) (htq : τ q ≤ T) (hxq : |ξ q| ≤ L) (hdq : d ≤ σ.1 * ξ q) :
      dist (G (⟨τ q, hqr⟩, ξ q)) (V q) < ε / 3 := by
    have hb := hbound (τ q) (ξ q) q.2.1 haq htq hxq _ (hm (τ q) q.2.1 (ξ q)).2
    have hn : ENNReal.ofReal (N q) = superposition (Z ω) 1 0 (τ q) (ξ q) q.2.1 μ.1 := by
      have hh := (hm (τ q) q.2.1 (ξ q)).2.choose_spec.2.2.2.1
      rw [measureToMeasurePartitionFunction, lintegral_dirac] at hh
      exact ENNReal.ofReal_toReal hh.ne
    rw [← hn] at hb
    rw [Real.dist_eq]
    exact (partitionWeighted_survival_sub_le σ r (τ q) (ξ q) d (N q) hr hqr hd hdq
      ENNReal.toReal_nonneg _ (hRlaw (τ q) q.2.1 (ξ q)).1 C hC hb).2.trans_lt
      (hsmall (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (sub_pos.mpr hqr)] using hηq))
  have hδle := min_le_right (τ p / 4) (η / 4)
  have hpErr := herr_le p hpr (by dsimp [r]; linarith only [hδle, hη])
    (by dsimp [a]; linarith [p.2.1]) (by dsimp [T]; linarith)
    (by dsimp [L]; linarith) (by dsimp [d]; linarith [p.2.2])
  have hloc : ∀ᶠ q in 𝓝 p, r < τ q :=
    hτ.continuousAt.eventually (lt_mem_nhds hpr)
  let toCut (q : {q : halfLineInterior σ // r < τ q}) : Ioi r × ℝ :=
    (⟨τ q.1, q.2⟩, ξ q.1)
  have htoCut : Continuous toCut :=
    ((hτ.comp continuous_subtype_val).subtype_mk _).prodMk (hξ.comp continuous_subtype_val)
  have hGnear : ∀ᶠ q in 𝓝 p, ∀ hqr : r < τ q,
      dist (G (⟨τ q, hqr⟩, ξ q)) (G (⟨τ p, hpr⟩, ξ p)) < ε / 3 := by
    have hc := Metric.continuousAt_iff'.mp
      ((hGc.comp htoCut).continuousAt (x := ⟨p, hpr⟩)) (ε / 3) (by positivity)
    rw [nhds_subtype_eq_comap] at hc
    exact (eventually_comap.mp hc).mono (fun q hq hqr => hq ⟨q, hqr⟩ rfl)
  -- Keep the endpoints in the Hölder box and combine the two errors with continuity at the cut.
  filter_upwards [hloc, hGnear,
    hτ.continuousAt.eventually (gt_mem_nhds (show τ p < r + η by dsimp [r]; linarith)),
    hτ.continuousAt.eventually (lt_mem_nhds (show a < τ p by dsimp [a]; linarith [p.2.1])),
    hτ.continuousAt.eventually (gt_mem_nhds (show τ p < T by dsimp [T]; linarith)),
    hξ.abs.continuousAt.eventually (gt_mem_nhds (show |ξ p| < L by dsimp [L]; linarith)),
    (continuous_const.mul hξ).continuousAt.eventually
      (lt_mem_nhds (show d < σ.1 * ξ p by dsimp [d]; linarith [p.2.2]))]
    with q hqr hGq hshort haq htq hxq hdq
  have hqErr := herr_le q hqr (by linarith only [hshort]) haq.le htq.le hxq.le hdq.le
  calc
    dist (V q) (V p) ≤ dist (V q) (G (⟨τ q, hqr⟩, ξ q)) +
        dist (G (⟨τ q, hqr⟩, ξ q)) (G (⟨τ p, hpr⟩, ξ p)) +
        dist (G (⟨τ p, hpr⟩, ξ p)) (V p) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (V q) (G (⟨τ q, hqr⟩, ξ q))]
      linarith only [hqErr, hpErr, hGq hqr]

/-- Dunlap–Sørensen, `cor:phipmmeasurable` and `eq:phidef`. The continuous
quenched readouts agree with the unique raw-local mild versions on one
conull event, and the two raw noise restrictions are independent. -/
theorem phiHalfLine_indep_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ : ℝ) :
    ∃ U : (σ : HalfLineSign) → halfLineDomain σ → Ω → ℝ,
      (∀ σ, IsHalfLineContinuousMildSolution P W σ θ (U σ) ∧
        Measurable[halfLineRawNoiseSigma W σ] (fun ω p => U σ p ω)) ∧
      (∀ σ V, IsHalfLineContinuousMildSolution P W σ θ V →
        ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U σ p ω = V p ω) ∧
      IndepFun (fun ω p => U σ₊ p ω) (fun ω p => U σ₋ p ω) P ∧
      IsCommonHalfLinePolymerPartition P Z θ U := by
  classical
  obtain ⟨U, hU, hunique, hindep, hpart⟩ := exists_raw_halfLinePolymerPartitions P W hW Z hZ θ
  refine ⟨U, hU, hunique, hindep, ?_⟩
  choose D hDcount hDdense using fun σ => TopologicalSpace.exists_countable_dense (halfLineInterior σ)
  obtain ⟨E, hE, hEae, Q, hQm, h⟩ :=
    exists_common_tiltedLaws_agree_on_countable P W hW Z hZ θ U hpart D hDcount
  choose d hd hQ hmatch using h
  have hc := continuous_phiHalfLine_readout_ae P W hW Z hZ θ E Q d hd hQ
  have : Countable HalfLineSign := by
    change Countable ↥(({1} : Set ℝ) ∪ {-1})
    exact ((countable_singleton 1).union (countable_singleton (-1 : ℝ))).to_subtype
  have hUcont : ∀ᵐ ω ∂P, ∀ σ, Continuous (fun p => U σ p ω) :=
    ae_all_iff.mpr fun σ => (hU σ).1.2.2
  -- Both readouts are continuous simultaneously after removing a measurable null set.
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and hUcont))
  let A := E ∩ Nᶜ
  let incl : A → E := fun ω => ⟨ω.1, ω.2.1⟩
  have hi : Measurable incl :=
    (measurable_subtype_coe : Measurable (Subtype.val : A → Ω)).subtype_mk
  refine ⟨A, hE.inter hN.compl, hEae.and (measure_eq_zero_iff_ae_notMem.mp hnull),
    fun σ p ω => Q σ p (incl ω), fun σ p => (hQm σ p).comp hi, ?_⟩
  intro ω σ p
  have hω := not_not.mp (fun hh => ω.2.2 (hsub hh))
  let a := incl ω
  refine ⟨d a σ p, hd a σ p, hQ a σ p, ?_⟩
  -- At a fixed environment, the set of agreement is closed and contains the dense set.
  have hclosed : IsClosed {q : halfLineInterior σ | U σ q.1 a.1 =
      phiHalfLine σ (Z a) θ ⟨q.1.1.1, q.2.1⟩ q.1.1.2
        (d a σ q) (hd a σ q) ⟨Q σ q a, hQ a σ q⟩} :=
    isClosed_eq ((hω.2 σ).comp continuous_subtype_val) (hω.1 a.2 σ)
  have hcover := closure_minimal (fun q hq => hmatch a σ q hq) hclosed
  exact hcover (hDdense σ p)

end PathLaws.KS

end
