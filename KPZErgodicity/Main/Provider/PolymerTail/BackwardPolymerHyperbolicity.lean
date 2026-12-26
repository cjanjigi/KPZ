module

public import KPZErgodicity.Main.Provider.PolymerTail.BackwardPolymerHyperbolicityAux
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerExistsUnique
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerWindowCharacterization
public import KPZErgodicity.Main.PolymerDeviations.BackwardConeConcentration
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
import KPZErgodicity.Main.Shape.CghSpatialShift
import GreensCDRP.Polymer.SegmentCylinderFactorizationAux
import KPZErgodicity.AppendixC.Provider.TotalVariationLocalBound

/-! Remote-past convergence of backward polymer laws (`thm:hyp`). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

private noncomputable def backwardPolymerMarginal {r t : ℝ} (hrt : r ≤ t)
    (Q : BackwardPolymerLaw t) : ProbabilityMeasure ℝ :=
  Q.map (fun X => X ⟨r, hrt⟩)

private theorem measurable_backwardPolymerDensity (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) {r t : ℝ} (hrt : r < t) (y : ℝ) :
    Measurable (fun w => backwardPolymerDensity z b lam .minus r t hrt w y) := by
  unfold backwardPolymerDensity signedRecoveryIntegrand
  exact ((GreensCDRP.sheGreen z 1).continuous.measurable.comp (by fun_prop)).mul
    ((b lam .minus).continuous.measurable.comp (by fun_prop)).exp

private theorem green_pos (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    {r t : ℝ} (hrt : r < t) (w y : ℝ) :
    0 < AppendixC.green z r w t y hrt :=
  mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hz ⟨(r,w,t,y), hrt.le⟩)

private theorem backwardPolymerMarginal_density (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) {r t : ℝ} (hrt : r < t) (y : ℝ)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam .minus t y Q) :
    (backwardPolymerMarginal hrt.le Q).toMeasure =
      volume.withDensity (fun w => ENNReal.ofReal (backwardPolymerDensity z b lam .minus r t hrt w y)) := by
  let τ : Fin 2 → Set.Iic t := ![⟨r, hrt.le⟩, ⟨t, le_rfl⟩]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hrt
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := volume_preserving_funUnique (Fin 1) ℝ
  have hm := congrArg (Measure.map e) (hQ.2 1 τ hτ rfl)
  rw [Measure.map_map e.measurable (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)] at hm
  change (backwardPolymerMarginal hrt.le Q).toMeasure = _ at hm
  rw [hm]
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (hA.preimage e.measurable),
    withDensity_apply _ hA]
  rw [← lintegral_indicator hA, ← lintegral_indicator (hA.preimage e.measurable),
    MeasurePreserving.lintegral_map_equiv _ e he]
  apply lintegral_congr
  intro u
  simp [Set.indicator, Set.preimage, backwardPolymerMeshDensity, τ, e, Fin.snoc]

private theorem backwardPolymerMarginal_likelihood (z : GreensCDRP.NormalizedGreenFunction)
    (hz : green_positive z) (b : SignedCocycle) (lam : ℝ)
    (hadd : ∀ a p q : ℝ × ℝ, b lam .minus (a,p) + b lam .minus (p,q) = b lam .minus (a,q))
    {r s t : ℝ} (hrs : r < s) (hrt : r < t) (x y : ℝ)
    (S : BackwardPolymerLaw s) (T : BackwardPolymerLaw t)
    (hS : is_backward_polymer z b lam .minus s x S)
    (hT : is_backward_polymer z b lam .minus t y T) :
    ∃ f : ℝ → ℝ≥0, Measurable f ∧
      (∀ w, (f w : ℝ) = (AppendixC.green z r w t y hrt / AppendixC.green z r w s x hrs) *
        Real.exp (-b lam .minus ((s,x),(t,y)))) ∧
      (backwardPolymerMarginal hrs.le S).toMeasure.withDensity (fun w => (f w : ℝ≥0∞)) =
        (backwardPolymerMarginal hrt.le T).toMeasure := by
  let g := fun w => (AppendixC.green z r w t y hrt / AppendixC.green z r w s x hrs) *
      Real.exp (-b lam .minus ((s,x),(t,y)))
  have hgpos (w : ℝ) : 0 < g w :=
    mul_pos (div_pos (green_pos z hz hrt w y) (green_pos z hz hrs w x)) (Real.exp_pos _)
  have hG (u v : ℝ) (hru : r < u) :
      Measurable (fun w => AppendixC.green z r w u v hru) :=
    GreensCDRP.measurable_segment_green z 1 r u hru id (fun _ => v) measurable_id measurable_const
  have hg : Measurable g := ((hG t y hrt).div (hG s x hrs)).mul_const _
  refine ⟨fun w => Real.toNNReal (g w), hg.real_toNNReal,
    fun w => Real.coe_toNNReal _ (hgpos w).le, ?_⟩
  -- The reversed cocycle increments telescope to the terminal-root factor.
  rw [backwardPolymerMarginal_density z b lam hrs x S hS,
    backwardPolymerMarginal_density z b lam hrt y T hT]
  have hD := (measurable_backwardPolymerDensity z b lam hrs x).ennreal_ofReal
  have hf : Measurable (fun w => (Real.toNNReal (g w) : ℝ≥0∞)) :=
    hg.real_toNNReal.coe_nnreal_ennreal
  rw [← withDensity_mul volume hD hf]
  congr 1
  funext w
  change ENNReal.ofReal (backwardPolymerDensity z b lam .minus r s hrs w x) *
      ENNReal.ofReal (g w) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul]
  · congr 1
    change (AppendixC.green z r w s x hrs * Real.exp (b lam .minus ((s,x),(r,w)))) * g w =
      AppendixC.green z r w t y hrt * Real.exp (b lam .minus ((t,y),(r,w)))
    have hb : b lam .minus ((t,y),(r,w)) =
        b lam .minus ((s,x),(r,w)) + -b lam .minus ((s,x),(t,y)) := by
      linarith only [hadd (s,x) (t,y) (r,w)]
    rw [hb, Real.exp_add]
    dsimp only [g]
    field_simp [(green_pos z hz hrs w x).ne']
  · exact mul_nonneg (green_pos z hz hrs w x).le (Real.exp_pos _).le

private theorem variationNorm_nonneg {A : Type*} [MeasurableSpace A]
    (P Q : ProbabilityMeasure A) : 0 ≤ AppendixC.variationNorm P Q :=
  ENNReal.toReal_nonneg

private theorem variationNorm_le_two {A : Type*} [MeasurableSpace A]
    (P Q : ProbabilityMeasure A) : AppendixC.variationNorm P Q ≤ 2 := by
  have hb : ((P : Measure A).toSignedMeasure - (Q : Measure A).toSignedMeasure).variation univ ≤
      2 := by
    simpa only [Measure.add_apply, Measure.variation_toSignedMeasure, measure_univ, one_add_one_eq_two]
      using VectorMeasure.variation_sub_le (μ := (P : Measure A).toSignedMeasure)
        (ν := (Q : Measure A).toSignedMeasure) univ
  simpa only [AppendixC.variationNorm, SignedMeasure.totalVariation_eq_variation,
    ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hb

private theorem le_backwardPolymerPastDiameter (Q : BackwardPolymerFamily) (C : ℝ≥0)
    (r : Set.Iic (-(C : ℝ))) (p q : BackwardPolymerRootBox C) :
    AppendixC.variationNorm
      (backwardPolymerPastLaw r.1 p.1.1 (r.2.trans p.1.2.1) (Q p.1.1 p.2.1))
      (backwardPolymerPastLaw r.1 q.1.1 (r.2.trans q.1.2.1) (Q q.1.1 q.2.1)) ≤
      backwardPolymerPastDiameter Q C r := by
  let : Nonempty (BackwardPolymerRootBox C) := ⟨p⟩
  let f (u v : BackwardPolymerRootBox C) := AppendixC.variationNorm
    (backwardPolymerPastLaw r.1 u.1.1 (r.2.trans u.1.2.1) (Q u.1.1 u.2.1))
    (backwardPolymerPastLaw r.1 v.1.1 (r.2.trans v.1.2.1) (Q v.1.1 v.2.1))
  have hb (u v : BackwardPolymerRootBox C) : f u v ≤ 2 := variationNorm_le_two _ _
  have hinner (u : BackwardPolymerRootBox C) : BddAbove (Set.range (f u)) :=
    ⟨2, Set.forall_mem_range.mpr (hb u)⟩
  have houter : BddAbove (Set.range (fun u => ⨆ v, f u v)) :=
    ⟨2, Set.forall_mem_range.mpr fun u => ciSup_le (hb u)⟩
  exact (le_ciSup (hinner p) q).trans (le_ciSup houter p)

private theorem backwardPolymerMarginal_local_bound (P Q : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ≥0) (hf : Measurable f)
    (hd : P.toMeasure.withDensity (fun w => (f w : ℝ≥0∞)) = Q.toMeasure)
    (D : Set ℝ) (hD : MeasurableSet D) (ε : ℝ) (hε : 0 ≤ ε)
    (hcone : ∀ w ∈ D, |(f w : ℝ) - 1| ≤ ε) :
    AppendixC.variationNorm P Q ≤ 2 * (ε + P.toMeasure.real Dᶜ) := by
  have hac : Q.toMeasure ≪ P.toMeasure := hd ▸ withDensity_absolutelyContinuous _ _
  obtain ⟨_, hI, hhalf, hlocal⟩ :=
    AppendixC.total_variation_local_bound_provider P Q hac f hf hd D hD
  have hIle : (∫ w in D, AppendixC.densityDeficit f w ∂P.toMeasure) ≤ ε := by
    calc
      _ ≤ ∫ _ in D, ε ∂P.toMeasure := by
        apply setIntegral_mono_on hI (integrable_const ε).integrableOn hD
        intro w hw
        exact max_le (by linarith [neg_abs_le ((f w : ℝ) - 1), hcone w hw]) hε
      _ ≤ ε := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left hε measureReal_le_one
  linarith only [hhalf, hlocal, hIle]

/-- The KE52 repair to `hyp67`: compare each characteristic-cone marginal
with one fixed earlier reference root, then pass through the common past
kernel to obtain uniform remote-past variation decay. -/
private theorem backwardPolymerPastDiameter_tendsto
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z) (b : SignedCocycle)
    (lam : equalSignDomain b) (hpoint : is_point_busemann_limit z b lam)
    (hadd : ∀ a p q : ℝ × ℝ, b lam.1 .minus (a,p) + b lam.1 .minus (p,q) = b lam.1 .minus (a,q))
    (Q : BackwardPolymerFamily)
    (hQ : ∀ t y, is_backward_polymer z b lam.1 .minus t y (Q t y))
    (hcone : ∀ C δ : ℝ, 0 < C → 0 < δ →
      ∃ c R : ℝ, 0 < c ∧ R < -C ∧
        ∀ r : ℝ, r ≤ R → ∀ t ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ (hrt : r ≤ t) (S : BackwardPolymerLaw t),
            is_backward_polymer z b lam.1 .minus t y S →
              S.toMeasure {X | δ ≤ |X ⟨r, hrt⟩ / r + lam.1|} ≤
                ENNReal.ofReal (Real.exp (-c * |r|)))
    (hkernel : ∀ r : ℝ, ∃ K : Kernel ℝ (BackwardPolymerPath r), IsMarkovKernel K ∧
      ∀ (t y : ℝ) (hrt : r < t), (backwardPolymerPastLaw r t hrt.le (Q t y)).toMeasure =
        K ∘ₘ (backwardPolymerMarginal hrt.le (Q t y)).toMeasure)
    (C : ℝ≥0) :
    Tendsto (backwardPolymerPastDiameter Q C) (backwardPolymerPastFilter (-(C : ℝ))) (𝓝 0) := by
  have hzeroC : (0 : ℝ) ∈ Set.Icc (-(C : ℝ)) (C : ℝ) :=
    ⟨neg_nonpos.mpr C.2, C.2⟩
  let p₀ : BackwardPolymerRootBox C := (⟨0, hzeroC⟩, ⟨0, hzeroC⟩)
  let : Nonempty (BackwardPolymerRootBox C) := ⟨p₀⟩
  let C' : ℝ := (C : ℝ) + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  let s : ℝ := -C'
  have hs : s ∈ Set.Icc (-C') C' := ⟨le_rfl, by dsimp [s]; linarith⟩
  have hzero : 0 ∈ Set.Icc (-C') C' := ⟨by linarith, hC'.le⟩
  let L := fun (p : ℝ × ℝ) => Real.exp (-b lam.1 .minus ((s,0),p))
  have hL : Continuous L := Real.continuous_exp.comp
    (((b lam.1 .minus).continuous.comp (continuous_const.prodMk continuous_id)).neg)
  have hcompact : IsCompact (Set.Icc (-C', -C') (C', C')) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hL.continuousOn
  let M' := max M 1
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  have hmajor (p : BackwardPolymerRootBox C) : L (p.1.1,p.2.1) ≤ M' := by
    have hmem : (p.1.1,p.2.1) ∈ Set.Icc (-C',-C') (C',C') :=
      ⟨⟨by dsimp [C']; linarith [p.1.2.1], by dsimp [C']; linarith [p.2.2.1]⟩,
        ⟨by dsimp [C']; linarith [p.1.2.2], by dsimp [C']; linarith [p.2.2.2]⟩⟩
    exact (le_abs_self _).trans ((hM _ hmem).trans (le_max_left _ _))
  have hnonneg (r : Set.Iic (-(C : ℝ))) : 0 ≤ backwardPolymerPastDiameter Q C r := by
    exact (variationNorm_nonneg _ _).trans (le_backwardPolymerPastDiameter Q C r p₀ p₀)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  -- KE52's reference-root repair compares every root to the single earlier root (s, 0), on the same cone.
  obtain ⟨R₁, δ, _, hδ, hratio⟩ := hpoint C' (ε / (16 * M')) hC'
    (div_pos hε (mul_pos (by norm_num) hM'))
  obtain ⟨c, R₂, hc, hR₂, htail⟩ := hcone C' δ hC' hδ
  have hsmall : ∀ᶠ r : ℝ in atBot, Real.exp (-c * |r|) < ε / 16 := by
    have hlim : Tendsto (fun r : ℝ => Real.exp (-c * |r|)) atBot (𝓝 0) := by
      apply (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).congr'
      filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
      simp only [Function.comp_apply, id_eq, abs_of_nonpos hr, neg_mul_neg]
    exact hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 16))
  have hcut : ∀ᶠ r : ℝ in atBot, r ≤ R₁ ∧ r ≤ R₂ ∧ Real.exp (-c * |r|) < ε / 16 :=
    (eventually_le_atBot R₁).and ((eventually_le_atBot R₂).and hsmall)
  have hfilter : Tendsto (Subtype.val : Set.Iic (-(C : ℝ)) → ℝ)
      (backwardPolymerPastFilter (-(C : ℝ))) atBot := tendsto_comap
  filter_upwards [hfilter.eventually hcut] with r hr
  have hrs : r.1 < s := hr.2.1.trans_lt hR₂
  have hrp (p : BackwardPolymerRootBox C) : r.1 < p.1.1 :=
    hrs.trans (by dsimp [s, C']; linarith [p.1.2.1])
  have href (p : BackwardPolymerRootBox C) :
      AppendixC.variationNorm (backwardPolymerMarginal hrs.le (Q s 0))
        (backwardPolymerMarginal (hrp p).le (Q p.1.1 p.2.1)) ≤ ε / 4 := by
    obtain ⟨f, hf, hfval, hd⟩ :=
      backwardPolymerMarginal_likelihood z hz b lam.1 hadd hrs (hrp p) 0 p.2.1
        (Q s 0) (Q p.1.1 p.2.1) (hQ s 0) (hQ p.1.1 p.2.1)
    let D := {w : ℝ | |w / r.1 + lam.1| < δ}
    have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
    have hdcone (w : ℝ) (hw : w ∈ D) : |(f w : ℝ) - 1| ≤ ε / 16 := by
      let q := ((s, (0 : ℝ)), (p.1.1,p.2.1))
      have hq : q ∈ ratioEndpointBox C' := by
        refine ⟨?_, by simpa only [q, abs_zero] using hC'.le, ?_, ?_⟩
        · exact abs_le.mpr hs
        · exact (abs_le.mpr p.1.2).trans (by dsimp [C']; linarith)
        · exact (abs_le.mpr p.2.2).trans (by dsimp [C']; linarith)
      obtain ⟨v, ⟨_, _, _, hv⟩, hεv⟩ := hratio r.1 hr.1 w hw q hq
      have hone : Real.exp (b lam.1 .minus q) * L (p.1.1,p.2.1) = 1 := by
        change Real.exp (b lam.1 .minus q) * Real.exp (-b lam.1 .minus q) = 1
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hfu : (f w : ℝ) = v * L (p.1.1,p.2.1) := (hfval w).trans (by rw [hv])
      change |v - Real.exp (b lam.1 .minus q)| < ε / (16 * M') at hεv
      rw [hfu, ← hone, ← sub_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ (ε / (16 * M')) * M' :=
          mul_le_mul hεv.le (hmajor p) (Real.exp_pos _).le (by positivity)
        _ = ε / 16 := by field_simp
    have hout : (backwardPolymerMarginal hrs.le (Q s 0)).toMeasure.real Dᶜ ≤
        Real.exp (-c * |r.1|) := by
      have ht := htail r.1 hr.2.1 s hs 0 hzero hrs.le (Q s 0) (hQ s 0)
      rw [measureReal_def, backwardPolymerMarginal, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (ContinuousMap.measurable_eval _) hD.compl]
      have hset : (fun X : BackwardPolymerPath s => X ⟨r.1, hrs.le⟩) ⁻¹' Dᶜ =
          {X | δ ≤ |X ⟨r.1, hrs.le⟩ / r.1 + lam.1|} := by ext X; simp [D]
      rw [hset]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    have hv := backwardPolymerMarginal_local_bound _ _ f hf hd D hD (ε / 16) (by positivity) hdcone
    linarith only [hv, hout, hr.2.2]
  obtain ⟨K, hK, hKlaw⟩ := hkernel r.1
  let : IsMarkovKernel K := hK
  have hcmp (p q : BackwardPolymerRootBox C) :
      AppendixC.variationNorm
        (backwardPolymerPastLaw r.1 p.1.1 (r.2.trans p.1.2.1) (Q p.1.1 p.2.1))
        (backwardPolymerPastLaw r.1 q.1.1 (r.2.trans q.1.2.1) (Q q.1.1 q.2.1)) ≤ ε / 2 := by
    -- The common kernel contracts the whole past by the one-time comparison.
    have hv := variationNorm_le_of_common_kernel K _ _ _ _
      (hKlaw p.1.1 p.2.1 (hrp p)) (hKlaw q.1.1 q.2.1 (hrp q))
    -- KE52 compares both terminal laws through the same reference law; this is the triangle bound in hyp67.
    have hpq := variationNorm_le_add (backwardPolymerMarginal (hrp p).le (Q p.1.1 p.2.1))
      (backwardPolymerMarginal hrs.le (Q s 0)) (backwardPolymerMarginal (hrp q).le (Q q.1.1 q.2.1))
    have hsymm (P R : ProbabilityMeasure ℝ) : AppendixC.variationNorm P R =
        AppendixC.variationNorm R P := by
      simp only [AppendixC.variationNorm, SignedMeasure.totalVariation_eq_variation,
        ← neg_sub (↑P : Measure ℝ).toSignedMeasure (↑R : Measure ℝ).toSignedMeasure,
        VectorMeasure.variation_neg]
    simp only [hsymm (backwardPolymerMarginal (hrp p).le (Q p.1.1 p.2.1))
      (backwardPolymerMarginal hrs.le (Q s 0)),
      hsymm (backwardPolymerMarginal (hrp q).le (Q q.1.1 q.2.1))
        (backwardPolymerMarginal hrs.le (Q s 0))] at hpq
    linarith only [hv, hpq, href p, href q]
  have hdiam : backwardPolymerPastDiameter Q C r ≤ ε / 2 :=
    ciSup_le fun p => ciSup_le (hcmp p)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg r)]
  exact hdiam.trans_lt (by linarith)

/-- The tail-agreement implication cited in Kallenberg, Theorem 25.25
(`hyp.ii`): represent the same remote event at an earlier cut and use the
uniform past-diameter limit to show its probabilities agree at all roots. -/
private theorem backwardPolymer_tail_equal (Q : BackwardPolymerFamily)
    (hdiam : ∀ C : ℝ≥0, Tendsto (backwardPolymerPastDiameter Q C)
      (backwardPolymerPastFilter (-(C : ℝ))) (𝓝 0))
    (r s x t y : ℝ) (hrs : r ≤ s) (hrt : r ≤ t)
    (A : BackwardPolymerTailEvent r) :
    (Q s x).toMeasure (backwardPolymerTailPullback r s hrs A) =
      (Q t y).toMeasure (backwardPolymerTailPullback r t hrt A) := by
  let C : ℝ≥0 := ⟨|s| + |x| + |t| + |y|, by positivity⟩
  let p : BackwardPolymerRootBox C :=
    (⟨s, abs_le.mp (by change _ ≤ |s| + |x| + |t| + |y|; linarith [abs_nonneg x, abs_nonneg t, abs_nonneg y])⟩,
      ⟨x, abs_le.mp (by change _ ≤ |s| + |x| + |t| + |y|; linarith [abs_nonneg s, abs_nonneg t, abs_nonneg y])⟩)
  let q : BackwardPolymerRootBox C :=
    (⟨t, abs_le.mp (by change _ ≤ |s| + |x| + |t| + |y|; linarith [abs_nonneg s, abs_nonneg x, abs_nonneg y])⟩,
      ⟨y, abs_le.mp (by change _ ≤ |s| + |x| + |t| + |y|; linarith [abs_nonneg s, abs_nonneg x, abs_nonneg t])⟩)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have he : ∀ᶠ u in backwardPolymerPastFilter (-(C : ℝ)),
      backwardPolymerPastDiameter Q C u < ε := (hdiam C).eventually (gt_mem_nhds hε)
  obtain ⟨E, hE, hEu⟩ := Filter.mem_comap.mp he
  obtain ⟨R, hR⟩ := Filter.eventually_atBot.mp hE
  let u := min (min R (-(C : ℝ))) (min r (-1))
  have hur : u ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hu0 : u < 0 := (min_le_right _ _).trans_lt ((min_le_right r (-1)).trans_lt (by norm_num))
  have huC : u ≤ -(C : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have huR : u ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨D, hD, hAD⟩ := exists_past_preimage_of_tail hur hu0 A
  have hrestrict (v : ℝ) (h : r ≤ v) :
      backwardPolymerTailPullback r v h A =
        backwardPolymerPast u v (hur.trans h) ⁻¹' D := by
    rw [backwardPolymerTailPullback, hAD]
    rfl
  have hpD (v z : ℝ) (h : r ≤ v) :
      (Q v z).toMeasure (backwardPolymerTailPullback r v h A) =
        (backwardPolymerPastLaw u v (hur.trans h) (Q v z)).toMeasure D := by
    rw [hrestrict, backwardPolymerPastLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_backwardPolymerPast (hur.trans h)) hD]
  rw [hpD s x hrs, hpD t y hrt, zero_add]
  exact (abs_measureReal_sub_le_variationNorm _ _ hD).trans
    ((le_backwardPolymerPastDiameter Q C ⟨u, huC⟩ p q).trans (hEu (hR u huR)).le)

set_option linter.unusedVariables false in
/-- In `thm:hyp`, the past laws merge uniformly on root boxes,
the remote tail is common and trivial, and the original and conditioned
past laws converge to each other. The pending dependencies are
`backward_polymer_exists_unique_provider` (`KM-PROVE-MAIN-BACKWARD-EXISTS`),
`backward_polymer_window_characterization_provider` (`KM-PROVE-MAIN-WINDOW`),
and `backward_polymer_uniform_cone_tail` (`KM-PROVE-MAIN-BACKWARD-CONE`). -/
theorem backward_polymer_hyperbolicity_provider_of_deps
    (h_backward_polymer_exists_unique_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        ∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
          (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
          ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
            ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
              ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X)
    (h_backward_polymer_window_characterization_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        ∀ (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t),
          (∃! M : GreensCDRP.PathLaw r t,
            is_icm_dirac_polymer (Z ω) r t hrt
              (backwardPolymerBoundaryMeasure (B ω) lam sig r) y M) ∧
          ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
            is_icm_dirac_polymer (Z ω) r t hrt
              (backwardPolymerBoundaryMeasure (B ω) lam sig r) y
              (backwardPolymerWindowLaw r t Q))
    (h_backward_polymer_uniform_cone_tail :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        ∀ (lam : ℝ) (sig : BusemannSign) (C δ : ℝ), 0 < C → 0 < δ →
          ∃ c R : ℝ, 0 < c ∧ R < -C ∧
            ∀ r : ℝ, r ≤ R → ∀ t ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
              ∀ (hrt : r ≤ t) (Q : BackwardPolymerLaw t),
                is_backward_polymer (Z ω) (B ω) lam sig t y Q →
                  Q.toMeasure {X | δ ≤ |X ⟨r, hrt⟩ / r + lam|} ≤
                    ENNReal.ofReal (Real.exp (-c * |r|)))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
      (∀ t y : ℝ, ∃! R : BackwardPolymerLaw t,
        is_backward_polymer (Z ω) (B ω) lam .minus t y R) ∧
      ∀ Q : BackwardPolymerFamily,
        (∀ t y : ℝ, is_backward_polymer (Z ω) (B ω) lam .minus t y (Q t y)) →
        (∀ C : ℝ≥0, Tendsto (backwardPolymerPastDiameter Q C)
          (backwardPolymerPastFilter (-(C : ℝ))) (𝓝 0)) ∧
        ((∀ (r s x t y : ℝ) (hrs : r ≤ s) (hrt : r ≤ t)
            (A : BackwardPolymerTailEvent r),
          (Q s x).toMeasure (backwardPolymerTailPullback r s hrs A) =
            (Q t y).toMeasure (backwardPolymerTailPullback r t hrt A)) ∧
          ∀ (t y : ℝ) (A : BackwardPolymerTailEvent t),
            (Q t y).toMeasure A.1 = 0 ∨ (Q t y).toMeasure A.1 = 1) ∧
        ∀ (t y : ℝ) (A : BackwardPolymerPositiveEvent t (Q t y)),
          Tendsto (fun r : Set.Iic t => AppendixC.variationNorm
            (backwardPolymerPastLaw r.1 t r.2 (Q t y))
            (backwardPolymerPastLaw r.1 t r.2 (backwardPolymerConditionalLaw t (Q t y) A)))
            (backwardPolymerPastFilter t) (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨E₁, hE₁, hE₁one, hex⟩ :=
    h_backward_polymer_exists_unique_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨E₂, hE₂, hE₂one, hwin⟩ :=
    h_backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨E₃, hE₃, hE₃one, hpoint⟩ :=
    point_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  have hpos := cgh_green_positive_ae P.1 W hW Z hZ
  have hker := backwardPolymer_past_kernel_ae P.1 W hW Z hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have h₁ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₁ := (mem_ae_iff_prob_eq_one hE₁).2 hE₁one
  have h₂ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₂ := (mem_ae_iff_prob_eq_one hE₂).2 hE₂one
  have h₃ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₃ := (mem_ae_iff_prob_eq_one hE₃).2 hE₃one
  have hpos' := (Measure.ae_completion P.1).symm ▸ hpos
  have hker' := (Measure.ae_completion P.1).symm ▸ hker
  have hadd := original_noise_busemann_additivity P.1 W Z B hB
  have hcone := h_backward_polymer_uniform_cone_tail ι P W hW hrecall Z hZ B hB
  -- Choose one environment event for all directions, roots, windows and cuts.
  have hgood := h₁.and (h₂.and (h₃.and (hpos'.and (hker'.and (hadd.and hcone)))))
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω lam hlam
  have hw := Classical.byContradiction (fun hn => hω (hNsub hn))
  obtain ⟨hω₁, hω₂, hω₃, hp, hk, ha, hc⟩ := hw
  refine ⟨fun t y => (hex ω hω₁ lam .minus t y).1, ?_⟩
  intro Q hQ
  have hwindow (a t y : ℝ) (hat : a < t) :=
    (hwin ω hω₂ lam .minus a t y hat).2 (Q t y) (hQ t y)
  have hk' := hk (B ω) lam Q hwindow
  have hcommon (r : ℝ) : ∃ K : Kernel ℝ (BackwardPolymerPath r), IsMarkovKernel K ∧
      ∀ (t y : ℝ) (hrt : r < t), (backwardPolymerPastLaw r t hrt.le (Q t y)).toMeasure =
        K ∘ₘ (backwardPolymerMarginal hrt.le (Q t y)).toMeasure := by
    obtain ⟨K, hK, _, hKlaw⟩ := hk' r
    refine ⟨K, hK, fun t y hrt => ?_⟩
    have hm := hKlaw t y hrt univ MeasurableSet.univ
    simpa only [preimage_univ, Measure.restrict_univ, backwardPolymerPastLaw,
      backwardPolymerMarginal, ProbabilityMeasure.toMeasure_map] using hm
  obtain ⟨l, hlimit⟩ := (hpoint ω hω₃).2 lam hlam
  have hdiam := backwardPolymerPastDiameter_tendsto (Z ω) hp (B ω) ⟨lam, l⟩ hlimit
    (fun a p q => ha lam .minus a.1 a.2 p.1 p.2 q.1 q.2) Q hQ
    (hc lam .minus) hcommon
  -- The uniform variation bound identifies the common tail law.
  have hequal := backwardPolymer_tail_equal Q hdiam
  have htrivial := backwardPolymer_tail_trivial_of_kernel Q hk' hequal
  -- The trivial tail is the limit of conditional expectations on the decreasing past.
  exact ⟨hdiam, ⟨hequal, htrivial⟩, fun t y => backwardPolymer_conditioning_tendsto (Q t y) (htrivial t y)⟩

/-- The backward polymer hyperbolicity conclusions of `thm:hyp`, from the
existence, window characterization, and uniform cone tail providers. -/
theorem backward_polymer_hyperbolicity_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
      (∀ t y : ℝ, ∃! R : BackwardPolymerLaw t,
        is_backward_polymer (Z ω) (B ω) lam .minus t y R) ∧
      ∀ Q : BackwardPolymerFamily,
        (∀ t y : ℝ, is_backward_polymer (Z ω) (B ω) lam .minus t y (Q t y)) →
        (∀ C : ℝ≥0, Tendsto (backwardPolymerPastDiameter Q C)
          (backwardPolymerPastFilter (-(C : ℝ))) (𝓝 0)) ∧
        ((∀ (r s x t y : ℝ) (hrs : r ≤ s) (hrt : r ≤ t)
            (A : BackwardPolymerTailEvent r),
          (Q s x).toMeasure (backwardPolymerTailPullback r s hrs A) =
            (Q t y).toMeasure (backwardPolymerTailPullback r t hrt A)) ∧
          ∀ (t y : ℝ) (A : BackwardPolymerTailEvent t),
            (Q t y).toMeasure A.1 = 0 ∨ (Q t y).toMeasure A.1 = 1) ∧
        ∀ (t y : ℝ) (A : BackwardPolymerPositiveEvent t (Q t y)),
          Tendsto (fun r : Set.Iic t => AppendixC.variationNorm
            (backwardPolymerPastLaw r.1 t r.2 (Q t y))
            (backwardPolymerPastLaw r.1 t r.2 (backwardPolymerConditionalLaw t (Q t y) A)))
            (backwardPolymerPastFilter t) (𝓝 0) :=
  backward_polymer_hyperbolicity_provider_of_deps
    backward_polymer_exists_unique_provider
    backward_polymer_window_characterization_provider
    backward_polymer_uniform_cone_tail ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
