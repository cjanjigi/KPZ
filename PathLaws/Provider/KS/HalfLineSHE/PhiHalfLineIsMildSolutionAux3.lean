module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Chaos.Transform.Plane
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.WalshChaos.RhoKReflection
import GaussianAnalysis.Transform.Pullback
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open GreensCDRP MeasureTheory Filter Topology

/-- Spatial reflection of the coupled noise and Green field, for the
negative case of S, `lem:hlSHE`. Use the planar reflection in `eq:Z_reflect`
and transport the Wiener integrals on the original probability space. -/
theorem exists_reflected_normalizedGreenField
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ (W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (Z' : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)),
      IsWhiteNoise P W' ∧ IsNormalizedGreenField P W' Z' ∧
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        W' f =ᵐ[P] W g) ∧
      ∀ ω s y t x β (h : s ≤ t),
        Z' ω (⟨(s, y, t, x), h⟩, β) =
          Z ω (⟨(s, -y, t, -x), h⟩, β) := by
  -- The reflection preserves volume, so the Gaussian pullback has unit scaling.
  obtain ⟨F, hF, hMap⟩ := plane_spaceReflection_map_volume
  have hScale : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    simpa only [inv_one, ENNReal.ofReal_one, one_smul] using hMap
  obtain ⟨S, U, hS, hU, hW', hIU⟩ :=
    GaussianAnalysis.exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback
      volume P W hW F 1 one_pos hScale
  let R : C(↥timeOrderedQuadruples × ℝ, ↥timeOrderedQuadruples × ℝ) :=
    ⟨fun q => (⟨(q.1.1.1, -q.1.1.2.1, q.1.1.2.2.1, -q.1.1.2.2.2), q.1.2⟩, q.2),
      (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd⟩
  refine ⟨fun f => W (S f), fun ω => (Z ω).comp R, hW', ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
  · obtain ⟨hZm, I, hI, hEval⟩ := hZ
    refine ⟨(ContinuousMap.continuous_precomp R).measurable.comp hZm,
      fun k => (I k).comp (U k).toContinuousLinearMap, fun k => hIU k (I k) (hI k), ?_⟩
    intro s y t x β h
    obtain ⟨hPos, hEq, hTemp⟩ := hEval s (-y) t (-x) β h
    refine ⟨fun ht => ?_, hEq, hTemp⟩
    -- Reflect each chaos kernel; applying the reflection twice fixes its L² representative.
    obtain ⟨V, ⟨g, hg, hLim⟩, hV⟩ := hPos ht
    refine ⟨V, ⟨fun k => U k (g k), ?_, ?_⟩, hV⟩
    · intro k hk
      have hMP := quasiMeasurePreserving_plane_pi F _ hScale k
      filter_upwards [hU k (g k), hMP.ae_eq_comp (hg k hk)] with q h1 h2
      rw [h1, Real.sqrt_one, one_pow, one_mul]
      change (g k : (Fin k → ℝ × ℝ) → ℝ) (fun i => F (q i)) =
        rhoK k s y t x q / heat (t - s) (x - y)
      rw [show (fun i => F (q i)) = fun i => ((q i).1, -(q i).2) from funext fun i => hF (q i)]
      simp only [Function.comp_apply, hF] at h2
      rw [h2, rhoK_space_reflection, neg_sub_neg, heat_sub_comm (t - s) y x]
    · refine hLim.congr fun n => Finset.sum_congr rfl fun k _ => ?_
      have hMP := quasiMeasurePreserving_plane_pi F _ hScale k
      have hSquare : U k (U k (g k)) = g k := by
        apply Lp.ext
        filter_upwards [hU k (U k (g k)), hMP.ae_eq_comp (hU k (g k))] with q h1 h2
        simp only [Real.sqrt_one, one_pow, one_mul, Function.comp_apply] at h1 h2
        rw [h1, h2]
        congr 1
        funext i
        simp only [hF, neg_neg]
      change β ^ k • I k (g k) = β ^ k • I k (U k (U k (g k)))
      rw [hSquare]
  · intro f g hg
    have hSf : S f = g := by
      apply Lp.ext
      have hS' : (S f : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) :=
        (hS f).mono fun q hq => by simpa only [Real.sqrt_one, one_mul, hF, spaceReflectionFun] using hq
      exact hS'.trans hg.symm
    exact ae_of_all _ fun ω => congrArg (fun a => W a ω) hSf


namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped ENNReal PathLaws.KS

private theorem map_density_comp {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (e : A ≃ᵐ A) (he : MeasurePreserving e μ μ) (g : A → ℝ≥0∞) :
    Measure.map e (μ.withDensity (g ∘ e)) = μ.withDensity g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply (g ∘ e) (e.measurable hs), withDensity_apply g hs]
  exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding g s

private theorem neg_pi_preserving (n : ℕ) :
    MeasurePreserving (fun q : Fin n → ℝ => -q) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (fun _ => Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem pathMarginal_neg {t : ℝ} {n : ℕ} (Q : PathLaw 0 t)
    (τ : Fin n → Icc (0 : ℝ) t) :
    pathMarginal (Q.map (fun Y => -Y)) τ =
      (pathMarginal Q τ).map (fun q => -q) := by
  have hGrid : Measurable (pathGrid τ) :=
    measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval (τ i)
  unfold pathMarginal
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hGrid (continuous_neg.measurable),
    Measure.map_map (measurable_neg) hGrid]
  rfl

private theorem pathMarginal_neg_density {t : ℝ} {n : ℕ} (Q : PathLaw 0 t)
    (τ : Fin n → Icc (0 : ℝ) t) (w w' : (Fin n → ℝ) → ℝ) (d d' : ℝ)
    (hw : ∀ q, w' q = w (-q)) (hd : d' = d)
    (hLaw : pathMarginal Q τ = volume.withDensity (fun q => ENNReal.ofReal (w' q / d'))) :
    pathMarginal (Q.map (fun Y => -Y)) τ =
      volume.withDensity (fun q => ENNReal.ofReal (w q / d)) := by
  have hFun : (fun q => ENNReal.ofReal (w' q / d')) =
      (fun q => ENNReal.ofReal (w q / d)) ∘ (MeasurableEquiv.neg (Fin n → ℝ)) := by
    funext q
    rw [hw, hd]
    rfl
  rw [pathMarginal_neg, hLaw, hFun]
  exact map_density_comp volume (MeasurableEquiv.neg _) (neg_pi_preserving n) _

/-- Reflect the pinned law in Dunlap–Sørensen's `eq:Qdef` and the
survival event in `eq:phidef` for the negative case of `lem:hlSHE`. -/
theorem phiHalfLine_reflect_partition (z z' : NormalizedGreenFunction)
    (hZ : ∀ s y t x β (h : s ≤ t),
      z' (⟨(s, y, t, x), h⟩, β) = z (⟨(s, -y, t, -x), h⟩, β))
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (hD' : Integrable (tiltedPartitionWeight z' (σ₊.1 * θ) t (-x) t.2))
    (hDpos' : 0 < tiltedPartition z' (σ₊.1 * θ) t (-x) t.2 hD')
    (Q' : {Q : PathLaw 0 t // IsTiltedPolymer z' (σ₊.1 * θ) t (-x) t.2 hD' hDpos' Q}) :
    ∃ hD : Integrable (tiltedPartitionWeight z (σ₋.1 * θ) t x t.2),
    ∃ hDpos : 0 < tiltedPartition z (σ₋.1 * θ) t x t.2 hD,
    ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer z (σ₋.1 * θ) t x t.2 hD hDpos Q},
      phiHalfLine σ₋ z θ t x hD hDpos Q = phiHalfLine σ₊ z' θ t (-x) hD' hDpos' Q' := by
  have hGreen (s y u r : ℝ) (h : s < u) :
      physicalGreen z' u r s y h = physicalGreen z u (-r) s (-y) h := by
    simp only [physicalGreen, greenFunction, normalizedGreen, hZ, neg_sub_neg]
    rw [heat_sub_comm]
  let N : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hN : MeasurePreserving N volume volume := Measure.measurePreserving_neg volume
  have hW : tiltedPartitionWeight z' (σ₊.1 * θ) t (-x) t.2 =
      tiltedPartitionWeight z (σ₋.1 * θ) t x t.2 ∘ N := by
    funext y
    simp only [tiltedPartitionWeight, Function.comp_apply, N, MeasurableEquiv.neg_apply,
      one_mul, neg_one_mul]
    rw [hGreen 0 y t (-x) t.2, neg_neg, neg_mul, mul_neg, neg_neg]
  -- Change variables in the normalizing integral before transporting the path law.
  have hD : Integrable (tiltedPartitionWeight z (σ₋.1 * θ) t x t.2) :=
    (hN.integrable_comp_emb N.measurableEmbedding).mp (hW ▸ hD')
  have hMass : tiltedPartition z' (σ₊.1 * θ) t (-x) t.2 hD' =
      tiltedPartition z (σ₋.1 * θ) t x t.2 hD := by
    simpa only [tiltedPartition, hW, Function.comp_apply] using
      hN.integral_comp N.measurableEmbedding (tiltedPartitionWeight z (σ₋.1 * θ) t x t.2)
  have hDpos : 0 < tiltedPartition z (σ₋.1 * θ) t x t.2 hD := hMass ▸ hDpos'
  let Q := Q'.1.map (fun Y => -Y)
  have hNeg : Measurable (fun Y : GreensCDRP.Path 0 t => -Y) := continuous_neg.measurable
  have hQ : IsTiltedPolymer z (σ₋.1 * θ) t x t.2 hD hDpos Q := by
    refine ⟨?_, ?_⟩
    -- Push the terminal pin forward by negation.
    · change ∀ᵐ Y ∂Q'.1.toMeasure.map (fun Y => -Y), Y ⟨t, t.2.le, le_rfl⟩ = x
      rw [MeasureTheory.ae_map_iff hNeg.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
      filter_upwards [Q'.2.1] with Y hY
      change -Y ⟨t, t.2.le, le_rfl⟩ = x
      rw [hY, neg_neg]
    · intro n τ hτ h0 ht
      obtain ⟨hStart', hInt', hSlice', hFull', hInner'⟩ := Q'.2.2 n τ hτ h0 ht
      let w := tiltedPinnedWeight z (σ₋.1 * θ) x (fun i => (τ i).1) ((Subtype.strictMono_coe _).comp hτ)
      let w' := tiltedPinnedWeight z' (σ₊.1 * θ) (-x) (fun i => (τ i).1) ((Subtype.strictMono_coe _).comp hτ)
      -- The endpoint and every cylinder coordinate are negated together.
      have hWeight (q : Fin (n + 1) → ℝ) : w' q = w (-q) := by
        have hSnoc : Fin.snoc (α := fun _ => ℝ) (-q) x = -(Fin.snoc (α := fun _ => ℝ) q (-x)) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, Pi.neg_apply, neg_neg]
          · simp only [Fin.snoc_castSucc, Pi.neg_apply]
        change tiltedGreenWeight z' (σ₊.1 * θ) _ _ (Fin.snoc q (-x)) =
          tiltedGreenWeight z (σ₋.1 * θ) _ _ (Fin.snoc (-q) x)
        rw [hSnoc]
        simp only [tiltedGreenWeight, Pi.neg_apply, hGreen, one_mul, neg_mul, mul_neg, neg_neg]
      have hCons (y : ℝ) (u : Fin n → ℝ) :
          -(Fin.cons (α := fun _ => ℝ) y u) = Fin.cons (α := fun _ => ℝ) (-y) (-u) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Pi.neg_apply, Fin.cons_zero, Fin.cons_succ]
      have hLine (u : Fin n → ℝ) : (fun y => w' (Fin.cons y u)) =
          (fun y => w (Fin.cons y (-u))) ∘ N := by
        funext y
        rw [hWeight, hCons]
        rfl
      have hStart (u : Fin n → ℝ) : Integrable (fun y => w (Fin.cons y u)) := by
        have h := hStart' (-u)
        change Integrable (fun y => w' (Fin.cons y (-u))) at h
        rw [hLine, neg_neg] at h
        exact (hN.integrable_comp_emb N.measurableEmbedding).mp h
      have hSlice (u : Fin n → ℝ) :
          (∫ y, w' (Fin.cons y u)) = ∫ y, w (Fin.cons y (-u)) := by
        change (∫ y, (fun y => w' (Fin.cons y u)) y) = _
        rw [hLine]
        change (∫ y, w (Fin.cons (N y) (-u))) = _
        exact hN.integral_comp N.measurableEmbedding (fun y => w (Fin.cons y (-u)))
      have hTwist (m : ℕ) : MeasurableEmbedding (fun u : Fin m → ℝ => -u) :=
        (MeasurableEquiv.neg (Fin m → ℝ)).measurableEmbedding
      change Integrable w' at hInt'
      change Integrable (fun u => ∫ y, w' (Fin.cons y u)) at hSlice'
      have hwEq : w' = w ∘ (fun u => -u) := funext hWeight
      have hsEq : (fun u => ∫ y, w' (Fin.cons y u)) =
          (fun u => ∫ y, w (Fin.cons y u)) ∘ (fun u => -u) := funext hSlice
      -- Negation transports integrability and the densities of both cylinder marginals.
      refine ⟨hStart, (neg_pi_preserving (n + 1)).integrable_comp_emb (hTwist _)|>.mp (hwEq ▸ hInt'),
        (neg_pi_preserving n).integrable_comp_emb (hTwist _)|>.mp (hsEq ▸ hSlice'), ?_, ?_⟩
      · exact pathMarginal_neg_density Q'.1 (fun i => τ i.castSucc) w w' _ _ hWeight hMass hFull'
      · exact pathMarginal_neg_density Q'.1 (fun i => τ i.succ.castSucc)
          (fun u => ∫ y, w (Fin.cons y u)) (fun u => ∫ y, w' (Fin.cons y u)) _ _ hSlice hMass hInner'
  refine ⟨hD, hDpos, ⟨Q, hQ⟩, ?_⟩
  -- Negating a path exchanges the survival events, and the partition mass is preserved.
  have hSurv : (fun Y : GreensCDRP.Path 0 t => -Y) ⁻¹' negativeSurvival t = positiveSurvival t := by
    ext Y
    change (∀ s, -Y s < 0) ↔ ∀ s, 0 < Y s
    simp only [neg_lt_zero]
  unfold phiHalfLine
  rw [ite_eq_right (by norm_num : ¬ σ₋.1 = 1), ite_eq_left (show σ₊.1 = 1 from rfl), hMass]
  change (Q'.1.toMeasure.map (fun Y => -Y)).real (negativeSurvival t) * _ =
    Q'.1.toMeasure.real (positiveSurvival t) * _
  rw [measureReal_def, measureReal_def, Measure.map_apply hNeg, hSurv]
  rw [show negativeSurvival t = {Y : GreensCDRP.Path 0 t | MapsTo Y univ (Iio 0)} from by
    ext Y
    exact ⟨fun h s _ => h s, fun h s => h (mem_univ s)⟩]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) t)))
    (isOpen_Iio : IsOpen (Iio (0 : ℝ)))).measurableSet

end PathLaws.KS

end
