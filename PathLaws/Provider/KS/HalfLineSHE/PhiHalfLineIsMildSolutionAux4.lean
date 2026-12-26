module

public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.Defs
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set
open scoped ENNReal

private theorem noiseSigma_le_of_reflected_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (W W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW' : ∀ f, Measurable (W' f))
    (hCov : ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        W' f =ᵐ[P] W g)
    (a b : EReal) (hab : a < b) :
    noiseSigma P W' a b hab ≤ noiseSigma P W a b hab := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
  have hF : MeasurePreserving F volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  refine sup_le (iSup₂_le fun f hf => ?_) (nullSigmaAlgebra_le_noiseSigma P W a b hab)
  let g := Lp.compMeasurePreserving F hF f
  have hfg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) :=
    Lp.coeFn_compMeasurePreserving f hF
  have hg : g ∈ timeBandL2 a b hab := by
    filter_upwards [hfg, hF.quasiMeasurePreserving.ae hf] with q hq hs hqBand
    exact hq.trans (hs hqBand)
  exact (measurable_of_ae_eq_of_nullSigmaAlgebra_le P
    (nullSigmaAlgebra_le_noiseSigma P W a b hab)
    (measurable_noiseSigma_of_mem_timeBandL2 P W a b hab g hg) (hW' f) (hCov f g hfg)).comap_le

/-- Spatial reflection preserves `noiseFiltration`, since
it preserves each time band and pulls back all of its test functions.
This supplies adaptedness for the reflection in S, `lem:hlSHE`. -/
theorem noiseFiltration_eq_of_spaceReflection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (W W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : ∀ f, Measurable (W f)) (hW' : ∀ f, Measurable (W' f))
    (hCov : ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        W' f =ᵐ[P] W g)
    (s t : ℝ) (hst : s ≤ t) :
    noiseFiltration P W' s t hst = noiseFiltration P W s t hst := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
  have hF : MeasurePreserving F volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  have hInv (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (hfg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ)) :
      W f =ᵐ[P] W' g := by
    apply (hCov g f ?_).symm
    filter_upwards [hF.quasiMeasurePreserving.ae hfg] with q hq
    simpa only [F, spaceReflectionFun, neg_neg] using hq.symm
  -- Reflection is involutive, so the time-band inclusions go both ways.
  simp only [noiseFiltration]
  exact iInf_congr fun a => iInf_congr fun b => iInf_congr fun ha => iInf_congr fun hb =>
    le_antisymm (noiseSigma_le_of_reflected_test P W W' hW' hCov a b _)
      (noiseSigma_le_of_reflected_test P W' W hW hInv a b _)

/-- Spatial reflection conjugates operators satisfying `IsWalshIntegral`
with the same time filtration. This supplies the stochastic change of
variables for the negative case of Dunlap–Sørensen `lem:hlSHE`. -/
theorem exists_walshIntegral_spaceReflection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hCov : ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        W' f =ᵐ[P] W g)
    (G : (t : ℝ) → 0 ≤ t → MeasurableSpace Ω)
    (J' : walshDomain P 0 G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ' : IsWalshIntegral P W' 0 G J') :
    ∃ J : walshDomain P 0 G →ₗᵢ[ℝ] Lp ℝ 2 P,
      IsWalshIntegral P W 0 G J ∧
      ∀ X' : walshDomain P 0 G, ∃ X : walshDomain P 0 G,
        ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod volume]
          (fun q => ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
            Ω × (ℝ × ℝ) → ℝ) (q.1, q.2.1, -q.2.2)) ∧ J X = J' X' := by
  let ν : Measure (ℝ × ℝ) := volume
  let μ := P.prod ν
  let N : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
  have hF : MeasurePreserving F ν ν :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  let R : Ω × (ℝ × ℝ) → Ω × (ℝ × ℝ) := fun q => (q.1, F q.2)
  have hR : MeasurePreserving R μ μ := (MeasurePreserving.id P).prod hF
  let S : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ R hR
  have hS (X : Lp ℝ 2 μ) : S X =ᵐ[μ] X ∘ R := Lp.coeFn_compMeasurePreserving X hR
  have hRect (a b : ℝ) (B : Set ℝ) :
      F ⁻¹' (Ioc a b ×ˢ B) = Ioc a b ×ˢ (N ⁻¹' B) := rfl
  have hElem (X : Lp ℝ 2 μ) (a b : ℝ) (B : Set ℝ) (Y : Ω → ℝ)
      (hX : X =ᵐ[μ] fun q => Y q.1 * (Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) q.2) :
      S X =ᵐ[μ] (fun q => Y q.1 * (Ioc a b ×ˢ (N ⁻¹' B)).indicator (fun _ => (1 : ℝ)) q.2) := by
    filter_upwards [hS X, hR.quasiMeasurePreserving.ae_eq_comp hX] with q h1 h2
    rw [h1, h2]
    change Y q.1 * (Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) (F q.2) =
      Y q.1 * (Ioc a b ×ˢ (N ⁻¹' B)).indicator (fun _ => (1 : ℝ)) q.2
    rw [← hRect]
    by_cases h : F q.2 ∈ Ioc a b ×ˢ B
    · rw [indicator_of_mem h, indicator_of_mem (show q.2 ∈ F ⁻¹' (Ioc a b ×ˢ B) from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show q.2 ∉ F ⁻¹' (Ioc a b ×ˢ B) from h)]
  -- Spatial reflection maps every elementary integrand to another one.
  have hMem : walshDomain P 0 G ≤ (walshDomain P 0 G).comap S.toLinearMap := by
    apply walshDomain_le_of_isClosed
    · exact (isClosed_walshDomain P 0 G).preimage S.continuous
    · rintro X ⟨a, b, ha, B, Y, hab, hB, hBf, hYG, hY, hX⟩
      apply walshElementarySet_subset_walshDomain P 0 G
      have hN : MeasurePreserving N volume volume := Measure.measurePreserving_neg volume
      have hBf' : volume (N ⁻¹' B) ≠ ∞ := by
        rw [hN.measure_preimage hB.nullMeasurableSet]
        exact hBf
      exact ⟨a, b, ha, N ⁻¹' B, Y, hab, N.measurable hB, hBf', hYG, hY, hElem X a b B Y hX⟩
  let T : walshDomain P 0 G →ₗᵢ[ℝ] walshDomain P 0 G :=
    { toFun := fun X => ⟨S X.1, hMem X.2⟩
      map_add' := fun X Y => Subtype.ext (S.map_add X.1 Y.1)
      map_smul' := fun c X => Subtype.ext (S.map_smul c X.1)
      norm_map' := fun X => S.norm_map X.1 }
  -- Conjugation preserves the elementary noise readouts by the reflection covariance.
  let J := J'.comp T
  refine ⟨J, ?_, ?_⟩
  · intro X a b ha B Y hMeas hFin hab hYG hY hX
    let A := Ioc a b ×ˢ B
    let A' := Ioc a b ×ˢ (N ⁻¹' B)
    have hA' : MeasurableSet A' := hF.measurable hMeas
    have hFin' : ν A' ≠ ∞ := by
      change ν (F ⁻¹' A) ≠ ∞
      rw [hF.measure_preimage hMeas.nullMeasurableSet]
      exact hFin
    have hInd : (indicatorConstLp 2 hMeas hFin (1 : ℝ) : ℝ × ℝ → ℝ) =ᵐ[ν]
        spaceReflectionFun (indicatorConstLp 2 hA' hFin' (1 : ℝ) : ℝ × ℝ → ℝ) := by
      have hh := hF.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hA') (hμs := hFin') (c := (1 : ℝ)))
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hMeas) (hμs := hFin) (c := (1 : ℝ)), hh] with q h1 h2
      change _ = (indicatorConstLp 2 hA' hFin' (1 : ℝ) : ℝ × ℝ → ℝ) (F q)
      rw [h1, h2]
      change A.indicator (fun _ => (1 : ℝ)) q = (F ⁻¹' A).indicator (fun _ => (1 : ℝ)) (F q)
      have hIn : F (F q) = q := by simp only [F, neg_neg]
      by_cases h : q ∈ A
      · rw [indicator_of_mem h, indicator_of_mem
          (show F q ∈ F ⁻¹' A from by change F (F q) ∈ A; rwa [hIn])]
      · rw [indicator_of_notMem h, indicator_of_notMem
          (show F q ∉ F ⁻¹' A from by change F (F q) ∉ A; rwa [hIn])]
    exact (hJ' (T X) a b ha (N ⁻¹' B) Y hA' hFin' hab hYG hY
      (hElem X.1 a b B Y hX)).trans ((hCov _ _ hInd).mono fun _ h => congrArg (Y _ * ·) h)
  · intro X
    -- Applying reflection twice recovers the original L² representative.
    refine ⟨T X, hS X.1, ?_⟩
    have hInv : T (T X) = X := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hS (S X.1), hR.quasiMeasurePreserving.ae_eq_comp (hS X.1)] with q h1 h2
      change S (S X.1) q = X.1 q
      rw [h1, h2]
      simp only [Function.comp_apply, R, F, neg_neg]
    exact congrArg J' hInv

end GreensCDRP

end
