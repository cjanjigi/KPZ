module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux2
public import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.Walsh.GridForm
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.FiltrationCompatible
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

private theorem mixed_norm_dominated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) (hr : 0 < r)
    (f : ℕ → Ω × (ℝ × ℝ) → ℝ) (g : Ω × (ℝ × ℝ) → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hbound : ∀ n, ∀ᵐ z ∂(P.prod Q), ‖f n z‖ ≤ ‖g z‖)
    (hfinite : (∫⁻ q, eLpNorm (fun ω => g (ω, q)) (ENNReal.ofReal r) P ^ 2 ∂Q) ≠ ⊤)
    (hlim : ∀ᵐ z ∂(P.prod Q), Tendsto (fun n => f n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q, eLpNorm (fun ω => f n (ω, q)) (ENNReal.ofReal r) P ^ 2 ∂Q)
      atTop (𝓝 0) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hnorm (k : Ω × (ℝ × ℝ) → ℝ) (hk : Measurable k) (q : ℝ × ℝ) :
      eLpNorm (fun ω => k (ω, q)) (ENNReal.ofReal r) P =
        (∫⁻ ω, ‖k (ω, q)‖ₑ ^ r ∂P) ^ (1 / r) := by
    have hq : Measurable (fun ω => k (ω, q)) := hk.comp measurable_prodMk_right
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top
      hq.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  have hm (k : Ω × (ℝ × ℝ) → ℝ) (hk : Measurable k) :
      Measurable (fun q => eLpNorm (fun ω => k (ω, q)) (ENNReal.ofReal r) P ^ 2) := by
    simp only [hnorm k hk]
    exact ((hk.enorm.pow_const r).lintegral_prod_left'.pow_const _).pow_const _
  have hswap := (Measure.measurePreserving_swap (μ := Q) (ν := P)).quasiMeasurePreserving
  have hb n := Measure.ae_ae_of_ae_prod (hswap.ae (hbound n))
  have hl := Measure.ae_ae_of_ae_prod (hswap.ae hlim)
  suffices h : Tendsto (fun n => ∫⁻ q, eLpNorm (fun ω => f n (ω, q)) (ENNReal.ofReal r) P ^ 2 ∂Q)
      atTop (𝓝 (∫⁻ _ : ℝ × ℝ, (0 : ℝ≥0∞) ∂Q)) by simpa only [lintegral_zero] using h
  refine tendsto_lintegral_of_dominated_convergence _ (fun n => hm _ (hf n)) (fun n => ?_)
    hfinite ?_
  · filter_upwards [hb n] with q hq
    exact pow_le_pow_left' (eLpNorm_mono_ae ((hf n).comp measurable_prodMk_right).aestronglyMeasurable hq) 2
  · filter_upwards [ae_all_iff.mpr hb, hl, ae_lt_top (hm g hg) hfinite] with q hq hqLim hqFin
    have hi : (∫⁻ ω, ‖g (ω, q)‖ₑ ^ r ∂P) ≠ ⊤ := by
      intro he
      rw [hnorm g hg, he, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / r)] at hqFin
      simp at hqFin
    have hd : Tendsto (fun n => ∫⁻ ω, ‖f n (ω, q)‖ₑ ^ r ∂P) atTop (𝓝 0) := by
      simpa only [lintegral_zero] using
        (tendsto_lintegral_of_dominated_convergence
          (F := fun n ω => ‖f n (ω, q)‖ₑ ^ r) (f := fun _ => 0) _
          (fun n => ((hf n).comp measurable_prodMk_right).enorm.pow_const r)
          (fun n => (hq n).mono fun ω hω => ENNReal.rpow_le_rpow
            (enorm_le_iff_norm_le.mpr (show ‖f n (ω, q)‖ ≤ ‖g (ω, q)‖ from hω)) hr.le)
          hi (hqLim.mono fun ω hω => by
            have h₂ : Tendsto (fun n => f n (ω, q)) atTop (𝓝 0) := hω
            have h₁ := continuous_enorm.continuousAt.tendsto.comp h₂
            simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hr, Function.comp_apply] using
              h₁.ennrpow_const r))
    simp only [hnorm _ (hf _)]
    simpa only [Function.comp_apply, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / r), zero_pow
      (by decide : (2 : ℕ) ≠ 0)] using
      ENNReal.Tendsto.pow (n := 2) (hd.ennrpow_const (1 / r))

-- Bounded functions of one elementary sum are elementary after disjoint grid refinement.
private theorem exists_bounded_comp_walsh_span {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : ∀ (t t' : ℝ) (ht : s ≤ t) (htt' : t ≤ t'), G t ht ≤ G t' (ht.trans htt'))
    (hGle : ∀ (t : ℝ) (ht : s ≤ t), G t ht ≤ mΩ)
    (q : ℝ≥0∞) (X : Lp ℝ 2 (P.prod Q))
    (hX : X ∈ Submodule.span ℝ (walshElementaryIntegrands P s G 2))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφ₀ : φ 0 = 0) (M : ℝ)
    (hφM : ∀ r, ‖φ r‖ ≤ M) :
    ∃ Y : Lp ℝ 2 (P.prod Q), Y ∈ Submodule.span ℝ (walshElementaryIntegrands P s G q) ∧
      (Y : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z => φ (X z) := by
  classical
  obtain ⟨N, τ, hτ, L, A, c, hmono, hAm, hAf, hAd, hcG, _, hg⟩ :=
    exists_grid_form_of_mem_span P s G hG 2 X hX
  let R := fun (j : Fin N) (l : Fin L) => Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l
  have hR j l : MeasurableSet (R j l) := measurableSet_Ioc.prod (hAm l)
  have hRf j l : Q (R j l) ≠ ∞ := volume_Ioc_prod_ne_top _ _ (hAf l)
  have hM (j : Fin N) (l : Fin L) : Measurable (fun ω => φ (c j l ω)) :=
    hφ.comp ((hcG j l).mono (hGle _ _) le_rfl)
  have hLp (j : Fin N) (l : Fin L) (p : ℝ≥0∞) : MemLp (fun ω => φ (c j l ω)) p P :=
    MemLp.of_bound (hM j l).aestronglyMeasurable M (.of_forall fun _ => hφM _)
  let E (j : Fin N) (l : Fin L) :=
    (memLp_two_mul_indicator P _ (hLp j l 2) _ (hR j l) (hRf j l)).toLp _
  have hE j l :
      E j l ∈ walshElementaryIntegrands P s G q :=
    toLp_mem_walshElementarySet P s G q (τ j.castSucc) (τ j.succ) (hτ j.castSucc)
      (A l) _ (hR j l) (hRf j l) (hmono Fin.castSucc_lt_succ)
      (hφ.comp (hcG j l)) (hLp j l q) (hLp j l 2)
  refine ⟨∑ j, ∑ l, E j l, Submodule.sum_mem _ (fun j _ =>
    Submodule.sum_mem _ (fun l _ => Submodule.subset_span (hE j l))), ?_⟩
  have he j l : (E j l : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z =>
      φ (c j l z.1) * (R j l).indicator (fun _ => (1 : ℝ)) z.2 := MemLp.coeFn_toLp _
  filter_upwards [hg, Lp.coeFn_fun_finsetSum Finset.univ (fun j => ∑ l, E j l),
    ae_all_iff.mpr (fun j => Lp.coeFn_fun_finsetSum Finset.univ (E j)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (he j))] with z hz hs ht hu
  rw [hs, hz]
  simp only [ht, hu]
  change (∑ j, ∑ l, φ (c j l z.1) * (R j l).indicator (fun _ => (1 : ℝ)) z.2) =
    φ (∑ j, ∑ l, c j l z.1 * (R j l).indicator (fun _ => (1 : ℝ)) z.2)
  have hunique {j j' : Fin N} {l l' : Fin L} (h : z.2 ∈ R j l) (h' : z.2 ∈ R j' l') :
      j = j' ∧ l = l' := by
    refine ⟨?_, by_contra fun hne => (Set.disjoint_left.mp (hAd hne) h.2 h'.2)⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : j.succ ≤ j'.castSucc := by change j.val + 1 ≤ j'.val; omega
      exact (not_lt_of_ge (h.1.2.trans (hmono.monotone hle))) h'.1.1
    · have hle : j'.succ ≤ j.castSucc := by change j'.val + 1 ≤ j.val; omega
      exact (not_lt_of_ge (h'.1.2.trans (hmono.monotone hle))) h.1.1
  have hsum (d : Fin N → Fin L → ℝ) {j : Fin N} {l : Fin L} (h : z.2 ∈ R j l) :
      (∑ i, ∑ k, d i k * (R i k).indicator (fun _ => (1 : ℝ)) z.2) = d j l := by
    rw [Finset.sum_eq_single j, Finset.sum_eq_single l, indicator_of_mem h, mul_one]
    · intro k _ hk
      rw [indicator_of_notMem (fun hk' => hk (hunique hk' h).2), mul_zero]
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro k _
      rw [indicator_of_notMem (fun hk' => hi (hunique hk' h).1), mul_zero]
    · simp
  by_cases hzR : ∃ j l, z.2 ∈ R j l
  · obtain ⟨j, l, hjl⟩ := hzR
    rw [hsum (fun i k => φ (c i k z.1)) hjl, hsum (fun i k => c i k z.1) hjl]
  · have hn j l : z.2 ∉ R j l := fun h => hzR ⟨j, l, h⟩
    simp only [indicator_of_notMem (hn _ _), mul_zero, Finset.sum_const_zero, hφ₀]

-- Restriction to a finite time-space rectangle preserves elementary sums.
private theorem exists_restrict_walsh_span {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (q : ℝ≥0∞) (hq : 2 ≤ q) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (X : Lp ℝ 2 (P.prod Q)) (hX : X ∈ Submodule.span ℝ (walshElementaryIntegrands P s G q)) :
    ∃ Y : Lp ℝ 2 (P.prod Q), Y ∈ Submodule.span ℝ (walshElementaryIntegrands P s G q) ∧
      (Y : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z =>
        (Ioc s T ×ˢ B).indicator (fun v => X (z.1, v)) z.2 := by
  classical
  let S := Ioc s T ×ˢ B
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨a, b, has, A, c, hab, hA, hAf, hcG, hcq, he⟩ := hX
    let b' := min b T
    let R := Ioc a b' ×ˢ (A ∩ B)
    have hR : MeasurableSet R := measurableSet_Ioc.prod (hA.inter hB)
    have hRf : Q R ≠ ∞ := volume_Ioc_prod_ne_top _ _
      (ne_top_of_le_ne_top hAf (measure_mono Set.inter_subset_left))
    have hsR : (Ioc a b ×ˢ A) ∩ S = R := by
      ext z
      change (z.1 ∈ Ioc a b ∧ z.2 ∈ A) ∧ (z.1 ∈ Ioc s T ∧ z.2 ∈ B) ↔
        (z.1 ∈ Ioc a b' ∧ z.2 ∈ A ∩ B)
      exact ⟨fun h => ⟨⟨h.1.1.1, le_min h.1.1.2 h.2.1.2⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.1.2.trans (min_le_left _ _)⟩, h.2.1⟩,
          ⟨⟨has.trans_lt h.1.1, h.1.2.trans (min_le_right _ _)⟩, h.2.2⟩⟩⟩
    have hI : (fun z : Ω × (ℝ × ℝ) => c z.1 * R.indicator (fun _ => (1 : ℝ)) z.2)
        =ᵐ[P.prod Q] fun z => S.indicator (fun v => X (z.1, v)) z.2 := by
      filter_upwards [he] with z hz
      by_cases hs : z.2 ∈ S
      · rw [indicator_of_mem hs]
        change _ = X z
        rw [hz, ← hsR]
        by_cases hr : z.2 ∈ Ioc a b ×ˢ A
        · rw [indicator_of_mem (show z.2 ∈ (Ioc a b ×ˢ A) ∩ S from ⟨hr, hs⟩), indicator_of_mem hr]
        · rw [indicator_of_notMem (show z.2 ∉ (Ioc a b ×ˢ A) ∩ S from fun h => hr h.1), indicator_of_notMem hr]
      · rw [indicator_of_notMem hs, ← hsR, indicator_of_notMem (show z.2 ∉ (Ioc a b ×ˢ A) ∩ S from fun h => hs h.2), mul_zero]
    by_cases ht : a < b'
    · let hf := memLp_two_mul_indicator P c (hcq.mono_exponent hq) _ hR hRf
      exact ⟨hf.toLp _, Submodule.subset_span (toLp_mem_walshElementarySet P s G q a b' has
        (A ∩ B) c hR hRf ht hcG hcq (hcq.mono_exponent hq)), hf.coeFn_toLp.trans hI⟩
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (P.prod Q), hI] with z hz hw
      have hr : z.2 ∉ R := fun h => ht (h.1.1.trans_le h.1.2)
      simpa only [hz, Pi.zero_apply, indicator_of_notMem hr, mul_zero] using hw
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (P.prod Q)] with z hz
    change ((0 : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) z =
      S.indicator (fun v => (0 : Lp ℝ 2 (P.prod Q)) (z.1, v)) z.2
    by_cases hs : z.2 ∈ S
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hz, Pi.zero_apply]
  | add X X' _ _ ih ih' =>
    obtain ⟨Y, hY, he⟩ := ih
    obtain ⟨Y', hY', he'⟩ := ih'
    refine ⟨Y + Y', Submodule.add_mem _ hY hY', ?_⟩
    filter_upwards [Lp.coeFn_add Y Y', Lp.coeFn_add X X', he, he'] with z hsum hsum' hz hz'
    rw [hsum, Pi.add_apply, hz, hz']
    change S.indicator (fun v => X (z.1, v)) z.2 + S.indicator (fun v => X' (z.1, v)) z.2 =
      S.indicator (fun v => (X + X') (z.1, v)) z.2
    by_cases hs : z.2 ∈ S
    · simp only [indicator_of_mem hs, show (z.1, z.2) = z from rfl, hsum', Pi.add_apply]
    · simp only [indicator_of_notMem hs, add_zero]
  | smul r X _ ih =>
    obtain ⟨Y, hY, he⟩ := ih
    refine ⟨r • Y, Submodule.smul_mem _ r hY, ?_⟩
    filter_upwards [Lp.coeFn_smul r Y, Lp.coeFn_smul r X, he] with z hr hr' hz
    rw [hr, Pi.smul_apply, hz]
    change r • S.indicator (fun v => X (z.1, v)) z.2 =
      S.indicator (fun v => (r • X) (z.1, v)) z.2
    by_cases hs : z.2 ∈ S
    · simp only [indicator_of_mem hs, show (z.1, z.2) = z from rfl, hr', Pi.smul_apply]
    · simp only [indicator_of_notMem hs, smul_zero]

private theorem clamp_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    ‖min (max x (-M)) M‖ ≤ M ∧ ‖min (max x (-M)) M‖ ≤ ‖x‖ ∧
      ‖min (max x (-M)) M - x‖ ≤ ‖x‖ := by
  simp only [Real.norm_eq_abs]
  rcases le_or_gt x (-M) with hx | hx
  · rw [max_eq_right hx, min_eq_left (by linarith : -M ≤ M), abs_neg, abs_of_nonneg hM,
      abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonneg (sub_nonneg.mpr hx)]
    exact ⟨le_rfl, by linarith, by linarith⟩
  · rw [max_eq_left hx.le]
    rcases le_or_gt x M with hxM | hxM
    · rw [min_eq_left hxM, sub_self, abs_zero]
      exact ⟨abs_le.mpr ⟨hx.le, hxM⟩, le_rfl, abs_nonneg _⟩
    · rw [min_eq_right hxM.le, abs_of_nonneg hM, abs_of_nonneg (hM.trans hxM.le),
        abs_of_nonpos (sub_nonpos.mpr hxM.le)]
      exact ⟨le_rfl, hxM.le, by linarith⟩

private theorem exists_span_near_cropped {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : (t : ℝ) → 0 ≤ t → MeasurableSpace Ω)
    (hG : ∀ (t t' : ℝ) (ht : 0 ≤ t) (htt' : t ≤ t'), G t ht ≤ G t' (ht.trans htt'))
    (hGle : ∀ (t : ℝ) (ht : 0 ≤ t), G t ht ≤ mΩ)
    (r : ℝ) (hr : 2 ≤ r)
    (X : Lp ℝ 2 (P.prod Q))
    (A : ℕ → Lp ℝ 2 (P.prod Q))
    (hA : ∀ n, A n ∈ Submodule.span ℝ (walshElementaryIntegrands P 0 G 2))
    (ha : ∀ᵐ z ∂(P.prod Q), Tendsto (fun n => A n z) atTop (𝓝 (X z)))
    (T M : ℝ) (hM : 0 ≤ M) (B : Set ℝ) (hB : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (Y : Lp ℝ 2 (P.prod Q))
    (hY : (Y : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z =>
      (Ioc 0 T ×ˢ B).indicator (fun _ => min (max (X z) (-M)) M) z.2) :
    ∃ C : ℕ → Lp ℝ 2 (P.prod Q),
      (∀ n, C n ∈ Submodule.span ℝ (walshElementaryIntegrands P 0 G (ENNReal.ofReal r))) ∧
      Tendsto (fun n => walshMNormSq P (ENNReal.ofReal r) (C n - Y)) atTop (𝓝 0) := by
  let R := Ioc 0 T ×ˢ B
  let clamp := fun x : ℝ => min (max x (-M)) M
  have hc : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hc₀ : clamp 0 = 0 := by simp [clamp, hM, neg_nonpos.mpr hM]
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  choose D hD hd using fun n => exists_bounded_comp_walsh_span P 0 G hG hGle
    (ENNReal.ofReal r) (A n) (hA n) clamp hc.measurable hc₀ M fun x => (clamp_bounds hM x).1
  choose C hC he using fun n =>
    exists_restrict_walsh_span P 0 G (ENNReal.ofReal r) hr2 T B hB (D n) (hD n)
  refine ⟨C, hC, ?_⟩
  let f := fun (n : ℕ) (z : Ω × (ℝ × ℝ)) =>
    R.indicator (fun v => clamp (A n (z.1, v)) - clamp (X (z.1, v))) z.2
  have hfm n : Measurable (f n) := by
    have hm : MeasurableSet (Prod.snd ⁻¹' R : Set (Ω × (ℝ × ℝ))) :=
      (measurableSet_Ioc.prod hB).preimage measurable_snd
    change Measurable ((Prod.snd ⁻¹' R).indicator (fun z => clamp (A n z) - clamp (X z)))
    exact ((hc.measurable.comp (Lp.stronglyMeasurable (A n)).measurable).sub
      (hc.measurable.comp (Lp.stronglyMeasurable X).measurable)).indicator hm
  have hf n : ((C n - Y : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] f n := by
    filter_upwards [hd n, he n, hY, Lp.coeFn_sub (C n) Y] with z hdz hez hyz hz
    change C n z = R.indicator (fun v => D n (z.1, v)) z.2 at hez
    change Y z = R.indicator (fun _ => clamp (X z)) z.2 at hyz
    rw [hz, Pi.sub_apply, hez, hyz]
    by_cases hq : z.2 ∈ R
    · simpa only [f, indicator_of_mem hq, Prod.eta] using congrArg (· - clamp (X z)) hdz
    · simp only [f, indicator_of_notMem hq, sub_zero]
  simp_rw [fun n => walshMNormSq_congr_ae P (ENNReal.ofReal r) (C n - Y) (f n) (hf n)]
  let g := fun z : Ω × (ℝ × ℝ) => R.indicator (fun _ => 2 * M) z.2
  have hgm : Measurable g := (measurable_const.indicator (measurableSet_Ioc.prod hB)).comp measurable_snd
  refine mixed_norm_dominated P r (by linarith) f g hfm hgm (fun n => .of_forall fun z => ?_) ?_ ?_
  · by_cases hq : z.2 ∈ R
    · simp only [f, g, indicator_of_mem hq, Prod.eta, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * M)]
      exact (norm_sub_le _ _).trans (by linarith [(clamp_bounds hM (A n z)).1, (clamp_bounds hM (X z)).1])
    · simp only [f, g, indicator_of_notMem hq]
      exact le_rfl
  · have hgq (q : ℝ × ℝ) :
        eLpNorm (fun ω : Ω => g (ω, q)) (ENNReal.ofReal r) P ^ 2 =
          R.indicator (fun _ => (‖2 * M‖ₑ : ℝ≥0∞) ^ 2) q := by
      by_cases hq : q ∈ R
      · simp only [g, indicator_of_mem hq]
        rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (by linarith : 0 < r)).ne' (IsProbabilityMeasure.ne_zero P),
          measure_univ, ENNReal.one_rpow, mul_one]
      · simp [g, indicator_of_notMem hq]
    simp_rw [hgq]
    rw [lintegral_indicator_const (measurableSet_Ioc.prod hB)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (volume_Ioc_prod_ne_top _ _ hBf)
  · filter_upwards [ha] with z hz
    by_cases hq : z.2 ∈ R
    · have hlim := hc.continuousAt.tendsto.comp hz
      simpa only [f, indicator_of_mem hq, Prod.eta, Function.comp_apply, sub_self] using
        hlim.sub (tendsto_const_nhds (x := clamp (X z)))
    · simp only [f, indicator_of_notMem hq]
      exact tendsto_const_nhds

private theorem exists_cropped_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℝ) (hr : 0 < r) (x : Lp ℝ 2 (P.prod Q))
    (hX : walshMNormSq P (ENNReal.ofReal r) x ≠ ⊤)
    (haa : ∀ᵐ z ∂(P.prod Q), z.2.1 ≤ 0 → x z = 0) :
    ∃ Y : ℕ → Lp ℝ 2 (P.prod Q),
      (∀ n, (Y n : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] fun z =>
        (Ioc 0 (n : ℝ) ×ˢ Icc (-(n : ℝ)) (n : ℝ)).indicator
          (fun _ => min (max (x z) (-(n : ℝ))) n) z.2) ∧
      Tendsto (fun n => walshMNormSq P (ENNReal.ofReal r) (Y n - x)) atTop (𝓝 0) := by
  let B := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  let R := fun n : ℕ => Ioc 0 (n : ℝ) ×ˢ B n
  let F := fun (n : ℕ) (z : Ω × (ℝ × ℝ)) =>
    (R n).indicator (fun _ => min (max (x z) (-(n : ℝ))) n) z.2
  have hm n : Measurable (F n) := by
    change Measurable ((Prod.snd ⁻¹' R n).indicator
      (fun z : Ω × (ℝ × ℝ) => min (max (x z) (-(n : ℝ))) n))
    exact (((Lp.stronglyMeasurable x).measurable.max measurable_const).min measurable_const).indicator
      ((measurableSet_Ioc.prod measurableSet_Icc).preimage measurable_snd)
  have hFbound n z : ‖F n z‖ ≤ ‖x z‖ ∧ ‖F n z - x z‖ ≤ ‖x z‖ := by
    by_cases h : z.2 ∈ R n
    · simpa only [F, indicator_of_mem h] using (clamp_bounds (Nat.cast_nonneg n) (x z)).2
    · simp only [F, indicator_of_notMem h, norm_zero, zero_sub, norm_neg]
      exact ⟨norm_nonneg _, le_rfl⟩
  have hmem n : MemLp (F n) 2 (P.prod Q) :=
    (Lp.memLp x).of_le (hm n).aestronglyMeasurable (.of_forall fun z => (hFbound n z).1)
  let Y := fun n => (hmem n).toLp (F n)
  have hY n : (Y n : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] F n := (hmem n).coeFn_toLp
  have htail : Tendsto (fun n => walshMNormSq P (ENNReal.ofReal r) (Y n - x)) atTop (𝓝 0) := by
    have he (n : ℕ) : ((Y n - x : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod Q] fun z => F n z - x z := by
      filter_upwards [Lp.coeFn_sub (Y n) x, hY n] with z hz h
      rw [hz, Pi.sub_apply, h]
    simp_rw [fun n => walshMNormSq_congr_ae P (ENNReal.ofReal r) (Y n - x) (fun z => F n z - x z) (he n)]
    refine mixed_norm_dominated P r hr (fun n z => F n z - x z) (fun z => x z)
      (fun n => (hm n).sub (Lp.stronglyMeasurable x).measurable)
      (Lp.stronglyMeasurable x).measurable (fun n => .of_forall fun z => (hFbound n z).2)
      hX ?_
    filter_upwards [haa] with z hz
    apply tendsto_const_nhds.congr'
    by_cases ht : 0 < z.2.1
    · have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
      filter_upwards [hcast.eventually_ge_atTop (max z.2.1 (max |z.2.2| |x z|))] with n hn
      have habs : |z.2.2| ≤ (n : ℝ) := (le_max_of_le_right (le_max_left _ _)).trans hn
      have hxabs : |x z| ≤ (n : ℝ) := (le_max_of_le_right (le_max_right _ _)).trans hn
      have hR : z.2 ∈ R n := ⟨⟨ht, (le_max_left _ _).trans hn⟩, abs_le.mp habs⟩
      change (0 : ℝ) = (R n).indicator (fun _ => min (max (x z) (-(n : ℝ))) n) z.2 - x z
      rw [indicator_of_mem hR, max_eq_left (abs_le.mp hxabs).1,
        min_eq_left (abs_le.mp hxabs).2, sub_self]
    · exact .of_forall fun n => by
        have hR : z.2 ∉ R n := fun h => ht h.1.1
        change (0 : ℝ) = (R n).indicator (fun _ => min (max (x z) (-(n : ℝ))) n) z.2 - x z
        rw [indicator_of_notMem hR, hz (le_of_not_gt ht), sub_zero]
  exact ⟨Y, hY, htail⟩

private theorem exists_walsh_mixedNorm_approximation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (r : ℝ) (hr : 2 ≤ r) (X : walshDomain P 0 (noiseFiltration P W 0))
    (hX : walshMNormSq P (ENNReal.ofReal r) X < ⊤) :
    ∃ Xn : ℕ → Lp ℝ 2 (P.prod Q),
      (∀ n, Xn n ∈ Submodule.span ℝ
        (walshElementaryIntegrands P 0 (noiseFiltration P W 0) (ENNReal.ofReal r))) ∧
      Tendsto (fun n => walshMNormSq P (ENNReal.ofReal r)
        (Xn n - (X : Lp ℝ 2 (P.prod Q)))) atTop (𝓝 0) := by
  let G := noiseFiltration P W 0
  let x : Lp ℝ 2 (P.prod Q) := X
  have hx : x ∈ closure (Submodule.span ℝ (walshElementaryIntegrands P 0 G 2) :
      Set (Lp ℝ 2 (P.prod Q))) := by
    rw [← Submodule.topologicalClosure_coe]
    exact X.2
  obtain ⟨A, hA, hconv⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨ι, _, hι⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have haa : ∀ᵐ z ∂(P.prod Q), 0 ≥ z.2.1 → x z = 0 := by
    have hsupport (n : ℕ) : ∀ᵐ z ∂(P.prod Q), 0 ≥ z.2.1 → A n z = 0 := by
      obtain ⟨N, τ, hτ, L, B, c, _, _, _, _, _, _, he⟩ :=
        exists_grid_form_of_mem_span P 0 G (noiseFiltration_mono P W 0) 2 (A n) (hA n)
      filter_upwards [he] with z hz ht
      have hnot (j : Fin N) (l : Fin L) : z.2 ∉ Ioc (τ j.castSucc) (τ j.succ) ×ˢ B l :=
        fun h => ((hτ _).trans_lt h.1.1).not_ge ht
      simp only [hz, indicator_of_notMem (hnot _ _), mul_zero, Finset.sum_const_zero]
    filter_upwards [hι, ae_all_iff.mpr hsupport] with z hz hsz ht
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr fun n => (hsz (ι n) ht).symm)
  obtain ⟨Y, hY, htail⟩ := exists_cropped_limit P r (by linarith) x hX.ne haa
  let B := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  choose C hC hCconv using fun j : ℕ =>
    exists_span_near_cropped P G (noiseFiltration_mono P W 0) (noiseFiltration_le P W hW.1 0)
      r hr x (A ∘ ι) (fun n => hA _) hι j j (Nat.cast_nonneg _) (B j) measurableSet_Icc
      (by simp [B]) (Y j) (hY j)
  let E := ENNReal.ofReal r
  let ε := fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)
  have hεpos (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have htail' : Tendsto (fun n => walshMNormSq P E (Y n - x) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
      htail.ennrpow_const (1 / 2)
  choose j hj using fun n => (ENNReal.tendsto_nhds_zero.mp htail' (ε n) (hεpos n)).exists
  have hex (n : ℕ) : ∃ k, walshMNormSq P E (C (j n) k - Y (j n)) ^ (1 / 2 : ℝ) ≤ ε n := by
    have h : Tendsto (fun k => walshMNormSq P E (C (j n) k - Y (j n)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
        (hCconv (j n)).ennrpow_const (1 / 2)
    exact (ENNReal.tendsto_nhds_zero.mp h _ (hεpos n)).exists
  choose k hk using hex
  refine ⟨fun n => C (j n) (k n), fun n => hC _ _, ?_⟩
  have htri (n : ℕ) : walshMNormSq P E (C (j n) (k n) - x) ^ (1 / 2 : ℝ) ≤ ε n + ε n := by
    rw [← sub_add_sub_cancel (C (j n) (k n)) (Y (j n)) x]
    exact (walshMNormSq_add_rpow_le P r (by linarith) _ _).trans (add_le_add (hk n) (hj n))
  have hs : Tendsto (fun n => walshMNormSq P E (C (j n) (k n) - x) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ε n + ε n) atTop (𝓝 0) := by simpa only [zero_add] using hε.add hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) htri
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    using ENNReal.Tendsto.pow (n := 2) hs

/-- The Walsh readout used in Dunlap–Sørensen `eq:stochtermconverges`
satisfies the Walsh moment inequality by approximation in the mixed norm. -/
theorem walsh_readout_moment_le_of_mixedNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (r : ℝ) (hr : 2 ≤ r) (X : walshDomain P 0 (noiseFiltration P W 0))
    (hX : walshMNormSq P (ENNReal.ofReal r) X < ⊤) :
    eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal r) P ^ 2 ≤
      ENNReal.ofReal (r - 1) *
        eLpNorm (fun u : ℝ => u) (ENNReal.ofReal r) (gaussianReal 0 1) ^ 2 *
        walshMNormSq P (ENNReal.ofReal r) X := by
  obtain ⟨Xn, hXn, hconv⟩ := exists_walsh_mixedNorm_approximation P W hW r hr X hX
  exact eLpNorm_walshIntegral_sq_le_of_tendsto P W hW 0 _ (isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0)
    J hJ r hr X Xn hXn hconv

/-- The square-kernel majorant in KS-E43 for Dunlap–Sørensen
`eq:secondmomentintegrals` also bounds the mixed norm when the squared
section norms obey the prescribed time profile. -/
theorem killedWalsh_mixedNormSq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : HalfLineSign) (θ T : ℝ)
    (r : ℝ) :
    ∃ K > (0 : ℝ), ∀ (U : halfLineDomain σ → Ω → ℝ) (b : ℝ → ℝ), Measurable b →
      (∃ C : ℝ, ∀ s ∈ Ioc 0 T, 0 ≤ b s ∧ b s ≤ C) →
      (∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        eLpNorm (U p.1) (ENNReal.ofReal r) P ^ 2 ≤
          ENNReal.ofReal (b p.1.1.1 * Real.exp (2 * σ.1 * θ * p.1.1.2))) →
      ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
      ∀ X : Lp ℝ 2 (P.prod Q),
        (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ U p →
        IntegrableOn (fun s => b s / Real.sqrt (p.1.1.1 - s)) (Ioo 0 p.1.1.1) ∧
        walshMNormSq P (ENNReal.ofReal r) X ≤
          ENNReal.ofReal (K * Real.exp (2 * σ.1 * θ * p.1.1.2) *
            (∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s))) := by
  obtain ⟨K, hK, hbound⟩ := killedWalshIntegrand_sq_integral_le P σ θ T
  refine ⟨K, hK, fun U b hb hB hU p hp X hX => ?_⟩
  obtain ⟨C, hC⟩ := hB
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let d := fun q : halfLineDomain σ => Real.sqrt (b q.1.1 * Real.exp (2 * σ.1 * θ * q.1.2))
  let V := fun (q : halfLineDomain σ) (_ : Ω) => d q
  have hd : Measurable d := Real.continuous_sqrt.measurable.comp
    ((hb.comp (measurable_fst.comp measurable_subtype_coe)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_snd.comp measurable_subtype_coe))))
  have hV (q : halfLineInterior σ) (hq : q.1.1.1 ≤ T) :
      Integrable (fun ω => |V q.1 ω| ^ 2) P ∧
        (∫ ω, |V q.1 ω| ^ 2 ∂P) ≤ b q.1.1.1 * Real.exp (2 * σ.1 * θ * q.1.1.2) := by
    refine ⟨integrable_const (|d q.1| ^ 2) (μ := P), ?_⟩
    have hb0 := (hC q.1.1.1 ⟨q.2.1, hq⟩).1
    simp only [V, d, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sq_abs,
      Real.sq_sqrt (mul_nonneg hb0 (Real.exp_pos _).le), le_rfl]
  obtain ⟨htime, hi, hle⟩ := hbound V (hd.comp measurable_snd) b hb ⟨C, hC⟩ hV p hp
  refine ⟨htime, ?_⟩
  have hsection (q : ℝ × ℝ) :
      eLpNorm (fun ω => killedWalshIntegrand σ U p (ω, q)) (ENNReal.ofReal r) P ^ 2 ≤
        ENNReal.ofReal (killedWalshIntegrand σ V p (Classical.arbitrary Ω, q) ^ 2) := by
    by_cases h : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
    · let j : halfLineInterior σ :=
        ⟨⟨q, h.1.1.le, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩, h.1.1, h.2⟩
      let k := GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) h.1.2
      have hq := h.1.2.le.trans hp
      have hb0 := (hC q.1 ⟨h.1.1, hq⟩).1
      have hfun : (fun ω => killedWalshIntegrand σ U p (ω, q)) = k • U j.1 := by
        funext ω
        rw [killedWalshIntegrand, dite_eq_left h]
        rfl
      rw [hfun, eLpNorm_const_smul, mul_pow, killedWalshIntegrand, dite_eq_left h,
        mul_pow, ENNReal.ofReal_mul (sq_nonneg k), ← ofReal_norm, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg k), sq_abs]
      have hv : V j.1 (Classical.arbitrary Ω) ^ 2 =
          b q.1 * Real.exp (2 * σ.1 * θ * q.2) :=
        Real.sq_sqrt (mul_nonneg hb0 (Real.exp_pos _).le)
      rw [hv]
      exact mul_le_mul' le_rfl (hU j hq)
    · have e : (fun ω => killedWalshIntegrand σ U p (ω, q)) = (0 : Ω → ℝ) := by
        funext ω
        exact dite_eq_right h
      rw [e, killedWalshIntegrand, dite_eq_right h]
      simp
  rw [walshMNormSq_congr_ae P _ X _ hX]
  refine (lintegral_mono hsection).trans ?_
  have hconst (ω : Ω) (q : ℝ × ℝ) :
      killedWalshIntegrand σ V p (ω, q) =
        killedWalshIntegrand σ V p (Classical.arbitrary Ω, q) := by
    unfold killedWalshIntegrand
    split_ifs <;> rfl
  have he : (∫⁻ q, ENNReal.ofReal (killedWalshIntegrand σ V p (Classical.arbitrary Ω, q) ^ 2) ∂Q) =
      ENNReal.ofReal (∫ z, killedWalshIntegrand σ V p z ^ 2 ∂(P.prod Q)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
      lintegral_prod_symm (μ := P) (ν := Q)
        (fun z => ENNReal.ofReal (killedWalshIntegrand σ V p z ^ 2)) ((measurable_killedWalshIntegrand (hd.comp measurable_snd) p).pow_const 2).ennreal_ofReal.aemeasurable]
    congr 1
    funext q
    simp_rw [hconst]
    simp
  exact he.trans_le (ENNReal.ofReal_le_ofReal hle)

end PathLaws.KS

end
