module

public import KPZErgodicity.Frozen.Main.Busemann.BusemannEternalDomain
public import KPZErgodicity.Frozen.Main.BusemannRegularity.IsLocallyHolderCocycle
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.Busemann.BusemannEternalDomainAe
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
import GreensCDRP.InitialConditions.Provider.Holder
import GreensCDRP.KPZ.AsymptoticSlopeData
import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
import PathLaws.Polymer.StationaryOCY.MollifierLimitsAux
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The gap-box seminorm in `prop:IC:Holder` bounds the time-space increment at a fixed
restart time and inverse temperature. -/
private theorem fixed_restart_holder_bound
    (z : C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ)) (μ : Measure ℝ)
    (δ B K T α γ η s β : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hη : 0 < η)
    (hfin : GreensCDRP.timeSpaceInverseTemperatureHolderSeminorm α γ η
      (GreensCDRP.timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) (fun p =>
        (GreensCDRP.superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
          p.2.1.1 μ).toReal) < ∞)
    (t x u y : ℝ)
    (hp : ((s, t, x), β) ∈ GreensCDRP.timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B)
    (hq : ((s, u, y), β) ∈ GreensCDRP.timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) :
    |(GreensCDRP.superposition z β s t x hp.1.1 μ).toReal -
      (GreensCDRP.superposition z β s u y hq.1.1 μ).toReal| ≤
      (GreensCDRP.timeSpaceInverseTemperatureHolderSeminorm α γ η
        (GreensCDRP.timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) (fun p =>
          (GreensCDRP.superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
            p.2.1.1 μ).toReal)).toReal * (|u - t| ^ α + |y - x| ^ γ) := by
  let Γ := GreensCDRP.timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B
  let p : ↥Γ := ⟨((s, t, x), β), hp⟩
  let q : ↥Γ := ⟨((s, u, y), β), hq⟩
  let F : ↥Γ → ℝ := fun p =>
    (GreensCDRP.superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal
  by_cases heq : t = u ∧ x = y
  · obtain ⟨rfl, rfl⟩ := heq
    simp [Real.zero_rpow hα.ne', Real.zero_rpow hγ.ne']
  · have hpq : p ≠ q := by
      intro h
      have hval := congrArg Subtype.val h
      apply heq
      exact ⟨by simpa [p, q] using congrArg (fun a : (ℝ × ℝ × ℝ) × ℝ => a.1.2.1) hval,
        by simpa [p, q] using congrArg (fun a : (ℝ × ℝ × ℝ) × ℝ => a.1.2.2) hval⟩
    have hD : 0 < |u - t| ^ α + |y - x| ^ γ := by
      by_cases ht : t = u
      · have hx : x ≠ y := fun h => heq ⟨ht, h⟩
        have hxpos : 0 < |y - x| ^ γ :=
          Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx.symm)) _
        have ht0 : 0 ≤ |u - t| ^ α := Real.rpow_nonneg (abs_nonneg _) _
        linarith
      · have htpos : 0 < |u - t| ^ α :=
          Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht))) _
        have hx0 : 0 ≤ |y - x| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
        linarith
    have hle : ENNReal.ofReal (|F p - F q| /
        (|u - t| ^ α + |y - x| ^ γ)) ≤
        GreensCDRP.timeSpaceInverseTemperatureHolderSeminorm α γ η Γ F := by
      unfold GreensCDRP.timeSpaceInverseTemperatureHolderSeminorm
      have h : ENNReal.ofReal (|F p - F q| /
        (|u - t| ^ α + |s - s| ^ α + |y - x| ^ γ + |β - β| ^ η)) ≤
        (⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q), ENNReal.ofReal (|F p - F q| /
          (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
           |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η))) := by
        exact le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl))
      simpa [Real.zero_rpow hα.ne', Real.zero_rpow hη.ne'] using h
    rw [ENNReal.ofReal_le_iff_le_toReal hfin.ne, div_le_iff₀ hD] at hle
    exact hle

/-- Cocycle additivity transfers the anchored estimate to both endpoints, as used in
`b cont`. -/
private theorem cocycle_holder_of_anchored_bound
    (b : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (o : ℝ × ℝ) (S : Set (ℝ × ℝ))
    (α γ C : ℝ)
    (hadd : ∀ a c d, b a c + b c d = b a d)
    (hbound : ∀ a ∈ S, ∀ c ∈ S,
      |b o a - b o c| ≤ C * (|a.1 - c.1| ^ α + |a.2 - c.2| ^ γ))
    (a c d e : ℝ × ℝ) (ha : a ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    |b a c - b d e| ≤ C *
      (|a.1 - d.1| ^ α + |c.1 - e.1| ^ α +
       |a.2 - d.2| ^ γ + |c.2 - e.2| ^ γ) := by
  -- Express each cocycle increment using the common anchor.
  have h₁ : b a c = b o c - b o a := by linarith [hadd o a c]
  have h₂ : b d e = b o e - b o d := by linarith [hadd o d e]
  rw [h₁, h₂]
  -- The triangle inequality combines the two anchored estimates.
  have ht := abs_add_le (b o c - b o e) (-(b o a - b o d))
  have hc' := hbound c hc e he
  have ha' := hbound a ha d hd
  rw [abs_neg] at ht
  have hid : b o c - b o a - (b o e - b o d) =
      (b o c - b o e) + (-(b o a - b o d)) := by ring
  rw [hid]
  calc
    _ ≤ |b o c - b o e| + |b o a - b o d| := ht
    _ ≤ _ + _ := add_le_add hc' ha'
    _ = _ := by ring

private theorem anchored_exp_mem_icm
    (b : ContinuousCocycle) (lam s : ℝ)
    (hg : Tendsto (busemannAnchoredSpatialGrowthError b lam s)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (b ((0, 0), (s, x))))) ∈
      GreensCDRP.icm := by
  let f : ℝ → ℝ := fun x => b ((0, 0), (s, x))
  have hf : Continuous f := b.continuous.comp (by fun_prop)
  have hlocal (R : ℝ) : ∃ C : ℝ, ∀ x ∈ Set.Icc (-R) R, |f x| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
      (K := Set.Icc (-R) R) hf.abs.continuousOn
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  -- The absolute error gives the same signed slope on both half-lines.
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → dist (f x / x) lam < ε := by
    have hsmall := (tendsto_order.1 hg).2 _ (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hsmall)
    refine ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx => ?_⟩
    have hxne : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ((le_max_right R 1).trans hx))
    have hraw : |x|⁻¹ * |f x - lam * x| < ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε).mp (hR |x| ((le_max_left _ _).trans hx) ⟨x, hxne⟩ rfl)
    have hdiv : f x / x - lam = (f x - lam * x) / x := by field_simp
    rw [Real.dist_eq, hdiv, abs_div, div_eq_mul_inv, mul_comm]
    exact hraw
  have hbot : Tendsto (fun x => f x / x) atBot (𝓝 lam) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR, h⟩ := htail ε hε
    refine eventually_atBot.2 ⟨-R, fun x hx => h x ?_⟩
    rw [abs_of_nonpos (hx.trans (neg_nonpos.mpr hR.le))]
    linarith only [hx]
  have htop : Tendsto (fun x => f x / x) atTop (𝓝 lam) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR, h⟩ := htail ε hε
    exact eventually_atTop.2 ⟨R, fun x hx => h x (by rwa [abs_of_nonneg (hR.le.trans hx)])⟩
  exact GreensCDRP.withDensity_exp_mem_icm_of_mem_hoa ⟨hf.measurable, hlocal, hbot, htop⟩

set_option linter.unusedVariables false in
/-- The signed Busemann cocycles satisfy the simultaneous local Hölder bounds of
`b cont`. The proof uses restart-profile growth from `bus:exp3'` and recovery
from `NEBus2`, together with `busemann_eternal_domain_ae_provider` from
`KM-PROVE-MAIN-ETERNAL-DOMAIN` and `busemann_anchored_spatial_growth_provider`
from `KM-PROVE-MAIN-SPATIAL-GROWTH`. -/
theorem busemann_locally_holder_provider_of_deps
    (h_busemann_eternal_domain_ae_provider :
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
          HermiteSobolev.completedMeasure P.1 E = 1 ∧
          ∀ ω ∈ E, B ω ∈ busemannEternalDomain (Z ω))
    (h_busemann_anchored_spatial_growth_provider :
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
          ∀ (t lam : ℝ) (sig : BusemannSign),
            Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
              (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (lam : ℝ) (sig : BusemannSign) (alpha gamma : ℝ),
        0 < alpha → alpha < 1 / 4 → 0 < gamma → gamma < 1 / 2 →
          is_locally_holder_cocycle (B ω lam sig) alpha gamma := by
  -- Intersect the recovery, growth, additivity, and superposition events in the completion.
  let : IsProbabilityMeasure P.1 := P.property.1
  have hholder := GreensCDRP.Provider.superposition_holder_lt_top _ P.1 W hW Z hZ
  rw [← Measure.ae_completion P.1] at hholder
  have hgrowth := h_busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB
  have hadd := original_noise_busemann_additivity P.1 W Z B hB
  obtain ⟨E, hEm, hE, heternal⟩ := h_busemann_eternal_domain_ae_provider
    ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  filter_upwards [hEae, hgrowth, hadd, hholder] with ω hω hgrowth hadd hholder
  intro lam sig alpha gamma hα hα' hγ hγ' K hK
  let b := B ω lam sig
  have ha (a c d : ℝ × ℝ) : b (a, c) + b (c, d) = b (a, d) :=
    hadd lam sig a.1 a.2 c.1 c.2 d.1 d.2
  let S := Prod.fst '' K ∪ Prod.snd '' K
  have hS : IsCompact S := (hK.image continuous_fst).union (hK.image continuous_snd)
  -- Choose one restart strictly before both endpoints of every pair in the compact.
  obtain ⟨R, hR, hbox⟩ := hS.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  let s := -R - 1
  have hgap (p : ℝ × ℝ) (hp : p ∈ S) :
      ((s, p.1, p.2), (1 : ℝ)) ∈
        GreensCDRP.timeSpaceTripleGapBox (R + 1) R 1 ×ˢ Set.Icc (-1) 1 := by
    have hcoords : |p.1| ≤ R ∧ |p.2| ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs]
        using hbox hp
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp hcoords.1
    have hst : s < p.1 := by dsimp [s]; linarith only [ht₁]
    have hs : s ∈ Set.Icc (-(R + 1)) (R + 1) :=
      ⟨by dsimp [s]; linarith, by dsimp [s]; linarith only [hR]⟩
    have ht : p.1 ∈ Set.Icc (-(R + 1)) (R + 1) :=
      ⟨by linarith only [ht₁], by linarith only [ht₂]⟩
    have hδ : 1 ≤ p.1 - s := by dsimp [s]; linarith only [ht₁]
    exact ⟨⟨hst, hs, ht, abs_le.mp hcoords.2, hδ⟩, by norm_num⟩
  -- Growth supplies the ICM profile in the origin normalization of the recovery identity.
  let μ := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (b ((0, 0), (s, x)))))
  have hμ : μ ∈ GreensCDRP.icm := anchored_exp_mem_icm b lam s (hgrowth s lam sig)
  let U : ℝ × ℝ → ℝ := fun p => Real.exp (b ((0, 0), p))
  have hrec (p : ℝ × ℝ) (hp : s < p.1) :
      U p = (GreensCDRP.superposition (Z ω) 1 s p.1 p.2 hp μ).toReal :=
    ((heternal ω hω).2 lam sig s p.1 p.2 hp).2.2.2.2.2.1
  -- Apply the companion Hölder theorem to this measure, with temperature fixed at one.
  have hfin := ((hholder μ μ hμ hμ).2 1 1 R (R + 1) one_pos one_pos hR
    (by positivity) alpha gamma (1 / 2) ⟨hα, hα'⟩ ⟨hγ, hγ'⟩ (by norm_num)).1
  let C := (GreensCDRP.timeSpaceInverseTemperatureHolderSeminorm alpha gamma (1 / 2)
    (GreensCDRP.timeSpaceTripleGapBox (R + 1) R 1 ×ˢ Set.Icc (-1) 1) (fun p =>
      (GreensCDRP.superposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
        p.2.1.1 μ).toReal)).toReal
  have hU (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) :
      |U p - U q| ≤ C * (|p.1 - q.1| ^ alpha + |p.2 - q.2| ^ gamma) := by
    rw [hrec p (hgap p hp).1.1, hrec q (hgap q hq).1.1]
    rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
    exact
      fixed_restart_holder_bound (Z ω) μ 1 1 R (R + 1) alpha gamma (1 / 2) s 1
        hα hγ (by norm_num) hfin p.1 p.2 q.1 q.2 (hgap p hp) (hgap q hq)
  -- The positive continuous solution has a positive minimum on the enclosing compact box.
  have hUc : Continuous U := Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  obtain ⟨p₀, _, hmin⟩ := (isCompact_closedBall (x := (0 : ℝ × ℝ)) (r := R)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ hUc.continuousOn
  let m := U p₀
  have hm : 0 < m := Real.exp_pos _
  let o := (s, (0 : ℝ))
  have hlog (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) :
      |b (o, p) - b (o, q)| ≤
        (m⁻¹ * C) * (|p.1 - q.1| ^ alpha + |p.2 - q.2| ^ gamma) := by
    -- Changing the normalization from the origin to the restart adds a common constant.
    have hshift : b (o, p) - b (o, q) = b ((0, 0), p) - b ((0, 0), q) := by
      linarith only [ha (0, 0) o p, ha (0, 0) o q]
    rw [hshift]
    have h := PathLaws.StationaryOCY.abs_log_sub_le hm
      (show m ≤ U p from hmin (hbox hp)) (show m ≤ U q from hmin (hbox hq))
    change |Real.log (Real.exp (b ((0, 0), p))) - Real.log (Real.exp (b ((0, 0), q)))| ≤ _ at h
    rw [Real.log_exp, Real.log_exp] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hU p q hp hq) (inv_nonneg.mpr hm.le)).trans_eq
      (mul_assoc _ _ _).symm)
  -- Additivity expresses each increment as the difference of two anchored logarithms.
  refine ⟨m⁻¹ * C, mul_nonneg (inv_nonneg.mpr hm.le) ENNReal.toReal_nonneg, ?_⟩
  intro q hq r hr
  exact cocycle_holder_of_anchored_bound (fun a c => b (a, c)) o S alpha gamma _
    ha (fun p hp q hq => hlog p q hp hq) q.1 q.2 r.1 r.2
    (Or.inl ⟨q, hq, rfl⟩) (Or.inr ⟨q, hq, rfl⟩)
    (Or.inl ⟨r, hr, rfl⟩) (Or.inr ⟨r, hr, rfl⟩)

/-- The signed Busemann cocycles satisfy `b cont`, by the eternal-domain theorem
`SHE` and the anchored spatial-growth theorem `bus:exp'`. -/
theorem busemann_locally_holder_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (lam : ℝ) (sig : BusemannSign) (alpha gamma : ℝ),
        0 < alpha → alpha < 1 / 4 → 0 < gamma → gamma < 1 / 2 →
          is_locally_holder_cocycle (B ω lam sig) alpha gamma := by
  exact busemann_locally_holder_provider_of_deps
    busemann_eternal_domain_ae_provider
    busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity
end
