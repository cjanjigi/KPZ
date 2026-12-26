module

public import KPZErgodicity.Main.Shape.LineSpatialBoundsTransfer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter AppendixC
open scoped Topology ENNReal

/-- Line-source spatial bounds on the common completed event. Source: `l2p-bnds` (KM-E13). -/
theorem line_source_spatial_bounds_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ kappa mu : D, (kappa : ℝ) < mu →
        ∀ eps : Set.Ioi (0 : ℝ),
          ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
            ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
              ∀ C : ℝ, 0 < C → ∃ R : ℝ, R < -C ∧
                ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
                  ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
                    (∀ y : ℝ, x < y → ∃ ratio : ℝ,
                      is_line_source_ratio (Z p.1) f r t x t y ratio ∧
                      ratio ≤ lineSpatialBoundMultiplier eps lam y *
                        Real.exp (extendedBusemann p mu ((t,x),(t,y)))) ∧
                    (∀ y : ℝ, y < x → ∃ ratio : ℝ,
                      is_line_source_ratio (Z p.1) f r t x t y ratio ∧
                      ratio ≤ lineSpatialBoundMultiplier eps lam y *
                        Real.exp (extendedBusemann p kappa ((t,x),(t,y)))) :=
by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  have hconstructed : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  obtain ⟨delta, hevents⟩ := line_spatial_bounds_events ι P W hW hrecall Z hZ
    BM hBM D hdense ν hconstructed
  -- Take a measurable full subset of the simultaneous completed event.
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hevents)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro p hp kappa mu hkm eps lam hlam f hf C hC
  have he := Classical.byContradiction (fun hn => hp (hNsub hn))
  obtain ⟨⟨hg, hgreen⟩, hshape, hadd, hflank⟩ := he
  let g : PositiveGreenFunction := ⟨Z p.1, hg⟩
  let C' : Set.Ioi (0 : ℝ) := ⟨C, hC⟩
  obtain ⟨R₀, hflank⟩ := hflank kappa mu hkm eps C'
  -- The closed cone is strictly narrower than the pointwise comparison cone.
  obtain ⟨d, gamma, hd, hdsmall, hgamma, hext⟩ :=
    line_exterior_mass g hgreen f lam hf C ((delta kappa mu hkm eps C').1 / 2)
      hC (div_pos (delta kappa mu hkm eps C').2 (by norm_num))
  have hdstrict : d < (delta kappa mu hkm eps C').1 := by
    have hp := (delta kappa mu hkm eps C').2
    linarith
  obtain ⟨K₁, hK₁⟩ := line_spatial_cocycle_lower (extendedBusemann p mu) mu lam C
    hC.le (hshape mu) (hadd mu)
  obtain ⟨K₂, hK₂⟩ := line_spatial_cocycle_lower (extendedBusemann p kappa) kappa lam C
    hC.le (hshape kappa) (hadd kappa)
  let K := max K₁ K₂
  have hcent := line_central_mass g hgreen f lam hf d C (gamma / 2) hd hC (by positivity)
  have hloc := hf.2.1
  -- The positive rate gap makes the exterior prefactor arbitrarily small.
  have htarget : 0 < (1 + eps.1) * eps.1 * Real.exp (-K) := by
    exact mul_pos (mul_pos (add_pos_of_pos_of_nonneg (by norm_num) (le_of_lt eps.2)) eps.2) (Real.exp_pos _)
  have htime : Tendsto (fun r : NegativeReal => (gamma / 2) * (r : ℝ)) negativeInfinity atBot :=
    (tendsto_const_mul_atBot_of_pos (show 0 < gamma / 2 by positivity)).2 tendsto_comap
  have hdecay := (Real.tendsto_exp_atBot.comp htime).eventually (eventually_lt_nhds htarget)
  have hsmall : ∀ᶠ r : NegativeReal in negativeInfinity,
      Real.exp (-(gamma - gamma / 2) * |(r : ℝ)|) ≤
        (1 + eps.1) * eps.1 * Real.exp (-K) := by
    filter_upwards [hdecay] with r hr
    apply le_of_lt
    convert hr using 1
    rw [abs_of_neg r.property]
    congr 1
    ring
  -- One threshold works for local integrability, both masses and the rate gap.
  have hall : ∀ᶠ r : NegativeReal in negativeInfinity,
      (LocallyIntegrable (fun z => (f ⟨r, r.property.le⟩ z : ℝ)) volume) ∧
      (∀ t y : ℝ, |t| ≤ C → ∀ hrt : (r : ℝ) < t,
        IntegrableOn (fun z => green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ))
          (Set.Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|))ᶜ volume ∧
        (∫ z in (Set.Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|))ᶜ,
          green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ)) ≤
          Real.exp ((lam ^ 2 / 2 - 1 / 24 - gamma) * |(r : ℝ)| + (|lam| + 2) * |y|)) ∧
      (∀ t x : ℝ, |t| ≤ C → |x| ≤ C → ∀ hrt : (r : ℝ) < t,
        IntegrableOn (fun z => green g.1 r z t x hrt * (f ⟨r, r.property.le⟩ z : ℝ))
          (Set.Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|)) volume ∧
        Real.exp ((lam ^ 2 / 2 - 1 / 24 - gamma / 2) * |(r : ℝ)|) ≤
          ∫ z in Set.Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|),
            green g.1 r z t x hrt * (f ⟨r, r.property.le⟩ z : ℝ)) ∧
      Real.exp (-(gamma - gamma / 2) * |(r : ℝ)|) ≤
        (1 + eps.1) * eps.1 * Real.exp (-K) := by
    filter_upwards [hloc, hext, hcent, hsmall] with r hl he hc hs
    exact ⟨hl, he, hc, hs⟩
  change {r : NegativeReal | _} ∈ Filter.comap (fun r : NegativeReal => (r : ℝ)) atBot at hall
  obtain ⟨T, hT, hsub⟩ := Filter.mem_comap.mp hall
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp hT
  let R := min T₀ (min R₀.1 (-C - 1))
  refine ⟨R, ?_, ?_⟩
  · dsimp [R]; have := min_le_right T₀ (min R₀.1 (-C - 1)); have := min_le_right R₀.1 (-C - 1); linarith
  intro t ht x hx r hrR
  have hrneg : r.1 < 0 := by dsimp [R] at hrR; have := min_le_right T₀ (min R₀.1 (-C - 1)); have := min_le_right R₀.1 (-C - 1); linarith
  let rr : NegativeReal := ⟨r.1, hrneg⟩
  have hrT : r.1 ≤ T₀ := hrR.trans (min_le_left _ _)
  have hrflank : r.1 ≤ R₀.1 := hrR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr : rr ∈ (fun q : NegativeReal => (q : ℝ)) ⁻¹' T := hT₀ r.1 hrT
  obtain ⟨hl, hext, hc, hs⟩ := hsub hrr
  have htC : |t| ≤ C := abs_le.mpr ht
  have hxC : |x| ≤ C := abs_le.mpr hx
  have hrt : r.1 < t := by
    have hR : R < -C := by dsimp [R]; have := min_le_right T₀ (min R₀.1 (-C - 1)); have := min_le_right R₀.1 (-C - 1); linarith
    linarith [ht.1]
  have heps : 0 < eps.1 := eps.2
  have hkmul : lam ≤ (mu : ℝ) := by have := hlam.2; linarith
  have hklow : (kappa : ℝ) ≤ lam := by have := hlam.1; linarith
  constructor <;> intro y hxy
  · -- Integrate the right comparison on the common closed cone.
    apply line_spatial_ratio_of_cone g f rr t x y ((lam - d) * |r.1|)
      ((lam + d) * |r.1|) lam gamma (gamma / 2) K (extendedBusemann p mu ((t,x),(t,y))) eps hrt hl
      (fun v => hext t v htC hrt) (hc t x htC hxC hrt)
    · intro z hz
      exact (hflank lam hlam t ht x hx r.1 hrflank z
        (line_spatial_closed_cone_subset lam d _ r.1 z hrneg hdstrict hz)).1 y hxy
    · exact (show -(|lam| + 1) * |y| - K ≤ -(|lam| + 1) * |y| - K₁ by dsimp [K]; linarith [le_max_left K₁ K₂]).trans (hK₁ t x y htC hxC (Or.inl ⟨hkmul, hxy⟩))
    · exact hs
  · -- Integrate the left comparison, retaining the same denominator and time.
    apply line_spatial_ratio_of_cone g f rr t x y ((lam - d) * |r.1|)
      ((lam + d) * |r.1|) lam gamma (gamma / 2) K (extendedBusemann p kappa ((t,x),(t,y))) eps hrt hl
      (fun v => hext t v htC hrt) (hc t x htC hxC hrt)
    · intro z hz
      exact (hflank lam hlam t ht x hx r.1 hrflank z
        (line_spatial_closed_cone_subset lam d _ r.1 z hrneg hdstrict hz)).2 y hxy
    · exact (show -(|lam| + 1) * |y| - K ≤ -(|lam| + 1) * |y| - K₂ by dsimp [K]; linarith [le_max_right K₁ K₂]).trans (hK₂ t x y htC hxC (Or.inr ⟨hklow, hxy⟩))
    · exact hs

end KPZErgodicity

end
