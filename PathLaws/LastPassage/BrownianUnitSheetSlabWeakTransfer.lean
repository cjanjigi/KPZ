module

public import PathLaws.LastPassage.BrownianUnitSheetSlabCorrection
public import PathLaws.LastPassage.BrownianContinuumFixedSlabLimit

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL

/-- The DOV (1.1) preliminary field with the exact E:last-pass unit-slab
coordinate, amplitude and centering corrections. -/
noncomputable def brownianUnitSlabField {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ) (ω : Ω) : C(ℝ × ℝ, ℝ) :=
  if n = 0 then 0 else
    ⟨fun p =>
      let q : ℝ := (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3)
      ((n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) *
        preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω) (q * p.1, q * p.2) +
      2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) *
        (1 + (p.2 - p.1) * (n : ℝ) ^ (-(1 : ℝ) / 3)), by
      fun_prop⟩

/-- The transformed preliminary field agrees with the literal guarded unit
readout, by `brownian_unit_slab_preliminary_sheet` and
`brownian_unit_slab_centering_correction_identity` (DOV (1.1), E:last-pass). -/
theorem brownianUnitSlabField_readout {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (ho : 0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianUnitSlabField B n ω (x, y) = brownianPublicContinuumReadout B n x y 0 1
      (by exact_mod_cast hn) (by norm_num)
      (by simp only [one_mul, zero_mul, Int.floor_natCast, Int.floor_zero]; omega) ho ω := by
  have h := brownian_unit_slab_preliminary_sheet B ω n hn x y ho
  have hc := brownian_unit_slab_centering_correction_identity n hn x y
  simp only [brownianUnitSlabField, ite_eq_right (by omega : n ≠ 0), ContinuousMap.coe_mk,
    PNat.mk_coe, Nat.cast_add, Nat.cast_one, rescaledMelonScale] at h ⊢
  rw [h]
  rw [← hc]
  ring


private noncomputable def slabTransform
    (z : C(ℝ × ℝ, ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => z.2.1.2 * z.1 (z.2.1.1 * p.1, z.2.1.1 * p.2) +
    z.2.2.1 + z.2.2.2 * (p.2 - p.1), by fun_prop⟩

-- Evaluation is jointly continuous, and the exponential law gives compact-open continuity.
private theorem continuous_slabTransform : Continuous slabTransform := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  dsimp [slabTransform, Function.uncurry]
  fun_prop

private noncomputable def slabParameters (n : ℕ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let c := 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
    (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))
  (((((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3),
    (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)),
    (c, c * (n : ℝ) ^ (-(1 : ℝ) / 3)))

-- The correction at the origin supplies the constant coefficient; the slope
-- is that coefficient times the vanishing negative power.
private theorem slabParameters_tendsto : Tendsto slabParameters atTop (𝓝 ((1, 1), (0, 0))) := by
  have hc : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := brownian_unit_slab_centering_correction_uniform_tendsto {(0, 0)}
      (isCompact_singleton) ε hε
    filter_upwards [h] with n hn
    have hh := hn (0, 0) (by simp)
    simpa [Real.dist_eq] using hh
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) using 1
    funext n
    congr 1
    norm_num
  have hs := brownian_unit_slab_scale_factors_tendsto
  change Tendsto (fun n : ℕ => (((((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3), (n : ℝ) ^ ((1 : ℝ) / 6) / ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)), (2 * (n : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)), (2 * (n : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))) * (n : ℝ) ^ (-(1 : ℝ) / 3)))) atTop _
  simpa only [nhds_prod_eq, zero_mul] using (hs.1.prodMk hs.2).prodMk (hc.prodMk (hc.mul hp))


/-- If the actual DOV (1.1) preliminary fields converge, their exact
E:last-pass unit-slab extensions converge to the same field; the extensions
also agree with every guarded unit readout. This uses
`brownian_fixed_slab_pair_deterministic` and `brownianUnitSlabField_readout`. -/
theorem brownianUnitSlabField_weak_transfer
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (B : ℤ → Ω → C(ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (h : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => μ) ν) :
    TendstoInDistribution (brownianUnitSlabField B) atTop V (fun _ => μ) ν ∧
    ∀ (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
      (ho : 0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω),
      brownianUnitSlabField B n ω (x, y) = brownianPublicContinuumReadout B n x y 0 1
        (by exact_mod_cast hn) (by norm_num)
        (by simp only [one_mul, zero_mul, Int.floor_natCast, Int.floor_zero]; omega) ho ω := by
  constructor
  · -- Pair the preliminary fields with the deterministic parameter sequence.
    have hp := brownian_fixed_slab_pair_deterministic μ ν _ V slabParameters ((1, 1), (0, 0)) h slabParameters_tendsto
    have ht := hp.continuous_comp (g := slabTransform) continuous_slabTransform
    -- Identify the continuous image with the extension and the limit with V.
    apply TendstoInDistribution.congr ?_ ?_ ht
    · intro n
      apply Filter.Eventually.of_forall
      intro ω
      ext p
      by_cases hn : n = 0
      · subst n
        simp [slabTransform, slabParameters, brownianUnitSlabField]
      · simp only [Function.comp_apply, slabTransform, slabParameters, brownianUnitSlabField, ite_eq_right hn,
          ContinuousMap.coe_mk]
        ring
    · apply Filter.Eventually.of_forall
      intro ω
      ext p
      simp [slabTransform]
  · exact brownianUnitSlabField_readout B

end PathLaws.DL
