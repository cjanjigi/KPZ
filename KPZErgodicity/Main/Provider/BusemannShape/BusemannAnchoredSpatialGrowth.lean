module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Main.Provider.CocycleGrowth.ExtendedCocycleGrowth
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- The fixed-time spatial growth remains valid when anchored at the origin
(`bus:exp'`), using the extended growth theorem `bus:exp`. -/
theorem busemann_anchored_spatial_growth_provider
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
      ∀ (t lam : ℝ) (sig : BusemannSign),
        Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
          (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  -- Descend the fixed-time growth and equality on one common event.
  have hg := extended_cocycle_growth_provider ι P W hW hrecall Z hZ BM hBM _ hdense ν hces F hF
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hg.and heq)
  obtain ⟨E, hEm, hEone, hE⟩ := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  filter_upwards [hdesc, hEae] with ω hω hωE
  obtain ⟨c, hc, he⟩ := hω
  change F (ω, c) = B ω at he
  rw [he] at hc
  intro t lam sig
  have hfixed := (hc lam sig).2.2 t
  have hadd := (hE ω hωE).2.2.1 lam sig 0 0 t 0 t
  -- Add the finite increment from (0,0) to (t,0).
  let L := Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop
  have hinv : Tendsto (fun x : {x : ℝ // x ≠ 0} => |x.1|⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_comap
  have hconst : Tendsto (fun x : {x : ℝ // x ≠ 0} =>
      ENNReal.ofReal (|x.1|⁻¹ * |B ω lam sig ((0,0),(t,0))|)) L (𝓝 0) := by
    have h := hinv.mul_const |B ω lam sig ((0,0),(t,0))|
    simpa only [Function.comp_def, zero_mul, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hsum := hconst.add hfixed
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa only [zero_add] using hsum)
  · intro x; exact bot_le
  · intro x
    change ENNReal.ofReal (|x.1|⁻¹ * |B ω lam sig ((0,0),(t,x.1)) - lam * x.1|) ≤
      ENNReal.ofReal (|x.1|⁻¹ * |B ω lam sig ((0,0),(t,0))|) +
      ENNReal.ofReal (|x.1|⁻¹ * |B ω lam sig ((t,0),(t,x.1)) - lam * x.1|)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ha := hadd x.1
    have ht := abs_add_le (B ω lam sig ((0,0),(t,0)))
      (B ω lam sig ((t,0),(t,x.1)) - lam * x.1)
    have he' : B ω lam sig ((0,0),(t,x.1)) - lam * x.1 =
        B ω lam sig ((0,0),(t,0)) + (B ω lam sig ((t,0),(t,x.1)) - lam * x.1) := by linarith
    rw [he']
    nlinarith [mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg x.1))]

end KPZErgodicity
end
