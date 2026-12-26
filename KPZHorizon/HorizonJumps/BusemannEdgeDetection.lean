module

public import KPZHorizon.Provider.HorizonJumps.MemHorizonEdgeJumpSetIff
public import KPZErgodicity.Main.Provider.StrictEdges.BusemannStrictEdges
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

open MeasureTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- The signed profile formulas and `busemann_strict_edges_provider` identify
nondegenerate edge jumps in H `itm:SHEBusemont`, `itm:SHEBusemontlim`, and KH-E5. -/
theorem busemann_horizon_edge_jump_sets
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (β : PositiveTemperature)
    (V : HermiteSobolev.HDual → HorizonPath)
    (hV : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
      (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
      horizonLeftProfile (V ω) l x =
        B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ x y : ℝ, x ≠ y →
      PathLaws.Monotone.jumpSet (horizonEdgePath (V ω) x y) =
        (fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨E, hEm, hE, hstrict⟩ :=
    busemann_strict_edges_provider ι P W hW hrecall Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  filter_upwards [hV, hEae, original_noise_busemann_additivity P.1 W Z B hB] with ω hv he ha
  intro x y hxy
  ext l
  rw [mem_horizon_edge_jumpSet_iff_provider]
  have hb : β.1 ≠ 0 := ne_of_gt β.2
  have hscale : β.1 ^ 2 * x ≠ β.1 ^ 2 * y := by
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) |>.mt hxy
  -- Additivity turns both profile increments into the corresponding cocycle edges.
  have hedge (sig : BusemannSign) :
      B ω (l / β.1) sig ((0, 0), (0, β.1 ^ 2 * y)) / β.1 -
        B ω (l / β.1) sig ((0, 0), (0, β.1 ^ 2 * x)) / β.1 =
      B ω (l / β.1) sig ((0, β.1 ^ 2 * x), (0, β.1 ^ 2 * y)) / β.1 := by
    have h := ha (l / β.1) sig 0 0 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * y)
    rw [← sub_div]
    congr 1
    linarith
  rw [(hv l y).2, (hv l x).2, (hv l y).1, (hv l x).1, hedge, hedge]
  have hdivide : ∀ a b : ℝ, a / β.1 ≠ b / β.1 ↔ a ≠ b := by
    intro a b
    exact not_congr (div_left_inj' hb)
  rw [hdivide]
  constructor
  · -- A signed disagreement on this edge witnesses exceptionality.
    intro h
    refine ⟨l / β.1, ⟨0, β.1 ^ 2 * x, 0, β.1 ^ 2 * y, h⟩, ?_⟩
    exact mul_div_cancel₀ l hb
  · -- Strict detection applies simultaneously to every nonzero edge.
    rintro ⟨d, hd, rfl⟩
    simpa only [mul_div_cancel_left₀ _ hb] using
      (hstrict ω he).1 d hd 0 (β.1 ^ 2 * x) (β.1 ^ 2 * y) hscale

end KPZHorizon
