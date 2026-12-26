module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- The dense coordinates and point limits yield reconstruction, as in `Bproc2`,
`eq:buslimhat` and `cor:what->w`. -/
theorem reconstructs_of_point_limits_provider {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set ℝ} (hc : D.Countable) (hd : Dense D)
    (Z : GreensCDRP.NormalizedGreenField Ω) (F : Ω → SignedCocycle)
    (c : Ω → DenseSlopeIndex D → ContinuousCocycle)
    (hs : ∀ᵐ p ∂P, ∀ lam sig q, dense_signed_limit D (c p) lam sig q (F p lam sig q))
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂P,
      F p a.1 .minus = c p a ∧ F p a.1 .plus = c p a)
    (hp : ∀ᵐ p ∂P, ∀ a ∉ extendedExceptionalSlopes (F p),
      ∃ ha : a ∈ equalSignDomain (F p), is_point_busemann_limit (Z p) (F p) ⟨a, ha⟩) :
    Reconstructs D P Z F := by
  classical
  let : Countable D := hc.to_subtype
  have hag' : ∀ᵐ p ∂P, ∀ a : DenseSlopeIndex D,
      F p a.1 .minus = c p a ∧ F p a.1 .plus = c p a := ae_all_iff.mpr hag
  refine ⟨hd.nonempty, hc, hd, ?_⟩
  filter_upwards [hs, hag', hp] with p hside hagree hpoint
  -- The agreements exclude each dense slope from the exceptional set.
  have hcoord : (fun a : D => F p a.1 .minus) = c p := by
    funext a
    exact (hagree a).1
  constructor
  · intro a
    have heq : F p a.1 .minus = F p a.1 .plus :=
      (hagree a).1.trans (hagree a).2.symm
    have hn : a.1 ∉ extendedExceptionalSlopes (F p) := by
      intro hex
      obtain ⟨s, x, t, y, hne⟩ := hex
      exact hne (congrArg (fun b : ContinuousCocycle => b ((s,x),(t,y))) heq)
    obtain ⟨ha, hlim⟩ := hpoint a.1 hn
    exact dense_green_ratio_limit_of_uniform_point_source_v2 (Z p) (F p) a.1 ha hlim
  · -- Retain the same event for all signed side limits.
    rw [hcoord]
    exact hside

end KPZErgodicity.RealizationTransfer.Proofs
end
