module

public import PathLaws.BrownianBridgeGibbs.BridgeTubeSupport

/-! # Positive two-wall bridge acceptance

Corwin–Hammond Proposition 3.7 uses a tube about one curve and Wiener
support. Lean extends the argument to finite blocks using compact clearance,
a product of smaller tubes, and the separate bridge support result
`brownianBridgeLaw_ball_pos_interval`. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Compactness gives a common positive margin for the finitely many wall
and pairwise comparisons, so small perturbations of every row preserve them. -/
private theorem twoWall_clearance {a b : ℝ} (hab : a < b) {n : ℕ}
    (lo hi : C(Icc a b, ℝ)) (z : Fin n → C(Icc a b, ℝ))
    (hz : ((∀ i u, lo u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)) ∧
      ∀ i u, z i u < hi u) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i u, δ ≤ z i u - lo u) ∧
      (∀ i u, δ ≤ hi u - z i u) ∧
      ∀ u i j, i < j → δ ≤ z j u - z i u := by
  classical
  let I := Option (Fin n ⊕ Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2})
  let gap : I → C(Icc a b, ℝ)
    | none => ContinuousMap.const _ 1
    | some (.inl i) => z i - lo
    | some (.inr (.inl i)) => hi - z i
    | some (.inr (.inr ij)) => z ij.1.2 - z ij.1.1
  let value : I × Icc a b → ℝ := fun q => gap q.1 q.2
  have hc : IsCompact (range value) := by
    have he : range value = ⋃ i, range (gap i) := by
      ext r
      constructor
      · rintro ⟨⟨i, u⟩, rfl⟩
        exact mem_iUnion.mpr ⟨i, u, rfl⟩
      · intro hr
        obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hr
        exact ⟨(i, u), rfl⟩
    rw [he]
    exact isCompact_iUnion fun i => isCompact_range (gap i).continuous
  let δ := sInf (range value)
  have hle (q : I × Icc a b) : δ ≤ value q :=
    csInf_le hc.bddBelow ⟨q, rfl⟩
  have hp : 0 < δ := by
    have hne : Nonempty (I × Icc a b) := ⟨(none, ⟨a, le_rfl, hab.le⟩)⟩
    obtain ⟨⟨i, u⟩, hi'⟩ := hc.sInf_mem (range_nonempty value)
    change value (i, u) = δ at hi'
    rw [← hi']
    rcases i with _ | (i | (i | ij))
    · exact zero_lt_one
    · exact sub_pos.mpr (hz.1.1 i u)
    · exact sub_pos.mpr (hz.2 i u)
    · exact sub_pos.mpr (hz.1.2 u ij.2)
  refine ⟨δ, hp, ?_, ?_, ?_⟩
  · intro i u; exact hle (some (.inl i), u)
  · intro i u; exact hle (some (.inr (.inl i)), u)
  · intro u i j hij; exact hle (some (.inr (.inr ⟨(i,j), hij⟩)), u)

/-- A strictly ordered endpoint-compatible block between two continuous walls
has positive free bridge product mass on the exact strict event. Lean uses
`twoWall_clearance` to fit a product of uniform balls inside the event and
`brownianBridgeLaw_ball_pos_interval` to give each factor positive mass. -/
theorem twoWall_bridge_product_pos {a b : ℝ} (hab : a < b) {n : ℕ}
    (x y : Fin n → ℝ) (lo hi : C(Icc a b, ℝ))
    (z : Fin n → C(Icc a b, ℝ))
    (hx : ∀ i, z i ⟨a, le_rfl, hab.le⟩ = x i)
    (hy : ∀ i, z i ⟨b, hab.le, le_rfl⟩ = y i)
    (hz : ((∀ i u, lo u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)) ∧
      ∀ i u, z i u < hi u) :
    0 < (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw :
      Measure C(Icc a b, ℝ)))
      {X | ((∀ i u, lo u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)) ∧
        ∀ i u, X i u < hi u} := by
  classical
  obtain ⟨δ, hδ, hlo, hhi, hpair⟩ := twoWall_clearance hab lo hi z hz
  let r : ℝ := δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let μ (i : Fin n) : Measure C(Icc a b, ℝ) :=
    brownianBridgeLaw hab (x i) (y i) standardWienerPathLaw
  let S (i : Fin n) := Metric.ball (z i) r
  -- Compact clearance supplies a common tube; each coordinate tube has positive mass.
  have hs (i : Fin n) : 0 < μ i (S i) :=
    brownianBridgeLaw_ball_pos_interval hab (x i) (y i) (z i) (hx i) (hy i) hr
  have hp : 0 < (Measure.pi μ) (univ.pi S) := by
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (hs i).ne'
  refine hp.trans_le (measure_mono ?_)
  intro X hX
  have hc (i : Fin n) (u : Icc a b) : |X i u - z i u| < r := by
    have h : dist (X i) (z i) < r := hX i (mem_univ i)
    have := (ContinuousMap.dist_lt_iff hr).mp h u
    simpa only [Real.dist_eq] using this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i u
    have := abs_lt.mp (hc i u)
    have := hlo i u
    dsimp [r] at *
    linarith
  · intro u i j hij
    have hi' := abs_lt.mp (hc i u)
    have hj' := abs_lt.mp (hc j u)
    have hh := hpair u i j hij
    dsimp [r] at *
    linarith
  · intro i u
    have := abs_lt.mp (hc i u)
    have := hhi i u
    dsimp [r] at *
    linarith

end PathLaws.DL
