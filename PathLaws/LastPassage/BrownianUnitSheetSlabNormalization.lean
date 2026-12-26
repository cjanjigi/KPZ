module

public import PathLaws.LastPassage.PreliminaryAirySheetField
public import PathLaws.LastPassage.BrownianPublicContinuumFloor

@[expose] public section

namespace PathLaws.DL

/-- The actual floor labels in DOV `E:last-pass` on the unit slab are `0` and `-n`;
their inclusive row count is the `n + 1` used by `preliminaryAirySheet_apply`. -/
theorem brownian_unit_slab_floor_labels (n : ℕ) :
    (-⌊(0 : ℝ) * (n : ℝ)⌋ : ℤ) = 0 ∧
    (-⌊(1 : ℝ) * (n : ℝ)⌋ : ℤ) = -(n : ℤ) ∧
    ((-⌊(0 : ℝ) * (n : ℝ)⌋ - -⌊(1 : ℝ) * (n : ℝ)⌋ : ℤ).toNat + 1) = n + 1 := by
  simp only [zero_mul, one_mul, Int.floor_zero, Int.floor_natCast, neg_zero, zero_sub,
    neg_neg, Int.toNat_natCast, and_self]

/-- The spatial scales in DOV (1.1) and `E:last-pass` give the same physical
endpoint after multiplying the preliminary coordinate by `(N / n) ^ (1 / 3)`. -/
theorem brownian_unit_slab_coordinate_scale (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3) *
      ((n : ℝ) + 1) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < (n : ℝ) + 1 := by positivity
  rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
    Real.div_rpow hN.le hn0.le, Real.rpow_neg hN.le, Real.rpow_neg hn0.le]
  have hpow : ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN _)
  field_simp

/-- DOV `E:last-pass`: physical endpoint order holds eventually, uniformly on
compact spatial sets, by `rescaledMelonTime_guard_on_compact`. -/
theorem brownian_unit_slab_guard_on_compact (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ K,
      0 + 2 * p.1 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * p.2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hc : IsCompact ((fun p : ℝ × ℝ => p.2 - p.1) '' K) :=
    hK.image (continuous_snd.sub continuous_fst)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (rescaledMelonTime_guard_on_compact _ hc)
  apply Filter.eventually_atTop.mpr
  refine ⟨M + 1, ?_⟩
  intro n hn p hp
  have hm : M ≤ n - 1 := by omega
  have h := hM (n - 1) hm (p.2 - p.1) ⟨p, hp, rfl⟩
  have he : n - 1 + 1 = n := by omega
  simp only [rescaledMelonTime, he] at h
  have h' : 0 ≤ 1 + 2 * (p.2 - p.1) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    convert h using 1; norm_num
  nlinarith only [h']

/-- DOV (1.1), `E:Sn`, and `E:last-pass`: the unit-slab readout is the
preliminary sheet at the matched coordinates, with both centering corrections
retained. -/
theorem brownian_unit_slab_preliminary_sheet {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (ho : 0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)) :
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let q : ℝ := (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3)
    brownianPublicContinuumReadout B (n : ℝ) x y 0 1
      (by exact_mod_cast hn) (by norm_num)
      (by simp only [zero_mul, one_mul, Int.floor_zero, Int.floor_natCast, neg_zero]; omega)
      ho ω =
    ((n : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((1 : ℝ) / 6)) *
      preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω) (q * x, q * y) +
      (n : ℝ) ^ ((1 : ℝ) / 6) *
        (2 * Real.sqrt (N : ℝ) + 2 * (q * y - q * x) * rescaledMelonScale N -
          Real.sqrt (n : ℝ) * ((1 - 0) +
            ((1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)) -
              (0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3))))) := by
  intro N q
  -- Match the two spatial clocks using the positive-scale power identity.
  have hs := brownian_unit_slab_coordinate_scale n hn
  have ha : airySheetPhysicalStart N (q * x) = 0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    dsimp [airySheetPhysicalStart, N, q]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← hs]
    ring
  have hb : rescaledMelonTime N (q * y) = 1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    dsimp [rescaledMelonTime, N, q]
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
    rw [← hs]
    ring
  have horder : airySheetPhysicalStart N (q * x) ≤ rescaledMelonTime N (q * y) := by
    rw [ha, hb]
    exact ho
  -- Read the preliminary sheet at these ordered endpoints.
  have hsht := preliminaryAirySheet_apply (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
    (q * x) (q * y) horder
  dsimp only at hsht
  have hi : (⟨(airySheetPhysicalStart N (q * x), rescaledMelonTime N (q * y)), horder⟩ : TimeInterval) =
      ⟨(0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3),
        1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩ := by
    apply Subtype.ext
    exact Prod.ext ha hb
  rw [hi] at hsht
  rw [hsht]
  -- The two floor labels reduce the public row array to the same `Fin (n + 1)` array.
  unfold brownianPublicContinuumReadout
  dsimp only
  rw [show (-⌊(0 : ℝ) * (n : ℝ)⌋ - -⌊1 * (n : ℝ)⌋ : ℤ) = (n : ℤ) by simp]
  simp only [zero_mul, Int.floor_zero, neg_zero, zero_sub, Int.toNat_natCast]
  change (n : ℝ) ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
        ⟨(0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3),
          1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩ -
        Real.sqrt (n : ℝ) * ((1 - 0) +
          ((1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)) -
            (0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3))))) = _
  have hp : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by
    apply ne_of_gt
    apply Real.rpow_pos_of_pos
    dsimp [N]
    positivity
  change _ = (n : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((1 : ℝ) / 6) *
    ((N : ℝ) ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
        ⟨(0 + 2 * x * (n : ℝ) ^ (-(1 : ℝ) / 3),
          1 + 2 * y * (n : ℝ) ^ (-(1 : ℝ) / 3)), ho⟩ -
        2 * Real.sqrt (N : ℝ) - 2 * (q * y - q * x) * (N : ℝ) ^ ((1 : ℝ) / 6))) + _
  -- Cancel the positive amplitude and retain the two centering terms.
  unfold rescaledMelonScale
  field_simp; ring

/-- The exact DOV (1.1) and `E:last-pass` comparison holds simultaneously
on each compact spatial set eventually, by `brownian_unit_slab_guard_on_compact`
and `brownian_unit_slab_preliminary_sheet`. -/
theorem brownian_unit_slab_preliminary_sheet_on_compact {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ hn : 1 ≤ n, ∀ p ∈ K,
      ∃ ho : 0 + 2 * p.1 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        1 + 2 * p.2 * (n : ℝ) ^ (-(1 : ℝ) / 3),
      ∀ ω : Ω,
        let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
        let q : ℝ := (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3)
        brownianPublicContinuumReadout B (n : ℝ) p.1 p.2 0 1
          (by exact_mod_cast hn) (by norm_num)
          (by simp only [zero_mul, one_mul, Int.floor_zero, Int.floor_natCast, neg_zero]; omega)
          ho ω =
        ((n : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((1 : ℝ) / 6)) *
          preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
            (q * p.1, q * p.2) +
        (n : ℝ) ^ ((1 : ℝ) / 6) *
          (2 * Real.sqrt (N : ℝ) + 2 * (q * p.2 - q * p.1) * rescaledMelonScale N -
            Real.sqrt (n : ℝ) * ((1 - 0) +
              ((1 + 2 * p.2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) -
                (0 + 2 * p.1 * (n : ℝ) ^ (-(1 : ℝ) / 3))))) := by
  filter_upwards [brownian_unit_slab_guard_on_compact K hK,
    Filter.eventually_ge_atTop 1] with n hg hn
  refine ⟨hn, fun p hp => ⟨hg p hp, fun ω => ?_⟩⟩
  exact brownian_unit_slab_preliminary_sheet B ω n hn p.1 p.2 (hg p hp)

end PathLaws.DL
