module

public import KPZErgodicity.Main.GreenReconstruction.ExtendedBusemannPullback
public import KPZErgodicity.Main.Provider.BusemannDense.R3.OriginalNoiseBusemannAeUniqueV2
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The point-source limit gives the ray limit in `eq:buslimhat`. -/
theorem dense_green_ratio_limit_of_uniform_point_source_v2
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ)
    (hlam : (lam : ℝ) ∈ equalSignDomain b)
    (h : ∀ C eps : ℝ, 0 < C → 0 < eps →
      ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
        ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + (lam : ℝ)| < delta →
          ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
            is_point_source_ratio z r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
            |ratio - Real.exp (unsignedBusemann b ⟨(lam : ℝ), hlam⟩ q)| < eps) :
    is_dense_green_ratio_limit_v2 z lam (b (lam : ℝ) .minus) := by
  classical
  intro q
  let Q := rationalCocycleEndpoint q
  let C : ℝ := |Q.1.1| + |Q.1.2| + |Q.2.1| + |Q.2.2| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ : Q ∈ ratioEndpointBox C := by
    dsimp [ratioEndpointBox, C]
    have := abs_nonneg Q.1.1
    have := abs_nonneg Q.1.2
    have := abs_nonneg Q.2.1
    have := abs_nonneg Q.2.2
    constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))
  -- The selected ray eventually lies in every source region and has zero slope error.
  have happrox : ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop,
      ∃ v : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
        ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 v ∧
        |v - Real.exp (unsignedBusemann b ⟨(lam : ℝ), hlam⟩ Q)| < eps := by
    intro eps heps
    obtain ⟨R, δ, hR, hδ, hbound⟩ := h C eps hC heps
    obtain ⟨N, hN⟩ := exists_nat_gt (-R)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hr : -((n : ℝ) + 1) ≤ R := by linarith
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hs : ((lam : ℝ) * ((n : ℝ) + 1)) / (-((n : ℝ) + 1)) + (lam : ℝ) = 0 := by
      field_simp [hne]
      ring
    apply hbound _ hr _
    · rw [hs, abs_zero]; exact hδ
    · exact hQ
  -- Choose a literal ratio eventually, and compare it with each epsilon witness.
  have hex := happrox 1 zero_lt_one
  let v : ℕ → ℝ := fun n => if hn : ∃ x : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 x then Classical.choose hn else 0
  have hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 (v n) := by
    filter_upwards [hex] with n hn
    have he : ∃ x : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 x := ⟨hn.choose, hn.choose_spec.1⟩
    dsimp only [v]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  refine ⟨v, hv, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  apply eventually_atTop.mp
  filter_upwards [hv, happrox eps heps] with n hn hε
  obtain ⟨w, hw, hwε⟩ := hε
  obtain ⟨_, _, _, hv_eq⟩ := hn
  obtain ⟨_, _, _, hw_eq⟩ := hw
  have hvw : v n = w := hv_eq.trans hw_eq.symm
  simpa only [Real.dist_eq, hvw, unsignedBusemann, Q] using hwε


/-- The identification of extended and original fields in `cor:what->w`. -/
theorem extended_busemann_eq_original_ae_v2_provider
    (D : Set ℝ) (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann_v2 D P W Z B)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (HermiteSobolev.completedSigma P)
      extendedBase (extendedProbability ν) (HermiteSobolev.completedMeasure P))
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) := by
  -- Pull the original reconstruction event back and intersect the countable coordinates.
  let : Countable D := hB.2.1
  have hborig := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
    exact hbase.quasiMeasurePreserving.ae hB.2.2.2.2.2.2
  have hag' : ∀ᵐ p ∂extendedProbability ν, ∀ a : DenseSlopeIndex D,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a :=
    ae_all_iff.mpr hag
  obtain ⟨E, hE, hEone, hpt⟩ := hpoint
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : IsProbabilityMeasure (extendedProbability ν) :=
      ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
    exact (mem_ae_iff_prob_eq_one hE).2 hEone
  filter_upwards [hborig, hF, hag', hEae] with p hp hf ha hpE
  -- Coordinate agreement gives equal signs, so the point certificate applies at each slope.
  have hrat (a : D) : F p a.1 .minus = B p.1 a.1 .minus := by
    have hs : F p a.1 .minus = F p a.1 .plus := (ha a).1.trans (ha a).2.symm
    have hn : a.1 ∉ extendedExceptionalSlopes (F p) := by
      intro hex
      obtain ⟨s, x, t, y, hne⟩ := hex
      exact hne (congrArg (fun c : ContinuousCocycle => c ((s,x),(t,y))) hs)
    obtain ⟨hsgn, h⟩ := hpt p hpE a.1 hn
    exact dense_green_ratio_limit_unique_v2
      (dense_green_ratio_limit_of_uniform_point_source_v2 (Z p.1) (F p) a.1 hsgn h) (hp.1 a)
  -- The common dense coordinates have the same signed one-sided limits.
  have heval : extendedBusemann p = (fun a : D => B p.1 a.1 .minus) := by
    funext a
    exact (ha a).1.symm.trans (hrat a)
  funext lam sig
  apply ContinuousMap.ext
  intro q
  have h₁ := hf lam sig q
  rw [heval] at h₁
  exact dense_signed_limit_unique_v2 hB.2.2.1 h₁ (hp.2 lam sig q)

end KPZErgodicity
end
