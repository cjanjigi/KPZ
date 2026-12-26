module

public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Horizon.Reading.Equivalence.Queues
public import KPZHorizon.Frozen.HorizonJumps.SheBusemannDenseJumps
public import KPZHorizon.Frozen.SHE.Busemann.ExistsSheBusemannProcess
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheInvariantLawUnique
public import KPZHorizon.Frozen.SHE.BusemannHorizon.SheBusemannHorizonLaw

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
Theorems 1.4, 3.2 and 3.3 and Corollary 4.3 use both sides of each slope.
Reindexing preserves the joint laws, events and path properties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-! ## Transport of the signed cocycle

The two copies of the sign type have different constructors. Reindexing by the bijection
preserves every continuous profile and reindexes the generators of the past σ-field.
-/

/-- Theorem 3.2. The signs are matched by the side from which the slope approaches. -/
def signs : BusemannSign ≃ KPZErgodicity.BusemannSign where
  toFun
    | .minus => .minus
    | .plus => .plus
  invFun
    | .minus => .minus
    | .plus => .plus
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

/-- Theorem 3.2. Read the two coordinates of a signed cocycle. -/
def readSigns (b : KPZErgodicity.SignedCocycle) : SignedCocycle :=
  fun l s => b l (signs s)

/-- Theorem 3.2. Supply the original indexing of a signed cocycle. -/
def giveSigns (b : SignedCocycle) : KPZErgodicity.SignedCocycle :=
  fun l s => b l (signs.symm s)

/-- Theorem 3.2. The signed evaluations generate the same σ-field after reindexing. -/
private theorem readSigns_measurable :
    Measurable[KPZErgodicity.signedCocycleSigma, signedCocycleSigma] readSigns := by
  rw [measurable_iff_comap_le]
  unfold signedCocycleSigma KPZErgodicity.signedCocycleSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_mono fun l => iSup_le fun s => le_iSup_of_le (signs s) le_rfl

/-- Theorem 3.2. The inverse reindexing is measurable on the same generators. -/
private theorem giveSigns_measurable :
    Measurable[signedCocycleSigma, KPZErgodicity.signedCocycleSigma] giveSigns := by
  rw [measurable_iff_comap_le]
  unfold signedCocycleSigma KPZErgodicity.signedCocycleSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_mono fun l => iSup_le fun s => le_iSup_of_le (signs.symm s) le_rfl

/-- Theorem 3.2. The entire past is indexed by the same two signs at each drift. -/
private theorem past_eq (B : HDual → KPZErgodicity.SignedCocycle) (T : ℝ) :
    busemannPastSigma (readSigns ∘ B) T = KPZErgodicity.busemannPastSigma B T := by
  unfold busemannPastSigma KPZErgodicity.busemannPastSigma
  apply iSup_congr
  intro l
  exact signs.iSup_comp (g := fun s => MeasurableSpace.comap
    (fun ω => KPZErgodicity.signedPastCocycle (B ω) l s T)
    (borel C(BusemannPastPoint T × BusemannPastPoint T, ℝ)))

/-- Theorem 3.2. Reconstruction and both one-sided limits survive the change of indices. -/
theorem original_noise_of_reading {P : Measure HDual} {W : SpaceTimeNoise HDual}
    {Z : NormalizedGreenField HDual} {B : HDual → SignedCocycle}
    (h : IsOriginalNoiseBusemann P W Z B) :
    KPZErgodicity.is_original_noise_busemann P W Z (giveSigns ∘ B) := by
  obtain ⟨h₁, h₂, ⟨F, hF, hread⟩, hlim⟩ := h
  refine ⟨giveSigns_measurable.comp h₁, giveSigns_measurable.comp h₂,
    ⟨giveSigns ∘ F, giveSigns_measurable.comp hF, fun ω => congrArg giveSigns (hread ω)⟩, ?_⟩
  filter_upwards [hlim] with ω hω
  refine ⟨hω.1, ?_⟩
  intro l s q
  cases s
  · exact hω.2 l .minus q
  · exact hω.2 l .plus q

/-- Theorem 3.2(iii). Reflection swaps the two sides in both indexings. -/
private theorem read_reflection (b : KPZErgodicity.SignedCocycle) :
    readSigns (KPZErgodicity.signedCocycleReflection b) =
      signedCocycleReflection (readSigns b) := by
  funext l s
  cases s <;> rfl

/-- Theorem 3.2. A measurable change of coordinates preserves a joint law. -/
private theorem law_comp {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {P : Measure Ω}
    {f g : Ω → α} {u : α → β} (h : SameLaw mα f g P P) (hu : Measurable[mα, mβ] u) :
    SameLaw mβ (u ∘ f) (u ∘ g) P P := h.comp hu

/-- Theorem 3.2. The joint law with the Green function uses a product σ-field. -/
private theorem joint_measurable :
    Measurable[KPZHorizon.sheBusemannGreenSigma, sheBusemannGreenSigma]
      (fun p => (readSigns p.1, p.2)) := by
  exact (readSigns_measurable.comp measurable_fst).prodMk measurable_snd

/-- Theorem 1.4. Reindex both one-sided profiles in the frozen law. -/
theorem she_busemann_dense_jumps_reading
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : ∀ (f : TestSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature) :
    ∀ B : HDual → SignedCocycle,
      IsOriginalNoiseBusemann P.1 W Z B →
        MeasurableSet[completedSigma P.1]
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) ∧
        completedMeasure P.1
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) = 1 := fun B hB =>
            KPZHorizon.she_busemann_dense_jumps ι P W hW hrecall Z hZ β
      (giveSigns ∘ B) (original_noise_of_reading hB)

/-- Theorem 3.2. A source path has the same asymptotic direction on the negative half-line. -/
private theorem point_limit_eq :
    IsShePointBusemannLimit = KPZHorizon.is_she_point_busemann_limit := by
  funext G b lam
  -- The direction filter sees only negative times. The compact endpoint test is identical.
  have hdir (z : ℝ → ℝ) :
      Tendsto (fun r : NegativeReal => z r / |(r : ℝ)|) negativeInfinity (𝓝 lam) =
        Tendsto (fun r : ℝ => z r / |r|) atBot (𝓝 lam) := by
    exact propext (show Tendsto ((fun r : ℝ => z r / |r|) ∘ (Subtype.val : NegativeReal → ℝ))
      negativeInfinity (𝓝 lam) ↔ _ by rw [← tendsto_map'_iff, negativeInfinity_map_eq])
  simp only [IsShePointBusemannLimit, hdir]
  rfl

/-- Theorem 3.2. Reindex both one-sided profiles in the frozen law. -/
theorem exists_she_busemann_process_reading
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : ∀ (f : TestSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature) :
    ∃ Bβ : HDual → SignedCocycle,
      Measurable[completedSigma P.1, signedCocycleSigma] Bβ ∧
      (∃ F : C(↥strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
        Measurable[inferInstance, signedCocycleSigma] F ∧
        ∀ ω, Bβ ω = F (sheGreen (Z ω) β.1)) ∧
      (∀ T : ℝ, busemannPastSigma Bβ T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma Bβ T) (originalFutureNoise P.1 W T)
          (completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∃ E : Set HDual,
        MeasurableSet[completedSigma P.1] E ∧
        completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          Bβ ω lam .minus = Bβ ω lam .plus ∧
          IsShePointBusemannLimit (sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
      (∀ B : HDual → SignedCocycle,
        IsOriginalNoiseBusemann P.1 W Z B →
        SameLaw sheBusemannGreenSigma
          (fun ω => (Bβ ω, sheGreen (Z ω) β.1))
          (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
          (completedMeasure P.1) (completedMeasure P.1)) ∧
      (∀ t lam : ℝ,
        IsDriftedBrownianMotion (mΩ := completedSigma P.1)
          (fun ω => sheBusemannSpatialProfile (Bβ ω) t lam)
          (completedMeasure P.1) (β.1 ^ 2) lam) ∧
      (∀ r z : ℝ,
        SameLaw signedCocycleSigma Bβ (fun ω => signedCocycleShift r z (Bβ ω))
          (completedMeasure P.1) (completedMeasure P.1)) ∧
      (SameLaw signedCocycleSigma Bβ (fun ω => signedCocycleReflection (Bβ ω))
        (completedMeasure P.1) (completedMeasure P.1)) ∧
      (∀ lam : ℝ,
        MeasurableSet[completedSigma P.1]
          (exceptionalSlopeEvent Bβ lam) ∧
        completedMeasure P.1 (exceptionalSlopeEvent Bβ lam) = 0) ∧
      ((∀ᵐ ω ∂completedMeasure P.1, ω ∈ exceptionalEmptyEvent Bβ) ∨
        (∀ᵐ ω ∂completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent Bβ)) ∧
      ∃ E : Set HDual,
        MeasurableSet[completedSigma P.1] E ∧
        completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        (∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          IsShePointBusemannLimit (sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Bβ ω lam sig q)) ∧
        ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
          Bβ ω alpha .minus ((t,x),(t,y)) ≤ Bβ ω alpha .plus ((t,x),(t,y)) ∧
          Bβ ω alpha .plus ((t,x),(t,y)) < Bβ ω lam .minus ((t,x),(t,y)) ∧
          Bβ ω lam .minus ((t,x),(t,y)) ≤ Bβ ω lam .plus ((t,x),(t,y))) ∧
         (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (Bβ ω) →
          Bβ ω lam .minus ((t,x),(t,y)) < Bβ ω lam .plus ((t,x),(t,y))) ∧
         ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (Bβ ω) = exceptionalEdgeSlopes (Bβ ω) a) ∧
        (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
          Bβ ω lam sig ((r,x),(s,y)) + Bβ ω lam sig ((s,y),(t,z)) =
            Bβ ω lam sig ((r,x),(t,z))) ∧
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (Bβ ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (Bβ ω lam .plus ((s,x),(t,y))))) ∧
        (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          Integrable (sheBusemannRecoveryIntegrand (sheGreen (Z ω) β.1)
            (Bβ ω lam sig) s x r t y hrt) ∧
          Real.exp (Bβ ω lam sig ((s,x),(t,y))) = ∫ z,
            sheBusemannRecoveryIntegrand (sheGreen (Z ω) β.1)
              (Bβ ω lam sig) s x r t y hrt z) ∧
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            IsSheStaticBusemannLimit (sheGreen (Z ω) β.1)
              (Bβ ω lam .plus) f := by
  -- Restrict the two point-source direction tests to the negative half-line.
  simp only [point_limit_eq]
  -- The same continuous functions appear at the corresponding one-sided indices.
  obtain ⟨B, hm, ⟨F, hf, hr⟩, hp, hd, hj, hb, hs, hrfl, hn, hcases, E, he, hfull, hall⟩ :=
    KPZHorizon.exists_she_busemann_process ι P W hW hrecall Z hZ β
  refine ⟨readSigns ∘ B, readSigns_measurable.comp hm,
    ⟨readSigns ∘ F, readSigns_measurable.comp hf, fun ω => congrArg readSigns (hr ω)⟩,
    ?_, hd, ?_, hb, ?_, ?_, hn, hcases, E, he, hfull, ?_⟩
  · -- Equality of the past σ-fields preserves both filtration statements.
    intro T
    rw [past_eq]
    exact hp T
  · -- Push forward the joint law, using the inverse indexing at unit temperature.
    intro C hC
    have law := law_comp (hj (giveSigns ∘ C) (original_noise_of_reading hC)) joint_measurable
    have hinv : ∀ b : SignedCocycle, readSigns (giveSigns b) = b := by
      intro b
      funext l s
      exact congrArg (b l) (signs.symm_apply_apply s)
    have hscale : ∀ b : SignedCocycle,
        readSigns (KPZHorizon.sheScaledBusemann β (giveSigns b)) = sheScaledBusemann β b := by
      intro b
      change sheScaledBusemann β (readSigns (giveSigns b)) = _
      rw [hinv]
    simp only [Function.comp_def, hscale] at law
    exact law
  · -- Spatial and temporal translations preserve the signs.
    exact fun r z => law_comp (hs r z) readSigns_measurable
  · -- Reflection exchanges the signs.
    have law := law_comp hrfl readSigns_measurable
    simp only [Function.comp_def, read_reflection] at law
    exact law
  · -- Keep the single full event for the entire list of path properties.
    intro ω hω
    obtain ⟨hpnt, hc, ho, ha, hl, hi, hstat⟩ := hall ω hω
    exact ⟨hpnt, fun l s => hc l (signs s), ho,
      fun r x t y u z l s => ha r x t y u z l (signs s),
      fun t x u y l s => hl t x u y l (signs s),
      fun t r u x y l s => hi t r u x y l (signs s), hstat⟩

/-- Theorem 3.3. Reindex both one-sided profiles in the frozen law. -/
theorem she_invariant_law_unique_reading {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : SpaceTimeNoise Ω) (hW : IsSpaceTimeWhiteNoise μ W)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField μ W Z)
    (β : PositiveTemperature)
    (k : ℕ) (hk : 0 < k) (lam : Fin k → ℝ)
    (g : Ω → Fin k → ℝ → PositiveReal)
    (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k, g ω i ∈ sheStaticInitialDataClass (lam i))
    (hpin : ∀ᵐ ω ∂μ, ∀ i : Fin k, (g ω i 0 : ℝ) = 1)
    (hindep : Indep
      (MeasurableSpace.comap (fun ω x i => (g ω i x : ℝ)) (sheTupleFunctionSigma k))
      (noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ)
    (hstat : IsSheTupleInvariantLaw μ Z β g)
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W₀ : SpaceTimeNoise HDual)
    (hW₀ : IsSpaceTimeWhiteNoise P.1 W₀)
    (hrecall : ∀ (f : TestSpace) (ω : HDual),
      W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : NormalizedGreenField HDual)
    (hZ₀ : IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ B : HDual → SignedCocycle,
        IsOriginalNoiseBusemann P.1 W₀ Z₀ B →
          SameLaw inferInstance
            G (fun ω => sheBusemannDensityTuple β lam (B ω))
            μ (completedMeasure P.1) := by
  -- The continuous realization is common to all representatives.
  obtain ⟨G, hm, hG, hlaw⟩ := KPZHorizon.she_invariant_law_unique μ W hW Z hZ β k hk lam
    g hg hclass hpin hindep hstat ι P W₀ hW₀ hrecall Z₀ hZ₀
  exact ⟨G, hm, hG, fun B hB => hlaw (giveSigns ∘ B) (original_noise_of_reading hB)⟩

/-- Corollary 4.3. Reindex both one-sided profiles in the frozen law. -/
theorem she_busemann_horizon_law_reading
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : ∀ (f : TestSpace) (ω : HDual),
      W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    ∀ B : HDual → SignedCocycle,
      IsOriginalNoiseBusemann P.1 W Z B →
        ∃ U : HDual → HorizonPath,
          Measurable[completedSigma P.1] U ∧
          (∀ᵐ ω ∂completedMeasure P.1,
            (U ω).1 = sheBusemannHorizonProfiles β (B ω)) ∧
          SameLaw inferInstance
            U (horizonHeightScaledPath β) (completedMeasure P.1) μ := fun B hB =>
    KPZHorizon.she_busemann_horizon_law ι P W hW hrecall Z hZ β μ (law_eq β μ ▸ hμ)
      (giveSigns ∘ B) (original_noise_of_reading hB)

end

end KPZHorizon.Horizon.Reading.Transfer
