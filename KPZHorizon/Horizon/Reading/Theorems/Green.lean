module

public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Horizon.Reading.Equivalence.Green
public import KPZHorizon.Horizon.Reading.Equivalence.Signs

/-! # SHE Green functions and signed Busemann functions

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§3.1. The strict time order is s < t. A sign refers to the side of the slope limit.

| Source | Lean |
| --- | --- |
| Theorem 3.1(i) | she_green_shift_invariant |
| Theorem 3.1(ii) | she_green_reflection_invariant |
| Theorem 3.1(iii) | she_green_scaling_invariant |
| Theorem 3.1(iv) | exists_green_second_moment_bound |
| Theorem 3.2 | exists_she_busemann_process |
| Theorem 3.3 | she_invariant_law_unique |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Theorem 3.1(i). The law of Z is invariant under translation by the same space-time vector
at both endpoints. -/
theorem she_green_shift_invariant {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (u a : ℝ) :
    IdentDistrib (fun ω => Zₛ(M.Z ω, M.β))
      (fun ω => sheShiftedGreen (M.Z ω) M.β u a) M.P M.P :=
  Transfer.she_green_shift_invariant_reading M u a

/-- Theorem 3.1(ii). Reflecting both spatial coordinates preserves the continuous Green field
law. -/
theorem she_green_reflection_invariant {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) :
    IdentDistrib (fun ω => Zₛ(M.Z ω, M.β))
      (fun ω => sheReflectedGreen (M.Z ω) M.β) M.P M.P :=
  Transfer.she_green_reflection_invariant_reading M

/-- Theorem 3.1(iii). Dilating space by λ and time by λ² with inverse temperature β/√λ and
amplitude λ preserves the law of Z at β. -/
theorem she_green_scaling_invariant {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (lam : ℝ) (hlam : 0 < lam) :
    IdentDistrib (fun ω => Zₛ(M.Z ω, M.β))
      (fun ω => sheRescaledGreen (M.Z ω) M.β lam hlam) M.P M.P :=
  Transfer.she_green_scaling_invariant_reading M lam hlam

/-- Theorem 3.1(iv). For 0 < t − s ≤ T₀ the second moment of Z is bounded by the squared heat
kernel times a constant depending on β and T₀ (KH-E30). -/
theorem exists_green_second_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x t y : ℝ) (hst : s < t), t - s ≤ T₀ →
      Integrable (fun ω => Zₛ(M.Z ω, M.β) ⟨(s, x, t, y), hst⟩ ^ 2) M.P ∧
      (∫ ω, Zₛ(M.Z ω, M.β) ⟨(s, x, t, y), hst⟩ ^ 2 ∂M.P) ≤
        C * heat (t - s) (y - x) ^ 2 :=
  Transfer.she_green_second_moment_le_reading M T₀ hT₀

/-- Theorem 3.2. On the canonical noise space, one signed family satisfies the joint scaling law
and the eleven cocycle properties. Each fixed slope has its own full event. The common event
covers the point and static limits at all nonexceptional slopes. See KH-E3 and KH-E32 and
KH-E33. -/
theorem exists_she_busemann_process
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : SpaceTimeNoise HDual)
    (hW : IsSpaceTimeWhiteNoise P.1 W)
    (hrecall : IsCanonicalEvaluation ι W)
    (Z : NormalizedGreenField HDual)
    (hZ : IsNormalizedGreenField P.1 W Z)
    (β : PositiveTemperature) :
    ∃ Bβ : HDual → SignedCocycle,
      Measurable[completedSigma P.1, signedCocycleSigma] Bβ ∧
      (∃ F : C(↥strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
        Measurable[inferInstance, signedCocycleSigma] F ∧
        ∀ ω, Bβ ω = F (Zₛ(Z ω, β.1))) ∧
      (∀ T : ℝ, busemannPastSigma Bβ T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma Bβ T) (originalFutureNoise P.1 W T)
          (completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∃ E : Set HDual,
        MeasurableSet[completedSigma P.1] E ∧
        completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          Bβ ω lam .minus = Bβ ω lam .plus ∧
          IsShePointBusemannLimit (Zₛ(Z ω, β.1))
            (Bβ ω lam .plus) lam) ∧
      (∀ B : HDual → SignedCocycle,
        IsOriginalNoiseBusemann P.1 W Z B →
        SameLaw sheBusemannGreenSigma
          (fun ω => (Bβ ω, Zₛ(Z ω, β.1)))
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
          IsShePointBusemannLimit (Zₛ(Z ω, β.1))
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
          Integrable (sheBusemannRecoveryIntegrand (Zₛ(Z ω, β.1))
            (Bβ ω lam sig) s x r t y hrt) ∧
          Real.exp (Bβ ω lam sig ((s,x),(t,y))) = ∫ z,
            sheBusemannRecoveryIntegrand (Zₛ(Z ω, β.1))
              (Bβ ω lam sig) s x r t y hrt z) ∧
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            IsSheStaticBusemannLimit (Zₛ(Z ω, β.1))
              (Bβ ω lam .plus) f :=
  Transfer.exists_she_busemann_process_reading ι P W hW hrecall Z hZ β

/-- Theorem 3.3. For a pinned positive tuple independent of the common future noise, invariance
in the specified slope classes forces the joint exponential Busemann law. Slopes can repeat.
The SHE evolves the densities themselves (KH-E1 and KH-E34). -/
theorem she_invariant_law_unique {Ω : Type*} [MeasurableSpace Ω]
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
    (hrecall : IsCanonicalEvaluation ι W₀)
    (Z₀ : NormalizedGreenField HDual)
    (hZ₀ : IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ B : HDual → SignedCocycle,
        IsOriginalNoiseBusemann P.1 W₀ Z₀ B →
          SameLaw inferInstance
            G (fun ω => sheBusemannDensityTuple β lam (B ω))
            μ (completedMeasure P.1) :=
  Transfer.she_invariant_law_unique_reading μ W hW Z hZ β k hk lam g hg hclass hpin hindep hstat ι
  P W₀ hW₀ hrecall Z₀ hZ₀

end

end KPZHorizon.Horizon.Reading
