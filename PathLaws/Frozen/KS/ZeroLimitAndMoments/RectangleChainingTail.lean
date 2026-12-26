-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSideLengthSide
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingIncrementPremise
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingExponent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.RectangleChainingSup
import PathLaws.Provider.KS.ZeroLimitAndMoments.RectangleChainingTail

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Arbitrary-rectangle `lem:chaining` (Lemma A.1), S lines 2574–2598, citing
Dauvergne–Virág Lemma 3.3, with the KS-E51 correction approved on 2026-12-22.
Start with coordinate meshes of scale at most rᵢ. The factor ∏ (1 + bᵢ / rᵢ)
bounds the initial covering count up to a dimension-only constant.
Sum the tails of dyadic edges at the normalized scale thresholds and telescope
along coordinate paths on the good event. Exhaust nonclosed sides by closed
subintervals and use continuity to recover the full supremum.
The sealed unit-square result `PathLaws.unitSquareChaining_tail` serves the paper's
unit-square application. -/
theorem rectangleChaining_tail {d : ℕ} (hd : 0 < d)
    (α β : Fin d → ℝ) (hα : ∀ i, α i ∈ Ioo (0 : ℝ) 1) (hβ : ∀ i, 0 < β i)
    (c : ℝ) (hc : 0 < c) :
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ (I : Fin d → Set ℝ) (b r : Fin d → ℝ),
        (hI : ∀ i, chainingSideLength (I i) (b i)) →
        (hr : ∀ i, 0 < r i) →
        ∀ (C : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (H : Ω → C(↥(chainingRectangle I), ℝ)), (hH : Measurable H) →
          let d' : {d : ℕ // 0 < d} := ⟨d, hd⟩
          let I' := fun i => ⟨I i, (hI i).side⟩
          let α' := fun i => ⟨α i, hα i⟩
          let β' := fun i => ⟨β i, hβ i⟩
          let r' := fun i => ⟨r i, hr i⟩
          chainingIncrementPremise d' I' ⟨P, inferInstance⟩ ⟨H, hH⟩ α' β' r' C ⟨c, hc⟩ →
          ∀ m : ℝ, 0 ≤ m →
            P {ω | ENNReal.ofReal m ≤ rectangleChainingSup d' I' (H ω) α' β' r'} ≤
              ENNReal.ofReal
                (C * C₀ * Real.exp (-c₁ * m ^ (chainingExponent d' β')) *
                  ∏ i, (1 + b i / r i)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.rectangleChaining_tail_provider hd α β hα hβ c hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
