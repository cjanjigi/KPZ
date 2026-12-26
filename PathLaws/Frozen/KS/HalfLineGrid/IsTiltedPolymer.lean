module

public import GreensCDRP.Polymer.GridCoordinates
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Setting.GreenFunction
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.G
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartitionWeight
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartition
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPinnedWeight

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The terminal pin and cylinder laws defining `Q_{θ,t,x}` in S,
`eq:Qdef` and KS-E38. On each grid pinned at `0` and
`t`, the quotient formulas use the tilted partition of `z`. Their
normalization follows from their equality to the marginals of the
probability path law `Q`. -/
def IsTiltedPolymer (z : NormalizedGreenFunction) (θ t x : ℝ) (ht : 0 < t)
    (hD : Integrable (tiltedPartitionWeight z θ t x ht))
    (hDpos : 0 < tiltedPartition z θ t x ht hD) (Q : PathLaw 0 t) : Prop :=
  (∀ᵐ Y ∂Q.toMeasure, Y ⟨t, ht.le, le_rfl⟩ = x) ∧
  ∀ (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ),
    (τ 0).1 = 0 → (τ (Fin.last (n + 1))).1 = t →
    let times := fun i => (τ i).1
    let hTimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
    let weight := tiltedPinnedWeight z θ x times hTimes
    let D : Ioi (0 : ℝ) := ⟨tiltedPartition z θ t x ht hD, hDpos⟩
    ∃ hStart : ∀ u : Fin n → ℝ, Integrable (fun y => weight (Fin.cons y u)),
      let startIntegral := fun u =>
        let slice : {f : ℝ → ℝ // Integrable f} := ⟨fun y => weight (Fin.cons y u), hStart u⟩
        ∫ y, slice.1 y
      Integrable weight ∧ Integrable startIntegral ∧
      pathMarginal Q (fun i : Fin (n + 1) => τ i.castSucc) = volume.withDensity
        (fun q => ENNReal.ofReal (weight q / (D : ℝ))) ∧
      pathMarginal Q (fun i : Fin n => τ i.succ.castSucc) = volume.withDensity
        (fun u => ENNReal.ofReal (startIntegral u / (D : ℝ)))

end PathLaws.KS

end
