-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsContinuousIncreasing
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsDeviationEnvelopeValue
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsUniqueZero
import PathLaws.Provider.KS.ZeroLimitAndMoments.ZeroTendstoInDistribution

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- `lem:h_to_b` (Lemma 5.1), S lines 2206–2266, with KS-E33–KS-E35.
At each time the continuous increasing path has a unique zero by the two end limits.
Rational bracketing gives a measurable version. Apply the scaled root bounds and Slutsky
along each sequence tending to infinity. The limiting law is squeezed between the laws
of the minimum and maximum of the two scaled intercept limits as ε decreases to zero. -/
theorem zero_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (θ : ℝ) (hθ : 0 < θ) (J : Ici (0 : ℝ) → ℝ → Ω → ℝ)
    (hJ : ∀ t x, Measurable (J t x))
    (hContinuous : ∀ t, ∀ᵐ ω ∂P,
      IsContinuousIncreasing (fun x => J t x ω))
    (hSlope : ∀ t, ∀ᵐ ω ∂P,
      hasTwoEndSlopes (2 * θ) (fun x => J t x ω))
    (α : ℝ) (hα : 0 < α) (Y : Ω' → ℝ)
    (hIntercept : TendstoInDistribution
      (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * J ⟨t, t.property.le⟩ 0 ω)
      atTop Y (fun _ => P) P')
    (hEnvelope : ∀ ε ∈ Ioo 0 (2 * θ), ∃ M : Ioi (0 : ℝ) → Ω → ℝ,
      (∀ (t : Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
        IsDeviationEnvelopeValue θ ε (fun x => J ⟨t, t.property.le⟩ x ω) (M t ω)) ∧
      TendstoInMeasure P (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * M t ω) atTop (fun _ => 0)) :
    ∃ b : Ici (0 : ℝ) → Ω → ℝ,
      (∀ t, AEMeasurable (b t) P) ∧
      (∀ t, ∀ᵐ ω ∂P, IsUniqueZero (fun x => J t x ω) (b t ω)) ∧
      TendstoInDistribution
        (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * b ⟨t, t.property.le⟩ ω)
        atTop (fun ω => -Y ω / (2 * θ)) (fun _ => P) P' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.zero_tendstoInDistribution_provider P P' θ hθ J hJ hContinuous hSlope α hα Y hIntercept hEnvelope
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
