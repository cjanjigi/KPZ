module

public import KPZInvariance.BrownianInvariance.Reading.Definitions
public import KPZInvariance.BrownianInvariance.Reading.Equivalence

/-! # Brownian invariance of the KPZ equation

Gu–Quastel, *Integration by parts and invariant measure for KPZ* (arXiv:2409.08465v2).
BI labels refer to the repaired proof in campaigns/brownian-invariance/source/BI-SOURCE.md.
Q1 is the author’s approval of the consumer statements on 2026-12-10.
Gu–Quastel Theorem 2.1 treats the slope. BI-7 derives the profile laws and adds future noise.
We use a complete probability space for evolution. The initial law uses only the independent
input and noise. Translation of the future noise alone holds on any probability space.
All parameters are deterministic. C(ℝ, ℝ) carries the compact-open Borel structure.
The slice 𝒮 uses the Borel structure of its CICM topology. W₊ includes time t.
ℕ includes zero, so the finite test family can be empty.

| Source | Lean |
| --- | --- |
| Theorem 2.1, BI-2.3 and BI-6.2 | slope_pairings_gaussian |
| Consequence of Theorem 2.1, BI-7.1 | exists_pinned_height_and_profile |
| Proof of BI-7.2 | continuous_and_measurable_driftReanchor |
| BI-7.2 | exists_drift_shear_law |
| Consequence of BI-7.2 | output_identDistrib_input |
| BI-7.3 | slice_output_identDistrib_input |
| BI-7.4 | output_measurable_indep_future |
| BI-7.4 | slice_output_measurable_indep_future |
| BI-7.5 | output_joint_law |
| BI-7.5 | slice_output_joint_law |
| BI-7.3 and BI-7.5 | exists_invariant_joint_laws |
| BI-7.5, Q1 | exists_initial_joint_laws |
| Proof of BI-7.5 | restart_normalized_profile |
| Proof of BI-7.5 | future_noise_time_translation |
| Proof of BI-7.5 | joint_law_time_translation |
| Proof of BI-7.5 | slice_joint_law_time_translation |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance.BrownianInvariance.Reading

/-! ## Gu–Quastel Theorem 2.1 and BI-7.1. White noise and pinned heights -/

/-- Theorem 2.1 of Gu–Quastel, centered case (BI-2.3 and BI-6.2). For s < t take any
measurable positive version U of the unnormalized solution with zero drift. For every finite
family of smooth compactly supported tests the slope pairings Y are jointly centered Gaussian
with covariance the L² inner product. The spatial integrals defining Y exist on every path. -/
theorem slope_pairings_gaussian
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) (U : Ω → PositiveProfile)
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianOutput (Z ω) (S.B ω) 0 s t hst (U ω).1)
    (n : ℕ) (f : Fin n → SpatialTestFunction) :
    (∀ i, (∀ ω, Integrable (fun x => deriv (f i).1 x * Real.log ((U ω).1 x))) ∧
      Integrable (fun ω => Y(f i, U ω)) P) ∧
    HasGaussianLaw (fun ω i => Y(f i, U ω)) P ∧
    (∀ i, (∫ ω, Y(f i, U ω) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun x => (f i).1 x * (f j).1 x) (volume : Measure ℝ) ∧
      Integrable (fun ω => Y(f i, U ω) * Y(f j, U ω)) P ∧
      (∫ ω, Y(f i, U ω) * Y(f j, U ω) ∂P) =
        ∫ x, (f i).1 x * (f j).1 x :=
  Transfer.slope_pairings_gaussian P S Z hZ s t hst U hU n f

/-- Claim BI-7.1, derived from Gu–Quastel Theorem 2.1 at zero drift. For s < t there
is a measurable positive solution profile U whose pinned log has the law of B and whose ratio
to U(0) has the law of exp B, both on continuous paths. -/
theorem exists_pinned_height_and_profile
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (s t : ℝ) (hst : s < t) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧
      (∀ᵐ ω ∂P,
        IsBrownianOutput (Z ω) (S.B ω) 0 s t hst (U ω).1 ∧
        IsNormalizedOutput (Z ω) (S.B ω) 0 s t hst
          (pinnedProfile (U ω)).1) ∧
      IdentDistrib (fun ω => pinnedHeight (U ω)) S.B P P ∧
      Measurable (fun ω => pinnedProfile (U ω)) ∧
      IdentDistrib (fun ω => (pinnedProfile (U ω)).1)
        (fun ω => fλ(S.B ω, 0)) P P :=
  Transfer.exists_pinned_height_and_profile P S Z hZ s t hst

/-! ## BI-7.2–7.3. Drift and the two profile laws -/

/-- From the proof of Claim BI-7.2. For all real λ and T, the shear and reanchoring map Rλ
on strictly positive continuous profiles is continuous and measurable. -/
theorem continuous_and_measurable_driftReanchor (lam T : ℝ) :
    Continuous (Rλ(lam, T)) ∧ Measurable (Rλ(lam, T)) :=
  Transfer.continuous_and_measurable_driftReanchor lam T

/-- Claim BI-7.2, extending the drift argument after Gu–Quastel Proposition 2.3. For s < t
and drift λ there are measurable normalized outputs U₀ and U at zero drift and drift λ. The law of U
equals the law of Rλ U₀ with T = t−s, which equals the input law at drift λ. -/
theorem exists_drift_shear_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U₀ U : Ω → PositiveProfile, Measurable U₀ ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        IsNormalizedOutput (Z ω) (S.B ω) 0 s t hst (U₀ ω).1 ∧
        IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω).1) ∧
      IdentDistrib (fun ω => (U ω).1)
        (fun ω => Rλ(lam, t - s) (U₀ ω)) P P ∧
      IdentDistrib (fun ω => Rλ(lam, t - s) (U₀ ω))
        (fun ω => fλ(S.B ω, lam)) P P :=
  Transfer.exists_drift_shear_law P S Z hZ lam s t hst

/-- Claim BI-7.2, consequence of the shear law. For s < t and any drift λ, every measurable
continuous version of the normalized output has the law of fλ in the compact-open topology. -/
theorem output_identDistrib_input
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    IdentDistrib U (fun ω => fλ(S.B ω, lam)) P P :=
  Transfer.output_identDistrib_input P S Z hZ lam s t hst U hU hOutput

/-- Claim BI-7.3, extension to the state space. For s < t and any drift, measurable versions
of the input and normalized output in the slice 𝒮 have equal laws there. -/
theorem slice_output_identDistrib_input
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (F U : Ω → CicmSlice)
    (hF : Measurable F) (hU : Measurable U)
    (hInput : ∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam))
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    IdentDistrib U F P P :=
  Transfer.slice_output_identDistrib_input P S Z hZ lam s t hst F U hF hU hInput hOutput

/-! ## BI-7.4. Independence of the future -/

/-- Claim BI-7.4, continuous profiles. For s < t and any drift, each measurable normalized
continuous output is measurable from the input path and completed noise band [s,t] and
independent of the whole future noise vector. -/
theorem output_measurable_indep_future
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measurable[initialPastSigma P S.W S.B s t] U ∧
      IndepFun U (W₊(S.W, t)) P :=
  Transfer.output_measurable_indep_future P S Z hZ lam s t hst U hU hOutput

/-- Claim BI-7.4, slice version. For s < t and any drift, each measurable normalized output
in 𝒮 is measurable from the input path and completed noise band [s,t] and independent
of the whole future noise vector. -/
theorem slice_output_measurable_indep_future
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    Measurable[initialPastSigma P S.W S.B s t] U ∧
      IndepFun U (W₊(S.W, t)) P :=
  Transfer.slice_output_measurable_indep_future P S Z hZ lam s t hst U hU hOutput

/-! ## BI-7.5. Joint laws and the initial endpoint -/

/-- Claim BI-7.5, continuous profiles. For s < t and any drift λ, the joint law of any measurable
continuous version of the normalized output and the future noise is the product of the law
of fλ and the future-noise law. -/
theorem output_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → C(ℝ, ℝ))
    (hU : Measurable U)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω)) :
    Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
      (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
        (Measure.map (W₊(S.W, t)) P) :=
  Transfer.output_joint_law P S Z hZ lam s t hst U hU hOutput

/-- Claim BI-7.5, slice law. For s < t and any drift, given measurable slice versions F and U
of the input and normalized output, the joint law of U and the future noise is the product
of the law of F and the future-noise law. -/
theorem slice_output_joint_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (F U : Ω → CicmSlice)
    (hF : Measurable F) (hU : Measurable U)
    (hInput : ∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam))
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
      (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) :=
  Transfer.slice_output_joint_law P S Z hZ lam s t hst F U hF hU hInput hOutput

/-- Consequence of Claim BI-7.3 and Claim BI-7.5. For s < t and any drift, one pair of measurable
slice versions realizes the equal profile laws and both product laws with the future noise. -/
theorem exists_invariant_joint_laws
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ F U : Ω → CicmSlice, Measurable F ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        sliceProfile (F ω) = fλ(S.B ω, lam) ∧
        IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
          (sliceProfile (U ω))) ∧
      IdentDistrib U F P P ∧
      Measure.map (fun ω => (U ω, W₊(S.W, t) ω)) P =
        (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) ∧
      Measure.map (fun ω => (sliceProfile (U ω), W₊(S.W, t) ω)) P =
        (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
          (Measure.map (W₊(S.W, t)) P) :=
  Transfer.exists_invariant_joint_laws P S Z hZ lam s t hst

/-- Endpoint extension of Claim BI-7.5 to s = t (author ruling Q1). For every t and drift λ,
there is a measurable slice version of fλ. In the slice and on continuous paths the input
is independent of the noise from t onward. -/
theorem exists_initial_joint_laws
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam t : ℝ) :
    ∃ F : Ω → CicmSlice, Measurable F ∧
      (∀ᵐ ω ∂P, sliceProfile (F ω) = fλ(S.B ω, lam)) ∧
      Measure.map (fun ω => (F ω, W₊(S.W, t) ω)) P =
        (Measure.map F P).prod (Measure.map (W₊(S.W, t)) P) ∧
      Measure.map (fun ω => (fλ(S.B ω, lam), W₊(S.W, t) ω)) P =
        (Measure.map (fun ω => fλ(S.B ω, lam)) P).prod
          (Measure.map (W₊(S.W, t)) P) :=
  Transfer.exists_initial_joint_laws P S lam t

/-! ## BI-7.5. Restart and translation -/

/-- From the proof of Claim BI-7.5 (restart). For s < t and any drift, fix a slice output U.
On one event of probability one, for every r > t and x, restarting from U divides the original
solution by its value at (t,0). Normalizing at r cancels this factor. -/
theorem restart_normalized_profile
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω))) :
    ∀ᵐ ω ∂P, ∃ Vt : C(ℝ, ℝ),
      IsBrownianOutput (Z ω) (S.B ω) lam s t hst Vt ∧
      ∀ (r : ℝ) (htr : t < r), ∃ V R : C(ℝ, ℝ),
        IsBrownianOutput (Z ω) (S.B ω) lam s r (hst.trans htr) V ∧
        IsRestart (Z ω) (U ω) t r htr R ∧
        (∀ x : ℝ, R x = V x / Vt 0) ∧
        IsNormalizedRestart (Z ω) (U ω) t r htr
          (fun x => V x / V 0) :=
  Transfer.restart_normalized_profile P S Z hZ lam s t hst U hOutput

/-- From the proof of Claim BI-7.5. For arbitrary t and shift u, translation is a bijection
between the future test spaces. Reindexing preserves the law of the entire future noise vector. -/
theorem future_noise_time_translation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (t u : ℝ) :
    ∃ e : ↥(timeBandL2 (t : EReal) ⊤) ≃
        ↥(timeBandL2 ((t + u : ℝ) : EReal) ⊤),
      (∀ h, (e h).1 = timeTranslateNoiseTest u h.1) ∧
      IdentDistrib (fun ω h => W₊(S.W, t + u) ω (e h))
        (W₊(S.W, t)) P P :=
  Transfer.future_noise_time_translation P S t u

/-- From the proof of Claim BI-7.5. For s < t and any drift, take measurable versions
of the normalized continuous output on both intervals. Shifting both times and the
future tests by u preserves the joint law of the normalized output and the future noise. -/
theorem joint_law_time_translation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → C(ℝ, ℝ))
    (hU : Measurable U) (hU' : Measurable U')
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst (U ω))
    (hShift : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam
        (s + u) (t + u) (add_lt_add_left hst u) (U' ω)) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(timeBandL2 (t : EReal) ⊤) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, W₊(S.W, t) ω)) P P :=
  Transfer.joint_law_time_translation P S Z hZ lam s t u hst U U' hU hU' hOutput hShift

/-- From the proof of Claim BI-7.5. For s < t and any drift, take measurable versions
of the normalized output in the slice for both time intervals. Translating both endpoints
and the future tests by u preserves the joint law on the slice and the noise coordinate space. -/
theorem slice_joint_law_time_translation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P S.W Z)
    (lam s t u : ℝ) (hst : s < t) (U U' : Ω → CicmSlice)
    (hU : Measurable U) (hU' : Measurable U')
    (hOutput : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam s t hst
        (sliceProfile (U ω)))
    (hShift : ∀ᵐ ω ∂P,
      IsNormalizedOutput (Z ω) (S.B ω) lam
        (s + u) (t + u) (add_lt_add_left hst u) (sliceProfile (U' ω))) :
    IdentDistrib
      (fun ω => (U' ω,
        fun h : ↥(timeBandL2 (t : EReal) ⊤) =>
          S.W (timeTranslateNoiseTest u h.1) ω))
      (fun ω => (U ω, W₊(S.W, t) ω)) P P :=
  Transfer.slice_joint_law_time_translation P S Z hZ lam s t u hst U U' hU hU' hOutput hShift

end KPZInvariance.BrownianInvariance.Reading

end
