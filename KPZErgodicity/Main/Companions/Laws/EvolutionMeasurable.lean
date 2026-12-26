module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.BusemannCovariance.BusemannLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory
open scoped NNReal

/-- For `lm:SHE-MC.ii`, `IsSols` makes the map in `quotientPathLaw`
(QuotientPathLaw.lean:38–42) measurable for every initial law. -/
theorem quotient_path_map_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (S : QuotientEvolution Ω)
    (hS : IsSols Z S) :
    Measurable (fun p : Ω × AppendixD.RadonQuotient =>
      fun t : ℝ≥0 => S p.1 ⟨(0, t), t.2⟩ p.2) := by
  -- At each time the path coordinate is the jointly measurable evolution.
  exact Measurable.of_eval (fun t => hS.2 ⟨(0, t), t.2⟩)

/-- For `SHE-kernel`, `IsSols` makes the map in `quotientTransitionLaw`
(QuotientTransitionLaw.lean:39–42) measurable at each fixed initial class. -/
theorem quotient_transition_map_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (S : QuotientEvolution Ω)
    (hS : IsSols Z S) (st : ForwardTimes) (q : AppendixD.RadonQuotient) :
    Measurable (fun ω => S ω st q) := by
  -- Fix the class and retain the noise coordinate.
  exact (hS.2 st).comp (measurable_id.prodMk measurable_const)

/-- For `Sols-n`, `IsSols` makes the shared-noise map in `tuplePathLaw`
(TuplePathLaw.lean:43–47) measurable for any joint initial law. -/
theorem tuple_path_map_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (S : QuotientEvolution Ω)
    (hS : IsSols Z S) (n : ℕ) :
    Measurable (fun p : Ω × RadonTuple n =>
      fun t : ℝ≥0 => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) := by
  -- Evaluate first at a time and then at a tuple index.
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  -- Each coordinate uses the same noise and its own initial class.
  exact (hS.2 ⟨(0, t), t.2⟩).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

end KPZErgodicity.RealizationTransfer

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

/-- The time shifts used for stationarity in `is_ergodic_tuple_initial`
(IsErgodicTupleInitial.lean:49, `thm:inv-n.ii`) are measurable on path space. -/
theorem tuple_time_shift_measurable (n : ℕ) (r : ℝ) :
    Measurable (tupleTimeShift r : (ℝ → RadonTuple n) → ℝ → RadonTuple n) := by
  -- Each shifted coordinate reads the original path at the translated time.
  exact Measurable.of_eval (fun t => measurable_pi_apply (t + r))

/-- Restriction to forward times in `is_ergodic_tuple_initial`
(IsErgodicTupleInitial.lean:50–51, `thm:inv-n.ii`) is measurable. -/
theorem tuple_forward_restriction_measurable (n : ℕ) :
    Measurable (fun p : ℝ → RadonTuple n => fun t : ℝ≥0 => p t) := by
  -- Each forward coordinate is an evaluation on the two-sided path.
  exact Measurable.of_eval (fun t => measurable_pi_apply (t : ℝ))

/-- For `thm:tot-erg`, `is_original_noise_busemann` makes the map in
`busemannLaw` (BusemannLaw.lean:26–29) a.e. measurable and identifies the
measure of each measurable cocycle event with that of its preimage. -/
theorem busemannLaw_apply {P : Measure HermiteSobolev.HDual}
    {W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual}
    {Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual}
    {B : HermiteSobolev.HDual → SignedCocycle} (hB : is_original_noise_busemann P W Z B) :
    @AEMeasurable _ _ signedCocycleSigma (HermiteSobolev.completedSigma P) B
      (HermiteSobolev.completedMeasure P) ∧
    ∀ A : Set SignedCocycle, @MeasurableSet _ signedCocycleSigma A →
      busemannLaw P B A = HermiteSobolev.completedMeasure P (B ⁻¹' A) := by
  -- Use the completed noise space and the coordinate sigma-algebra of the signed field.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  have hm : Measurable B := hB.1
  -- Evaluate the pushforward on every measurable event, including invariant events.
  exact ⟨hm.aemeasurable, fun _ hA => Measure.map_apply hm hA⟩

end KPZErgodicity
end
