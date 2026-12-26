module

public import PathLaws.Whittaker.ForwardCompact

@[expose] public section

open MeasureTheory PathLaws.Polymer.OCY

namespace PathLaws.Whittaker

noncomputable section

/-- The real-input integral guard of the checked OCY cutoff probe, O'Connell `u`. -/
theorem integrable_givental_compact_input (N : ℕ) (f : TodaState N → ℝ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume) (a : TodaState N) :
    Integrable (fun y => (f y : ℂ) * giventalIntegral N y a) := by
  -- The complex compact-input result supplies the guard using Astra (K).
  have hc' : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left Complex.ofReal_zero
  obtain ⟨hF, _⟩ := whittaker_plancherel_compact N (fun x => (f x : ℂ)) hc' hf.ofReal
  exact hF a

/-- Exactly the compact-support real norm equality consumed in the checked OCY
Parseval extension, O'Connell `u` and Kozlowski's forward isometry. -/
theorem whittaker_plancherel_ocy (N : ℕ) (f : TodaState N → ℝ)
    (hc : HasCompactSupport f) (hf : MemLp f 2 volume) :
    eLpNorm (whittakerTransformReal N f (integrable_givental_compact_input N f hc hf))
      2 (sklyaninMeasure N) = eLpNorm f 2 volume := by
  -- Apply the complex compact-input isometry to the real embedding.
  have hc' : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left Complex.ofReal_zero
  obtain ⟨hF, _, hnorm⟩ := whittaker_plancherel_compact N (fun x => (f x : ℂ)) hc' hf.ofReal
  -- The transforms have identical integrands and the embedding preserves norms.
  change eLpNorm (whittakerTransform N (fun x => (f x : ℂ)) hF) 2
    (sklyaninMeasure N) = _
  rw [hnorm]
  apply eLpNorm_congr_norm_ae (hf.ofReal.aestronglyMeasurable) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => Complex.norm_real (f x)

end
end PathLaws.Whittaker
