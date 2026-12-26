module

public import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
public import KPZErgodicity.Main.Provider.StrictEdges.BusemannStrictEdges
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorProfile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Exceptional slopes have strictly separated attractor profiles, as in
`L-char:i` and `thm:1f1s.different`. -/
theorem attractor_sign_separation
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual),
      M.probability = HermiteSobolev.completedMeasure P.1 →
      (∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω) →
    ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
    ∀ᵐ ω ∂M.probability, ∀ lam, lam ∈ exceptionalSlopes (B ω) →
      (∀ x : ℝ, 0 < x → attractorProfile (B ω) lam .minus x <
        attractorProfile (B ω) lam .plus x) ∧
      (∀ x : ℝ, x < 0 → attractorProfile (B ω) lam .plus x <
        attractorProfile (B ω) lam .minus x) := by
  intro M hP hrecall B hB
  -- Transfer the supplied model to the canonical raw inputs on one event.
  obtain ⟨W, Z, B₀, hW, hrec, hZ, hB₀, _, heq⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  -- Intersect strict edges with the simultaneous signed-order event.
  obtain ⟨E, hEm, hE, hedges⟩ := busemann_strict_edges_provider ι P W hW hrec Z hZ B₀ hB₀
  obtain ⟨F, hFm, hF, hprops⟩ := (original_busemann_properties_provider ι P W hW hrec Z hZ B₀ hB₀).2.2.2
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hEa : ∀ᵐ ω ∂M.probability, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 (hP.symm ▸ hE)
  have hFa : ∀ᵐ ω ∂M.probability, ω ∈ F :=
    (mem_ae_iff_prob_eq_one hFm).2 (hP.symm ▸ hF)
  filter_upwards [heq, hEa, hFa] with ω hω hωE hωF
  rcases hω with ⟨_, hb⟩
  have hedge := hedges ω hωE
  have hprop := hprops ω hωF
  rw [hb] at hedge hprop
  intro lam hlam
  have hn := hedge.1 lam hlam
  have ho := hprop.2.1
  -- Strict edges turn the signed inequalities into strict inequalities; exponentiate.
  constructor
  · intro x hx
    have hle := (ho 0 0 x lam (lam + 1) hx (by linarith)).1
    have hne := hn 0 0 x (ne_of_lt hx)
    exact Real.exp_lt_exp.mpr (lt_of_le_of_ne hle hne)
  · intro x hx
    have hle := (ho 0 x 0 lam (lam + 1) hx (by linarith)).2.2.2.1
    have hne := hn 0 0 x (ne_of_gt hx)
    exact Real.exp_lt_exp.mpr (lt_of_le_of_ne hle hne.symm)

end KPZErgodicity
end
