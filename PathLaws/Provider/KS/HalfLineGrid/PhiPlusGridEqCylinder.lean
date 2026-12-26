module

public import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridEqCylinderAux
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPolymerQdef

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set

/-- The grid cylinder identity `eq:phiepsdef` in Dunlap–Sørensen's proof of
`lem:hlSHE`, with the pre-cut extension from KS-E41. The family premise is
the conclusion of `PathLaws.KS.tiltedPolymer_qdef`
(KS-PROVE-HG-TILTED-POLYMER-QDEF, `eq:Qdef` with KS-E38). -/
private theorem phiPlusGrid_eq_cylinder_provider_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z)
    (h_tiltedPolymer_qdef : ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
            IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω) ∧
            ∀ R : PathLaw 0 t, IsTiltedPolymer (Z ω) θ t x ht hD hDpos R →
              R = Q θ t ht x ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
          ∃ hQ : IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω),
            ∀ (ε : Ioi (0 : ℝ)),
              ∃ hΦ : IntegrableOn (gridGreenWeight ε (Z ω) θ t x ht) (positiveOrthant _),
                phiPrecutGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ ∧
                (0 < x → phiPlusGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ) := by
  obtain ⟨E, hE, hEae, Q, hQmeas, hQ⟩ := h_tiltedPolymer_qdef
  -- Take a measurable conull event where the cylinder identities hold for every mesh.
  obtain ⟨F, hFae, hF, hFsub⟩ := IsMeasurablyGenerated.exists_measurable_subset
    (phiPlusGrid_eq_cylinder_of_isTiltedPolymer_ae P W hW Z hZ)
  have hEFae : ∀ᵐ ω ∂P, ω ∈ E ∩ F := hEae.and hFae
  -- Restriction along the measurable inclusion preserves the polymer family's measurability.
  let incl : (E ∩ F : Set Ω) → E := fun ω => ⟨ω, ω.2.1⟩
  have hincl : Measurable incl := measurable_subtype_coe.subtype_mk
  refine ⟨E ∩ F, hE.inter hF, hEFae, fun θ t ht x ω => Q θ t ht x (incl ω),
    fun θ t ht x => (hQmeas θ t ht x).comp hincl, ?_⟩
  intro ω θ t ht x
  -- Use the same partition and law witnesses for both grid identities.
  obtain ⟨hD, hDpos, hpoly, _⟩ := hQ (incl ω) θ t ht x
  exact ⟨hD, hDpos, hpoly,
    hFsub ω.2.2 θ t x ht hD hDpos ⟨Q θ t ht x (incl ω), hpoly⟩⟩

end PathLaws.KS

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set

/-- Source: `eq:phiepsdef` in the frozen `phiPlusGrid_eq_cylinder` anchor.
This export wires its private dependency core to the sealed `tiltedPolymer_qdef` theorem. -/
theorem phiPlusGrid_eq_cylinder_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
          ∃ hQ : IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω),
            ∀ (ε : Ioi (0 : ℝ)),
              ∃ hΦ : IntegrableOn (gridGreenWeight ε (Z ω) θ t x ht) (positiveOrthant _),
                phiPrecutGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ ∧
                (0 < x → phiPlusGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ) := by
  exact phiPlusGrid_eq_cylinder_provider_of_deps P W hW Z hZ
    (tiltedPolymer_qdef P W hW Z hZ)

end PathLaws.KS

end
