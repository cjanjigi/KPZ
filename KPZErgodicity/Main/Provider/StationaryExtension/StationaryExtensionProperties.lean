module

public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionPropertiesAux
import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
import KPZErgodicity.Main.Evolution.SHECocycleAux
import GreensCDRP.Topology.CICM.Coordinates

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem stationary_extension_profile_law {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P) (ν : Measure Gamma) (hν : IsExtension M P ν) (t : ℝ) :
    Measure.map (fun γ => genericProfile γ t) ν =
      Measure.map (fun f : State => f.1.1) P := by
  let S := t - 1
  let T : Ici S := ⟨t, sub_le_self _ zero_le_one⟩
  let F : GammaS S → (ℝ → ℝ) := fun q x => Real.exp (q.2 ⟨(t, 0, t, x), T.2, T.2⟩)
  have hF : Measurable F := Measurable.of_eval fun x =>
    (((ContinuousMap.measurable_eval _).comp measurable_snd).exp)
  have hrepr : Measurable (fun f : State => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
    ((continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).comp
      continuous_subtype_val).measurable
  have hstate : Measurable (fun f : State => f.1.1) :=
    Measurable.of_eval fun x => (ContinuousMap.measurable_eval x).comp hrepr
  -- The readout at t is the stationary normalized state at time t of a restart at S.
  have heq : (fun γ => genericProfile γ t) = F ∘ restrictS S := rfl
  have hcomp : F ∘ jointS M S =
      (fun f : State => f.1.1) ∘ (fun z : Sample M × State => sols M S T z.1 z.2) :=
    funext fun z => funext fun x => by
      change Real.exp (bS M S z.1 z.2 ⟨(T, 0, T, x), T.2, T.2⟩) = (sols M S T z.1 z.2).1.1 x
      rw [← log_sols_eq_bS M S T z.1 z.2 x, Real.exp_log ((sols M S T z.1 z.2).1.2.2.1 x)]
  rw [heq, ← Measure.map_map hF (continuous_restrictS S).measurable, hν.2 S, pS,
    Measure.map_map hF ((readouts_measurable_provider M).1 S).1, hcomp,
    ← Measure.map_map hstate (((readouts_measurable_provider M).1 S).2 T),
    stationary_state_marginal M P hP S t T.2]

/-- `NEBus-tmp`, `NEBus245`, and `431`: the stationary extension has positive Green
values, an additive cocycle with integrable recovery, and admissible normalized
profiles on one event. Each fixed-time profile has the stationary initial law. -/
theorem stationary_extension_properties_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      (∀ r x s y t z : ℝ,
        genericCocycle γ r x s y + genericCocycle γ s y t z =
          genericCocycle γ r x t z) ∧
      (∀ (s x r t y : ℝ) (hrt : r < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
        Real.exp (genericCocycle γ s x t y) =
          ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
      ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
    ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P := by
  let := hν.1
  refine ⟨?_, stationary_extension_profile_law M P hP.1 ν hν⟩
  -- Intersect over earlier integer cuts, which cover each finite set of real times.
  have hcommon := ae_all_iff.mpr (fun n : ℕ => stationary_extension_window_properties_ae M P ν hν (-(n : ℝ)))
  obtain ⟨N, hsub, hm, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hcommon)
  refine ⟨Nᶜ, hm.compl, (prob_compl_eq_one_iff hm).mpr hzero, fun γ hγ => ?_⟩
  have hw := not_not.mp (fun h => hγ (hsub h))
  have hearlier (a b c : ℝ) : ∃ n : ℕ, -(n : ℝ) < a ∧ -(n : ℝ) < b ∧ -(n : ℝ) < c := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-min a (min b c))
    have hmin : -(n : ℝ) < min a (min b c) := by linarith only [hn]
    exact ⟨n, (lt_min_iff.mp hmin).1, lt_min_iff.mp (lt_min_iff.mp hmin).2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t hrt z y
    obtain ⟨n, hr, _, _⟩ := hearlier r r r
    exact (hw n).1 ⟨(r, z, t, y), hr.le, hrt⟩
  · intro r x s y t z
    obtain ⟨n, hr, hs, ht⟩ := hearlier r s t
    exact (hw n).2.1 ⟨r, hr.le⟩ ⟨s, hs.le⟩ ⟨t, ht.le⟩ x y z
  · intro s x r t y hrt
    obtain ⟨n, hs, hr, _⟩ := hearlier s r r
    exact (hw n).2.2.1 ⟨s, hs.le⟩ ⟨r, hr.le⟩ hr x t y hrt
  · intro t
    obtain ⟨n, ht, _, _⟩ := hearlier t t t
    exact (hw n).2.2.2 ⟨t, ht.le⟩

end KPZErgodicity

end
