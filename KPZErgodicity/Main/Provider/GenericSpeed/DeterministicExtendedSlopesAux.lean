module

public import KPZErgodicity.AppendixC.FieldCarriers
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftErgodic
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftInvariant
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericUpperSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory Filter
open scoped ENNReal Topology

private def shiftBackwardTime (t u : ℝ) : C(Set.Iic t, Set.Iic (t + u)) :=
  ⟨fun r => ⟨r.1 + u, add_le_add_left r.2 u⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

private def shiftBackwardPath (t u : ℝ) (X : BackwardPolymerPath (t + u)) :
    BackwardPolymerPath t :=
  X.comp (shiftBackwardTime t u)

private theorem measurable_shiftBackwardPath (t u : ℝ) :
    Measurable (shiftBackwardPath t u) :=
  (ContinuousMap.continuous_precomp (shiftBackwardTime t u)).measurable

private def shiftWholePath (u : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  X.comp ⟨fun r => r + u, continuous_id.add continuous_const⟩

private theorem measurable_shiftWholePath (u : ℝ) : Measurable (shiftWholePath u) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem measurable_genericWholePath (t : ℝ) : Measurable (genericWholePath t) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem generic_polymer_shift (γ : Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (u : ℝ) :
    is_generic_polymer_family (theta u γ)
      (fun t y => (Q (t + u) y).map (shiftBackwardPath t u)) := by
  intro t y
  have hm := measurable_shiftBackwardPath t u
  have hmap := ProbabilityMeasure.toMeasure_map (Q (t + u) y) (f := shiftBackwardPath t u)
  obtain ⟨hroot, hmesh⟩ := hQ (t + u) y
  constructor
  · rw [hmap]
    apply (ae_map_iff hm.aemeasurable ((continuous_eval_const _).measurable
      (measurableSet_singleton y))).mpr
    exact hroot
  · intro n τ hτ ht
    let τ' := shiftBackwardTime t u ∘ τ
    have hτ' : StrictMono τ' := fun i j hij => add_lt_add_left (show (τ i).1 < (τ j).1 from hτ hij) u
    have ht' : (τ' (Fin.last n)).1 = t + u := congrArg (· + u) ht
    have heval : Measurable (fun X : BackwardPolymerPath t => fun i : Fin n =>
        X (τ i.castSucc)) :=
      measurable_pi_iff.mpr fun _ => (continuous_eval_const _).measurable
    -- The Green factors and cocycle increments use the translated mesh.
    rw [hmap, Measure.map_map heval hm]
    exact hmesh n τ' hτ' ht'

private theorem whole_law_shift (Q : GenericPolymerFamily) (t y u : ℝ) :
    (genericWholeLaw t ((Q (t + u) y).map (shiftBackwardPath t u))).toMeasure =
      Measure.map (shiftWholePath u) (genericWholeLaw (t + u) (Q (t + u) y)).toMeasure := by
  have hmap (s : ℝ) (A : BackwardPolymerLaw s) :
      (genericWholeLaw s A).toMeasure = Measure.map (genericWholePath s) A.toMeasure :=
    ProbabilityMeasure.toMeasure_map A
  rw [hmap, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_genericWholePath t) (measurable_shiftBackwardPath t u),
    hmap, Measure.map_map (measurable_shiftWholePath u) (measurable_genericWholePath (t + u))]
  congr 1
  funext X
  ext r
  change X ⟨min r t + u, _⟩ = X ⟨min (r + u) (t + u), _⟩
  exact congrArg X (Subtype.ext (min_add_add_right r t u).symm)

private theorem negative_time_range_mem :
    Set.range (Subtype.val : BackwardPolymerTime 0 → ℝ) ∈ (atBot : Filter ℝ) := by
  rw [Subtype.range_coe_subtype]
  exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hr => ⟨hr.le, hr⟩

private instance : NeBot (backwardPolymerTimeFilter 0) :=
  NeBot.comap_of_range_mem atBot_neBot negative_time_range_mem

private theorem realized_speed_shift (X : C(ℝ, ℝ)) (u : ℝ) (v : EReal)
    (h : is_realized_generic_speed X v) : is_realized_generic_speed (shiftWholePath u X) v := by
  have hfull : Tendsto (fun r : ℝ => ((X r / r : ℝ) : EReal)) atBot (𝓝 v) :=
    (tendsto_comap'_iff negative_time_range_mem).mp h
  have hadd : Tendsto (fun r : ℝ => r + u) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have hfactor : Tendsto (fun r : ℝ => ((r + u) / r)) atBot (𝓝 1) := by
    have hlim : Tendsto (fun r : ℝ => 1 + u * r⁻¹) atBot (𝓝 (1 + u * 0)) :=
      (tendsto_inv_atBot_zero.const_mul u).const_add 1
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun r hr => ?_)
    change 1 + u * r⁻¹ = (r + u) / r
    rw [add_div, div_self hr.ne, div_eq_mul_inv]
  have hone : (1 : EReal) ≠ 0 := by norm_num
  have hprod := EReal.Tendsto.mul (hfull.comp hadd) (EReal.tendsto_coe.mpr hfactor)
    (Or.inr (by exact EReal.coe_ne_bot 1)) (Or.inr (by exact EReal.coe_ne_top 1)) (Or.inr hone) (Or.inr hone)
  simp only [EReal.coe_one, mul_one] at hprod
  change Tendsto ((fun r : ℝ => (((shiftWholePath u X) r / r : ℝ) : EReal)) ∘
    Subtype.val) (backwardPolymerTimeFilter 0) (𝓝 v)
  refine (tendsto_comap'_iff negative_time_range_mem).mpr (hprod.congr' ?_)
  filter_upwards [eventually_lt_atBot (-u)] with r hr
  have hr' : r + u ≠ 0 := by linarith
  change ((X (r + u) / (r + u) : ℝ) : EReal) * (((r + u) / r : ℝ) : EReal) =
    ((X (r + u) / r : ℝ) : EReal)
  rw [← EReal.coe_mul, div_mul_div_cancel₀ hr']

private theorem lower_event_of_speed (X : C(ℝ, ℝ)) (v : EReal) (lam : ℝ)
    (h : is_realized_generic_speed X v) :
    X ∈ genericLowerSpeedEvent lam ↔ -(lam : EReal) ≤ v := by
  change -(lam : EReal) ≤ genericSpeedLiminf X ↔ _
  rw [genericSpeedLiminf, h.liminf_eq]

private theorem upper_event_of_speed (X : C(ℝ, ℝ)) (v : EReal) (lam : ℝ)
    (h : is_realized_generic_speed X v) :
    X ∈ genericUpperSpeedEvent lam ↔ v ≤ -(lam : EReal) := by
  change genericSpeedLimsup X ≤ -(lam : EReal) ↔ _
  rw [genericSpeedLimsup, h.limsup_eq]

private theorem tail_le_borel : genericPathTail ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := by
  refine (iInf_le _ ⟨-1, by norm_num⟩).trans ?_
  exact (measurable_pi_iff.mpr fun r : Set.Iic (-1 : ℝ) =>
    (continuous_eval_const (r : ℝ)).measurable).comap_le

private theorem speed_tail_zero_one {ν : Measure Gamma} [IsProbabilityMeasure ν]
    (hinv : is_shift_invariant ν) (herg : is_shift_ergodic ν)
    {E : Set Gamma} (hE : MeasurableSet E) (hEae : ∀ᵐ γ ∂ν, γ ∈ E)
    (Q : E → GenericPolymerFamily)
    (hQ : ∀ γ : E, is_generic_polymer_family γ.1 (Q γ))
    (hQm : Measurable (fun γ : E => genericWholeLaw 0 (Q γ 0 0)))
    (hunique : ∀ᵐ γ ∂ν, ∃! R : GenericPolymerFamily, is_generic_polymer_family γ R)
    (G : Set C(ℝ, ℝ)) (hG : @MeasurableSet _ genericPathTail G)
    (hshift : ∀ X v u, is_realized_generic_speed X v → (shiftWholePath u X ∈ G ↔ X ∈ G))
    (hspeed : ∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      ∀ t y : ℝ, (genericWholeLaw t (R t y)).toMeasure
        {X | ∃ v : EReal, is_realized_generic_speed X v} = 1)
    (hnull : ∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      ∀ s x t y : ℝ, ((genericWholeLaw s (R s x)).toMeasure G = 0 ↔
        (genericWholeLaw t (R t y)).toMeasure G = 0)) :
    (∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      (genericWholeLaw 0 (R 0 0)).toMeasure G = 0) ∨
    (∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      (genericWholeLaw 0 (R 0 0)).toMeasure G ≠ 0) := by
  have hGb := tail_le_borel _ hG
  let A : Set Gamma := Subtype.val '' {γ : E | (genericWholeLaw 0 (Q γ 0 0)).toMeasure G ≠ 0}
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr
    (((Measure.measurable_coe hGb).comp (measurable_subtype_coe.comp hQm))
      (measurableSet_singleton 0).compl)
  have hmem (γ : E) : γ.1 ∈ A ↔ (genericWholeLaw 0 (Q γ 0 0)).toMeasure G ≠ 0 := by
    simp [A, Subtype.val_injective.mem_set_image]
  -- At each fixed shift both environments lie in the measurable good set.
  have hAI (u : ℝ) : ∀ᵐ γ ∂ν, theta u γ ∈ A ↔ γ ∈ A := by
    have hpres : MeasurePreserving (theta u) ν ν :=
      ⟨(continuous_theta.comp (continuous_const.prodMk continuous_id)).measurable, hinv u⟩
    filter_upwards [hEae, hpres.quasiMeasurePreserving.ae hEae,
      hpres.quasiMeasurePreserving.ae hunique, hspeed, hnull] with γ hγ hθ huniq hs hn
    let p : E := ⟨γ, hγ⟩
    let q : E := ⟨theta u γ, hθ⟩
    let R : GenericPolymerFamily := fun t y => (Q p (t + u) y).map (shiftBackwardPath t u)
    have hR : is_generic_polymer_family q.1 R := generic_polymer_shift γ (Q p) (hQ p) u
    have hRq : Q q = R := huniq.unique (hQ q) hR
    rw [hmem q, hmem p, hRq]
    have hlaw := whole_law_shift (Q p) 0 0 u
    change (genericWholeLaw 0 (R 0 0)).toMeasure = _ at hlaw
    rw [hlaw, Measure.map_apply (measurable_shiftWholePath u) hGb]
    -- Realized speeds survive time translation, including infinite speeds.
    let D := (shiftWholePath u ⁻¹' G ∩ G) ∪ ((shiftWholePath u ⁻¹' G)ᶜ ∩ Gᶜ)
    have hpre := (measurable_shiftWholePath u) hGb
    have hD : MeasurableSet D := (hpre.inter hGb).union (hpre.compl.inter hGb.compl)
    have heq : (shiftWholePath u ⁻¹' G) =ᵐ[(genericWholeLaw (0 + u) (Q p (0 + u) 0)).toMeasure]
        G := by
      have hone : (genericWholeLaw (0 + u) (Q p (0 + u) 0)).toMeasure D = 1 := by
        refine le_antisymm (prob_le_one) ?_
        rw [← hs (Q p) (hQ p) (0 + u) 0]
        apply measure_mono
        intro X hX
        obtain ⟨v, hv⟩ := hX
        have he := hshift X v u hv
        by_cases hX : X ∈ G
        · exact Or.inl ⟨he.mpr hX, hX⟩
        · exact Or.inr ⟨fun h => hX (he.mp h), hX⟩
      filter_upwards [(mem_ae_iff_prob_eq_one hD).mpr hone] with X hX
      exact propext (hX.elim (fun h => iff_of_true h.1 h.2)
        (fun h => iff_of_false h.1 h.2))
    rw [measure_congr heq]
    exact not_congr (hn (Q p) (hQ p) (0 + u) 0 0 0)
  have hIdentify : ∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      (γ ∈ A ↔ (genericWholeLaw 0 (R 0 0)).toMeasure G ≠ 0) := by
    filter_upwards [hEae, hunique] with γ hγ hu R hR
    exact (hmem ⟨γ, hγ⟩).trans (by rw [hu.unique (hQ ⟨γ, hγ⟩) hR])
  rcases herg A hA hAI with hz | ho
  · left
    have haz : ∀ᵐ γ ∂ν, γ ∉ A := ae_iff.mpr (by simpa using hz)
    filter_upwards [haz, hIdentify] with γ hγ hi R hR
    exact not_ne_iff.mp ((hi R hR).not.mp hγ)
  · right
    filter_upwards [(mem_ae_iff_prob_eq_one hA).mpr ho, hIdentify] with γ hγ hi R hR
    exact (hi R hR).mp hγ

/-- The measurable threshold event in the environment has probability zero or one,
as used in conf1, conf2, conf4, and conf5 before la-pm. -/
theorem generic_speed_threshold_zero_one {ν : Measure Gamma} [IsProbabilityMeasure ν]
    (hinv : is_shift_invariant ν) (herg : is_shift_ergodic ν)
    {E : Set Gamma} (hE : MeasurableSet E) (hEae : ∀ᵐ γ ∂ν, γ ∈ E)
    (Q : E → GenericPolymerFamily)
    (hQ : ∀ γ : E, is_generic_polymer_family γ.1 (Q γ))
    (hQm : Measurable (fun γ : E => genericWholeLaw 0 (Q γ 0 0)))
    (hunique : ∀ᵐ γ ∂ν, ∃! R : GenericPolymerFamily, is_generic_polymer_family γ R)
    (hspeed : ∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      ∀ t y : ℝ, (genericWholeLaw t (R t y)).toMeasure
        {X | ∃ v : EReal, is_realized_generic_speed X v} = 1)
    (hnull : ∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
      ∀ s x t y : ℝ, ((genericWholeLaw s (R s x)).toMeasure G = 0 ↔
        (genericWholeLaw t (R t y)).toMeasure G = 0))
    (lam : ℝ) (G : Set C(ℝ, ℝ)) (hG : G = genericLowerSpeedEvent lam ∨ G = genericUpperSpeedEvent lam)
    (hGm : @MeasurableSet _ genericPathTail G) :
    (∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      (genericWholeLaw 0 (R 0 0)).toMeasure G = 0) ∨
    (∀ᵐ γ ∂ν, ∀ R : GenericPolymerFamily, is_generic_polymer_family γ R →
      (genericWholeLaw 0 (R 0 0)).toMeasure G ≠ 0) := by
  refine speed_tail_zero_one hinv herg hE hEae Q hQ hQm hunique G hGm ?_ hspeed
    (hnull.mono fun γ hγ R hR => hγ R hR G hGm)
  intro X v u hv
  rcases hG with rfl | rfl
  · exact (lower_event_of_speed _ v lam (realized_speed_shift X u v hv)).trans
      (lower_event_of_speed X v lam hv).symm
  · exact (upper_event_of_speed _ v lam (realized_speed_shift X u v hv)).trans
      (upper_event_of_speed X v lam hv).symm

/-- The two threshold events in defA and b<bla cover the realized speed event
from chi6, as used in the rational alternatives leading to la-pm. -/
theorem generic_speed_threshold_cover (Q : ProbabilityMeasure C(ℝ, ℝ)) (lam : ℝ)
    (h : Q.toMeasure {X | ∃ v : EReal, is_realized_generic_speed X v} = 1) :
    Q.toMeasure (genericLowerSpeedEvent lam ∪ genericUpperSpeedEvent lam) = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [← h]
  exact measure_mono fun X ⟨v, hv⟩ =>
    (le_total (-(lam : EReal)) v).elim (fun hl => Or.inl ((lower_event_of_speed X v lam hv).mpr hl))
      (fun hu => Or.inr ((upper_event_of_speed X v lam hv).mpr hu))

/-- The common rational cutoff determines the almost-sure limit in the proof of la-pm. -/
theorem tendsto_ae_of_rational_slope_bounds {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {L : Filter β} [NeBot L] (f : α → β → EReal)
    (h : ∀ q : ℚ, (∀ᵐ a ∂μ, ((q : ℝ) : EReal) ≤ liminf (f a) L) ∨
      (∀ᵐ a ∂μ, limsup (f a) L ≤ ((q : ℝ) : EReal))) :
    ∃ l : EReal, ∀ᵐ a ∂μ, Tendsto (f a) L (𝓝 l) := by
  let S : Set EReal := {c | ∃ q : ℚ, c = ((q : ℝ) : EReal) ∧ ∀ᵐ a ∂μ, c ≤ liminf (f a) L}
  have hs : ∀ᵐ a ∂μ, ∀ q : ℚ,
      (((q : ℝ) : EReal) ∈ S → ((q : ℝ) : EReal) ≤ liminf (f a) L) ∧
      (((q : ℝ) : EReal) ∉ S → limsup (f a) L ≤ ((q : ℝ) : EReal)) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : ((q : ℝ) : EReal) ∈ S
    · have hmem := hq
      obtain ⟨_, _, hq'⟩ := hmem
      exact hq'.mono fun _ ha => ⟨fun _ => ha, fun hn => (hn hq).elim⟩
    · rcases h q with hh | hh
      · exact (hq ⟨q, rfl, hh⟩).elim
      · exact hh.mono fun _ ha => ⟨fun he => (hq he).elim, fun _ => ha⟩
  refine ⟨sSup S, ?_⟩
  filter_upwards [hs] with a ha
  have hl : sSup S ≤ liminf (f a) L :=
    sSup_le fun c ⟨q, hq, hc⟩ => hq ▸ (ha q).1 ⟨q, rfl, hq ▸ hc⟩
  have hu : limsup (f a) L ≤ sSup S := by
    by_contra! hh
    obtain ⟨q, hq, hq'⟩ := EReal.exists_rat_btwn_of_lt hh
    have hnot : ((q : ℝ) : EReal) ∉ S := fun hs => hq.not_ge (le_sSup hs)
    exact hq'.not_ge ((ha q).2 hnot)
  exact tendsto_of_le_liminf_of_limsup_le hl hu

end KPZErgodicity

end
