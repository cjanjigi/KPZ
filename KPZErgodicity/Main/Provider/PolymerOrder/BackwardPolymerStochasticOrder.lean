module

public import KPZErgodicity.Frozen.Main.PolymerOrder.BackwardPolymerStochLe
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import KPZErgodicity.Main.Provider.StrictEdges.BusemannBackwardKernelOrder
import PathLaws.Measure.OrderedPathCoupling
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Polymer.SegmentCylinderFactorizationAux
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.CategoryTheory.Countable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

private theorem measurable_backward_density {A : Type*} [MeasurableSpace A]
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r s : ℝ) (hrs : r < s)
    (x w : A → ℝ) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun a => busemannBackwardDensity z b lam sig r s hrs (x a) (w a)) :=
  (GreensCDRP.measurable_segment_green z 1 r s hrs w x hw hx).mul
    (((b lam sig).continuous.measurable.comp
      ((measurable_const.prodMk hx).prodMk (measurable_const.prodMk hw))).exp)

private theorem measurable_mesh_density
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (fun u => ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y n τ hτ u)) := by
  apply Measurable.ennreal_ofReal
  unfold backwardPolymerMeshDensity
  have hpos : Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u y) :=
    (continuous_id.finSnoc continuous_const).measurable
  exact Finset.measurable_prod _ fun i _ =>
    measurable_backward_density z b lam sig _ _ _ _ _
      ((measurable_pi_apply i.succ).comp hpos) ((measurable_pi_apply i.castSucc).comp hpos)

-- The transition pi is evaluated at the earliest position
-- already in the history (or at the root for the empty history).
private noncomputable def backwardStep
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r s : ℝ) (hrs : r < s) (y : ℝ) (n : ℕ) :
    Kernel (Fin n → ℝ) ℝ :=
  (Kernel.const _ volume).withDensity fun u w =>
    ENNReal.ofReal (busemannBackwardDensity z b lam sig r s hrs (Fin.snoc (α := fun _ => ℝ) u y 0) w)

private theorem measurable_backwardStep_density
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r s : ℝ) (hrs : r < s) (y : ℝ) (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal
      (busemannBackwardDensity z b lam sig r s hrs (Fin.snoc (α := fun _ => ℝ) p.1 y 0) p.2)) := by
  have hs : Continuous (fun p : (Fin n → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 y) :=
    Continuous.finSnoc (A := fun _ => ℝ) continuous_fst continuous_const
  exact (measurable_backward_density z b lam sig r s hrs _ _
    ((measurable_pi_apply 0).comp hs.measurable) measurable_snd).ennreal_ofReal

private theorem backwardStep_apply
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r s : ℝ) (hrs : r < s)
    (y : ℝ) (n : ℕ) (u : Fin n → ℝ) (Q : ProbabilityMeasure ℝ)
    (hQ : is_busemann_backward_kernel z b lam sig r s hrs (Fin.snoc (α := fun _ => ℝ) u y 0) Q) :
    backwardStep z b lam sig r s hrs y n u = Q.toMeasure := by
  unfold backwardStep
  rw [Kernel.withDensity_apply, Kernel.const_apply, hQ.2]
  exact measurable_backwardStep_density z b lam sig r s hrs y n

-- Prepending the earliest coordinate is a change of coordinates for product volume.
private theorem measurePreserving_cons (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Fin.cons (α := fun _ => ℝ) p.2 p.1)
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm.comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
        (ν := (volume : Measure ℝ)))
  convert h using 1
  funext p
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

-- Splitting the first factor in pi identifies the composition-product with the full mesh law.
private theorem backward_mesh_compProd
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hz : ∀ (r w s x : ℝ) (hrs : r < s), 0 ≤ GreensCDRP.greenFunction z 1 r w s x hrs)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q)
    (n : ℕ) (τ : Fin (n + 2) → Set.Iic t) (hτ : StrictMono τ)
    (hlast : (τ (Fin.last (n + 1))).1 = t)
    [IsMarkovKernel (backwardStep z b lam sig (τ 0).1 (τ 1).1 (hτ Fin.zero_lt_one) y n)] :
    ((Q.toMeasure.map (fun X i => X (τ (i.castSucc.succ))) ⊗ₘ
      backwardStep z b lam sig (τ 0).1 (τ 1).1 (hτ Fin.zero_lt_one) y n).map
        (fun p => Fin.cons (α := fun _ => ℝ) p.2 p.1)) =
      Q.toMeasure.map (fun X (i : Fin (n + 1)) => X (τ i.castSucc)) := by
  let σ : Fin (n + 1) → Set.Iic t := τ ∘ Fin.succ
  have hσ : StrictMono σ := hτ.comp Fin.strictMono_succ
  have hσlast : (σ (Fin.last n)).1 = t := by simpa only [σ, Function.comp_apply, Fin.succ_last]
  let hrs : (τ 0).1 < (τ 1).1 := hτ Fin.zero_lt_one
  let f := fun u => ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y n σ hσ u)
  let g := fun (u : Fin n → ℝ) w =>
    ENNReal.ofReal (busemannBackwardDensity z b lam sig (τ 0).1 (τ 1).1 hrs (Fin.snoc (α := fun _ => ℝ) u y 0) w)
  have : IsMarkovKernel ((Kernel.const (Fin n → ℝ) (volume : Measure ℝ)).withDensity g) := by
    change IsMarkovKernel (backwardStep z b lam sig (τ 0).1 (τ 1).1 hrs y n)
    infer_instance
  have hf : Measurable f := measurable_mesh_density z b lam sig t y n σ hσ
  have hg : Measurable (Function.uncurry g) :=
    measurable_backwardStep_density z b lam sig _ _ hrs y n
  have hfull := measurable_mesh_density z b lam sig t y (n + 1) τ hτ
  have hmp := measurePreserving_cons n
  rw [hQ.2 (n + 1) τ hτ hlast]
  change (((Q.toMeasure.map (fun X (i : Fin n) => X (σ i.castSucc))) ⊗ₘ
    (Kernel.const _ volume).withDensity g).map (fun p => Fin.cons (α := fun _ => ℝ) p.2 p.1)) = _
  rw [hQ.2 n σ hσ hσlast, Measure.withDensity_compProd_withDensity
    (κ := Kernel.const (Fin n → ℝ) (volume : Measure ℝ)) hf hg,
    Measure.compProd_const]
  apply Measure.ext_of_lintegral
  intro H hH
  have hfg : Measurable (fun p : (Fin n → ℝ) × ℝ => f p.1 * g p.1 p.2) :=
    (hf.comp measurable_fst).mul hg
  have hHcons : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      H (Fin.cons (α := fun _ => ℝ) p.2 p.1)) :=
    hH.comp hmp.measurable
  rw [lintegral_map hH hmp.measurable, lintegral_withDensity_eq_lintegral_mul _ hfg hHcons,
    lintegral_withDensity_eq_lintegral_mul _ hfull hH]
  rw [← hmp.lintegral_comp (hfull.mul hH)]
  refine lintegral_congr fun p => congrArg (fun d => d * H (Fin.cons (α := fun _ => ℝ) p.2 p.1)) ?_
  -- The new factor uses the first pair of times. The rest are exactly the tail mesh.
  unfold f g backwardPolymerMeshDensity
  simp only [Fin.prod_univ_succ]
  rw [← ENNReal.ofReal_mul]
  · congr 1
    simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
      Fin.succ_castSucc, σ, Function.comp_apply]
    exact mul_comm _ _
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (hz _ _ _ _ (hσ (Fin.castSucc_lt_succ (i := i)))) (Real.exp_pos _).le

private theorem ordered_backward_mesh
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hz : ∀ (r w s x : ℝ) (hrs : r < s), 0 ≤ GreensCDRP.greenFunction z 1 r w s x hrs)
    (lam mu : ℝ) (sig side : BusemannSign) (t x y : ℝ) (hxy : x ≤ y)
    (Q R : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t x Q)
    (hR : is_backward_polymer z b mu side t y R)
    (hstep : ∀ (r s : ℝ) (hrs : r < s) (v w : ℝ), v ≤ w →
      ∃ L U : ProbabilityMeasure ℝ,
        is_busemann_backward_kernel z b lam sig r s hrs v L ∧
        is_busemann_backward_kernel z b mu side r s hrs w U ∧
        ∀ a : ℝ, cdf U.toMeasure a ≤ cdf L.toMeasure a) :
    ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t), StrictMono τ →
      (τ (Fin.last n)).1 = t →
      ∃ π : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure π ∧
        π.fst = Q.toMeasure.map (fun X i => X (τ i.castSucc)) ∧
        π.snd = R.toMeasure.map (fun X i => X (τ i.castSucc)) ∧
        ∀ᵐ p ∂π, p.1 ≤ p.2 := by
  intro n
  induction n with
  | zero =>
    intro τ hτ hlast
    have hempty : (volume : Measure (Fin 0 → ℝ)).withDensity (fun _ => ENNReal.ofReal 1) =
        Measure.dirac Fin.elim0 := by
      rw [ENNReal.ofReal_one]
      change (volume : Measure (Fin 0 → ℝ)).withDensity 1 = _
      rw [withDensity_one, Measure.volume_pi_eq_dirac Fin.elim0]
    refine ⟨Measure.dirac (Fin.elim0, Fin.elim0), inferInstance, ?_, ?_,
      ae_of_all _ fun _ i => Fin.elim0 i⟩
    · rw [Measure.fst, Measure.map_dirac' measurable_fst, hQ.2 0 τ hτ hlast]
      simpa only [backwardPolymerMeshDensity, Finset.univ_eq_empty, Finset.prod_empty] using hempty.symm
    · rw [Measure.snd, Measure.map_dirac' measurable_snd, hR.2 0 τ hτ hlast]
      simpa only [backwardPolymerMeshDensity, Finset.univ_eq_empty, Finset.prod_empty] using hempty.symm
  | succ n ih =>
    intro τ hτ hlast
    -- Couple the later observations first, then add the earliest one by a shared quantile.
    let σ : Fin (n + 1) → Set.Iic t := τ ∘ Fin.succ
    have hσ : StrictMono σ := hτ.comp Fin.strictMono_succ
    have hσlast : (σ (Fin.last n)).1 = t := by simpa only [σ, Function.comp_apply, Fin.succ_last]
    obtain ⟨π, hπ, hfst, hsnd, hπorder⟩ := ih σ hσ hσlast
    let hrs : (τ 0).1 < (τ 1).1 := hτ Fin.zero_lt_one
    let κ := backwardStep z b lam sig (τ 0).1 (τ 1).1 hrs x n
    let η := backwardStep z b mu side (τ 0).1 (τ 1).1 hrs y n
    have hκ (u : Fin n → ℝ) := hstep _ _ hrs (Fin.snoc (α := fun _ => ℝ) u x 0) (Fin.snoc (α := fun _ => ℝ) u x 0) le_rfl
    have hη (u : Fin n → ℝ) := hstep _ _ hrs (Fin.snoc (α := fun _ => ℝ) u y 0) (Fin.snoc (α := fun _ => ℝ) u y 0) le_rfl
    let : IsMarkovKernel κ := ⟨fun u => by
      obtain ⟨L, _, hL, _, _⟩ := hκ u
      rw [show κ u = L.toMeasure from backwardStep_apply _ _ _ _ _ _ _ _ _ _ _ hL]
      infer_instance⟩
    let : IsMarkovKernel η := ⟨fun u => by
      obtain ⟨_, U, _, hU, _⟩ := hη u
      rw [show η u = U.toMeasure from backwardStep_apply _ _ _ _ _ _ _ _ _ _ _ hU]
      infer_instance⟩
    have horder (a d : Fin n → ℝ) (had : a ≤ d) (u : ℝ) : cdf (η d) u ≤ cdf (κ a) u := by
      have hab : Fin.snoc (α := fun _ => ℝ) a x 0 ≤ Fin.snoc (α := fun _ => ℝ) d y 0 := by
        generalize (0 : Fin (n + 1)) = i
        exact Fin.lastCases (by simpa only [Fin.snoc_last]) (fun j => by
          simpa only [Fin.snoc_castSucc] using had j) i
      obtain ⟨L, U, hL, hU, hLU⟩ := hstep _ _ hrs _ _ hab
      rw [show κ a = L.toMeasure from backwardStep_apply _ _ _ _ _ _ _ _ _ _ _ hL,
        show η d = U.toMeasure from backwardStep_apply _ _ _ _ _ _ _ _ _ _ _ hU]
      exact hLU u
    let M := Q.toMeasure.map (fun X (i : Fin n) => X (σ i.castSucc))
    let N := R.toMeasure.map (fun X (i : Fin n) => X (σ i.castSucc))
    let : IsProbabilityMeasure M := inferInstance
    let : IsProbabilityMeasure N := inferInstance
    obtain ⟨Γ, hΓ, hΓfst, hΓsnd, hΓord⟩ :=
      PathLaws.exists_ordered_coupling_compProd M N κ η horder π hfst hsnd hπorder
    let a : (Fin n → ℝ) × ℝ → (Fin (n + 1) → ℝ) := fun p => Fin.cons (α := fun _ => ℝ) p.2 p.1
    have ha : Measurable a := (measurePreserving_cons n).measurable
    refine ⟨Γ.map (Prod.map a a), inferInstance,
      ?_, ?_, ?_⟩
    · change (Γ.map (fun p => ((a ∘ Prod.fst) p, (a ∘ Prod.snd) p))).fst = _
      rw [Measure.fst_map_prodMk (ha.comp measurable_fst) (ha.comp measurable_snd),
        ← Measure.map_map ha measurable_fst]
      change Γ.fst.map a = _
      rw [hΓfst]
      exact backward_mesh_compProd z b hz lam sig t x Q hQ n τ hτ hlast
    · change (Γ.map (fun p => ((a ∘ Prod.fst) p, (a ∘ Prod.snd) p))).snd = _
      rw [Measure.snd_map_prodMk (ha.comp measurable_fst) (ha.comp measurable_snd),
        ← Measure.map_map ha measurable_snd]
      change Γ.snd.map a = _
      rw [hΓsnd]
      exact backward_mesh_compProd z b hz mu side t y R hR n τ hτ hlast
    · have hm := (measurableSet_le' : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | p.1 ≤ p.2})
      apply (ae_map_iff (ha.prodMap ha).aemeasurable hm).2
      filter_upwards [hΓord] with p hp
      intro i
      change Fin.cons (α := fun _ => ℝ) p.1.2 p.1.1 i ≤ Fin.cons (α := fun _ => ℝ) p.2.2 p.2.1 i
      exact Fin.cases (by simpa only [Fin.cons_zero] using hp.2)
        (fun j => by simpa only [Fin.cons_succ] using hp.1 j) i

private theorem backward_stoch_le_of_ordered_meshes
    (t : ℝ) (Q R : BackwardPolymerLaw t)
    (hmesh : ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t), StrictMono τ →
      (τ (Fin.last n)).1 = t →
      ∃ π : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure π ∧
        π.fst = Q.toMeasure.map (fun X i => X (τ i.castSucc)) ∧
        π.snd = R.toMeasure.map (fun X i => X (τ i.castSucc)) ∧
        ∀ᵐ p ∂π, p.1 ≤ p.2) :
    backward_polymer_stoch_le t Q R := by
  classical
  -- Take a countable dense set of strictly earlier times.
  let S : Set (Set.Iic t) := {s | s.1 < t}
  have hS : Dense S := by
    have hval : Subtype.val '' S = Set.Iio t := by
      ext s
      exact ⟨fun ⟨_, hs, heq⟩ => heq ▸ hs, fun hs => ⟨⟨s, hs.le⟩, hs, rfl⟩⟩
    intro s
    rw [closure_subtype, hval, closure_Iio]
    exact s.2
  obtain ⟨D, hDS, hDc, hD⟩ := hS.exists_countable_dense_subset
  let : Countable D := hDc.to_subtype
  let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
  -- Sort each finite set, append the root time, and reindex its coupled evaluations.
  obtain ⟨Γ, hΓ, hΓfst, hΓsnd, hΓorder⟩ :=
    PathLaws.exists_ordered_continuousMap_coupling Q.toMeasure R.toMeasure D hD (by
      intro F
      let e := F.orderIsoOfFin rfl
      let τ : Fin (F.card + 1) → Set.Iic t := Fin.snoc (fun i => (e i).1.1) ⟨t, le_rfl⟩
      have hτ : StrictMono τ := by
        intro i j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · intro hij; exact (lt_irrefl _ hij).elim
          · intro _
            simp only [τ, Fin.snoc_castSucc, Fin.snoc_last]
            exact hDS (e i).1.2
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · intro hij; exact (not_lt_of_ge (Fin.le_last j.castSucc) hij).elim
          · intro hij
            simpa [τ] using e.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
      have hlast : (τ (Fin.last F.card)).1 = t := by simp only [τ, Fin.snoc_last]
      obtain ⟨π, hπ, hfst, hsnd, horder⟩ := hmesh F.card τ hτ hlast
      let p : (Fin F.card → ℝ) → (F → ℝ) := fun v d => v (e.symm d)
      have hp : Measurable p := Measurable.of_eval fun d => measurable_pi_apply (e.symm d)
      have heval : Measurable (fun X : BackwardPolymerPath t => fun i : Fin F.card =>
          X (τ i.castSucc)) :=
        Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc)
      refine ⟨π.map (Prod.map p p), inferInstance,
        ?_, ?_, ?_⟩
      · change (π.map (fun q => ((p ∘ Prod.fst) q, (p ∘ Prod.snd) q))).fst = _
        rw [Measure.fst_map_prodMk (hp.comp measurable_fst) (hp.comp measurable_snd),
          ← Measure.map_map hp measurable_fst]
        change π.fst.map p = _
        rw [hfst, Measure.map_map hp heval]
        simp only [Function.comp_def, p, τ, Fin.snoc_castSucc, OrderIso.apply_symm_apply]
      · change (π.map (fun q => ((p ∘ Prod.fst) q, (p ∘ Prod.snd) q))).snd = _
        rw [Measure.snd_map_prodMk (hp.comp measurable_fst) (hp.comp measurable_snd),
          ← Measure.map_map hp measurable_snd]
        change π.snd.map p = _
        rw [hsnd, Measure.map_map hp heval]
        simp only [Function.comp_def, p, τ, Fin.snoc_castSucc, OrderIso.apply_symm_apply]
      · have hm := (measurableSet_le' : MeasurableSet {p : (F → ℝ) × (F → ℝ) | p.1 ≤ p.2})
        apply (ae_map_iff (hp.prodMap hp).aemeasurable hm).2
        filter_upwards [horder] with q hq
        exact fun d => hq (e.symm d))
  -- The full coupling is ordered at every time, so bounded Borel tests can be integrated.
  intro F hF
  obtain ⟨C, hC⟩ := hF.2.1
  have hbound : ∀ X, ‖F X‖ ≤ C := fun X => (Real.norm_eq_abs _).trans_le (hC X)
  have hQF : Integrable F Q.toMeasure :=
    Integrable.of_bound hF.1.aestronglyMeasurable C (ae_of_all _ hbound)
  have hRF : Integrable F R.toMeasure :=
    Integrable.of_bound hF.1.aestronglyMeasurable C (ae_of_all _ hbound)
  refine ⟨hQF, hRF, ?_⟩
  change Γ.map Prod.fst = Q.toMeasure at hΓfst
  change Γ.map Prod.snd = R.toMeasure at hΓsnd
  rw [← hΓfst] at hQF ⊢
  rw [← hΓsnd] at hRF ⊢
  rw [integral_map measurable_fst.aemeasurable hQF.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hRF.aestronglyMeasurable]
  apply integral_mono_ae (hQF.comp_measurable measurable_fst) (hRF.comp_measurable measurable_snd)
  filter_upwards [hΓorder] with p hp using hF.2.2 p.1 p.2 hp

/-- The five signed CDRP backward path comparisons of `lm:Q-mono` hold on one event.
The one-time comparisons use `busemann_backward_kernel_order_provider`; shared-quantile
induction and the dense-time extension supply the details of the finite-dimensional
argument in `lm:Q-mono`. -/
theorem backward_polymer_stochastic_order_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ t y v lam mu : ℝ, v ≤ y → lam < mu →
      ∀ Qlm Qlp Qmm Qmp Qvm Qvp : BackwardPolymerLaw t,
        is_backward_polymer (Z ω) (B ω) lam .minus t y Qlm →
        is_backward_polymer (Z ω) (B ω) lam .plus t y Qlp →
        is_backward_polymer (Z ω) (B ω) mu .minus t y Qmm →
        is_backward_polymer (Z ω) (B ω) mu .plus t y Qmp →
        is_backward_polymer (Z ω) (B ω) lam .minus t v Qvm →
        is_backward_polymer (Z ω) (B ω) lam .plus t v Qvp →
          backward_polymer_stoch_le t Qlm Qlp ∧
          backward_polymer_stoch_le t Qlp Qmm ∧
          backward_polymer_stoch_le t Qmm Qmp ∧
          backward_polymer_stoch_le t Qvp Qlp ∧
          backward_polymer_stoch_le t Qvm Qlm := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨A, hAm, hAone, hA⟩ :=
    busemann_backward_kernel_order_provider ι P W hW hrecall Z hZ B hB
  have hpos := GreensCDRP.isRnField_ae_positive _ P.1 W hW Z hZ
  -- Work on one event for the kernel order and Green positivity.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩
  have hAae : ∀ᵐ ω ∂Pc, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).mpr hAone
  obtain ⟨N, hNsub, hNm, hNzero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hAae.and hpos))
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro ω hω t y v lam mu hvy hlm Qlm Qlp Qmm Qmp Qvm Qvp hQlm hQlp hQmm hQmp hQvm hQvp
  obtain ⟨hωA, hωpos⟩ := not_not.mp (fun hbad => hω (hNsub hbad))
  have hz (r w s x : ℝ) (hrs : r < s) : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 r w s x hrs :=
    (GreensCDRP.segment_green_pos _ _ _ _ _ _ hrs (hωpos r w s x 1 hrs.le)).le
  -- Use the unique underlying density measure at each root for all the CDF comparisons.
  have hex (l : ℝ) (sg : BusemannSign) (r s : ℝ) (hrs : r < s) (w : ℝ) :
      ∃ Q : ProbabilityMeasure ℝ, is_busemann_backward_kernel (Z ω) (B ω) l sg r s hrs w Q := by
    obtain ⟨Lm, Lp, _, _, _, _, hLm, hLp, _, _, _, _, _⟩ :=
      hA ω hωA r s hrs w w l (l + 1) le_rfl (lt_add_one l)
    cases sg
    · exact ⟨Lm, hLm⟩
    · exact ⟨Lp, hLp⟩
  choose K hK using hex
  have heq (l : ℝ) (sg : BusemannSign) (r s : ℝ) (hrs : r < s) (w : ℝ) (L : ProbabilityMeasure ℝ)
      (hL : is_busemann_backward_kernel (Z ω) (B ω) l sg r s hrs w L) :
      L.toMeasure = (K l sg r s hrs w).toMeasure :=
    hL.2.trans (hK l sg r s hrs w).2.symm
  have hterminal (l : ℝ) (sg : BusemannSign) (r s : ℝ) (hrs : r < s) (a d : ℝ)
      (had : a ≤ d) (u : ℝ) : cdf (K l sg r s hrs d).toMeasure u ≤ cdf (K l sg r s hrs a).toMeasure u := by
    obtain ⟨Lm, Lp, _, _, Um, Up, hLm, hLp, _, _, hUm, hUp, ho⟩ :=
      hA ω hωA r s hrs a d l (l + 1) had (lt_add_one l)
    cases sg
    · simpa only [heq _ _ _ _ _ _ _ hLm, heq _ _ _ _ _ _ _ hUm] using (ho u).2.2.2.1
    · simpa only [heq _ _ _ _ _ _ _ hLp, heq _ _ _ _ _ _ _ hUp] using (ho u).2.2.2.2
  have hsigned (l : ℝ) (r s : ℝ) (hrs : r < s) (a u : ℝ) :
      cdf (K l .plus r s hrs a).toMeasure u ≤ cdf (K l .minus r s hrs a).toMeasure u := by
    obtain ⟨Lm, Lp, _, _, _, _, hLm, hLp, _, _, _, _, ho⟩ :=
      hA ω hωA r s hrs a a l (l + 1) le_rfl (lt_add_one l)
    simpa only [heq _ _ _ _ _ _ _ hLm, heq _ _ _ _ _ _ _ hLp] using (ho u).2.2.1
  have hslope (r s : ℝ) (hrs : r < s) (a u : ℝ) :
      cdf (K mu .minus r s hrs a).toMeasure u ≤ cdf (K lam .plus r s hrs a).toMeasure u := by
    obtain ⟨_, Lp, Um, _, _, _, _, hLp, hUm, _, _, _, ho⟩ :=
      hA ω hωA r s hrs a a lam mu le_rfl hlm
    simpa only [heq _ _ _ _ _ _ _ hLp, heq _ _ _ _ _ _ _ hUm] using (ho u).2.1
  -- Compare at the same root first, then move the upper transition to the larger root.
  have compare (l m : ℝ) (sg sd : BusemannSign) (a d : ℝ) (had : a ≤ d)
      (L U : BackwardPolymerLaw t)
      (hL : is_backward_polymer (Z ω) (B ω) l sg t a L)
      (hU : is_backward_polymer (Z ω) (B ω) m sd t d U)
      (h : ∀ (r s : ℝ) (hrs : r < s) (w u : ℝ),
        cdf (K m sd r s hrs w).toMeasure u ≤ cdf (K l sg r s hrs w).toMeasure u) :
      backward_polymer_stoch_le t L U := by
    apply backward_stoch_le_of_ordered_meshes t L U
    apply ordered_backward_mesh (Z ω) (B ω) hz l m sg sd t a d had L U hL hU
    intro r s hrs p q hpq
    exact ⟨K l sg r s hrs p, K m sd r s hrs q, hK l sg r s hrs p, hK m sd r s hrs q,
      fun u => (hterminal m sd r s hrs p q hpq u).trans (h r s hrs p u)⟩
  exact ⟨compare lam lam .minus .plus y y le_rfl Qlm Qlp hQlm hQlp (hsigned lam),
    compare lam mu .plus .minus y y le_rfl Qlp Qmm hQlp hQmm hslope,
    compare mu mu .minus .plus y y le_rfl Qmm Qmp hQmm hQmp (hsigned mu),
    compare lam lam .plus .plus v y hvy Qvp Qlp hQvp hQlp (fun _ _ _ _ _ => le_rfl),
    compare lam lam .minus .minus v y hvy Qvm Qlm hQvm hQlm (fun _ _ _ _ _ => le_rfl)⟩

end KPZErgodicity

end
