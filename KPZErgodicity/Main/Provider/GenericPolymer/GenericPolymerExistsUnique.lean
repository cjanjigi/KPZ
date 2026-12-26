module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerDensity
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import GreensCDRP.Topology.CICM.Measure
public import PathLaws.Measure.FiniteEvaluationExt
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUniqueAux
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.BackwardPolymer.ContinuousWindowGluing
public import KPZErgodicity.Main.BackwardPolymer.WindowConsistency
public import KPZErgodicity.Main.BackwardPolymer.WindowHolder
public import GreensCDRP.Polymer.OneSidedConditioningAux
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

universe u

open MeasureTheory Filter GreensCDRP
open scoped ENNReal NNReal

namespace KPZErgodicity

/-- Recovery and cocycle additivity normalize the generic one-step density,
with its integrability, as in `NEBus245` and `sem-pol.a`. -/
theorem genericPolymerDensity_normalized_of_recovery
    (γ : AppendixCExtension.Gamma)
    (hadd : ∀ r x s y t z : ℝ,
      genericCocycle γ r x s y + genericCocycle γ s y t z =
        genericCocycle γ r x t z)
    (hrec : ∀ (s x r t y : ℝ) (hrt : r < t),
      Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
      Real.exp (genericCocycle γ s x t y) =
        ∫ z, genericRecoveryIntegrand γ s x r t y hrt z)
    (r s : ℝ) (hrs : r < s) (x : ℝ) :
    Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
      (∫ z, genericPolymerDensity γ r s hrs z x) = 1 := by
  -- The cocycle vanishes on the diagonal.
  have hzero : genericCocycle γ s x s x = 0 := by
    have h := hadd s x s x s x
    linarith
  -- Recovery at the terminal point gives both integrability and total mass one.
  have h := hrec s x r s x hrs
  refine ⟨h.1, ?_⟩
  simpa [genericPolymerDensity, hzero] using h.2.symm

private theorem backwardPolymerLaw_eq_of_mesh_map_eq {t : ℝ} (Q R : BackwardPolymerLaw t)
    (hmesh : ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t), StrictMono τ →
      (τ (Fin.last n)).1 = t →
      Q.toMeasure.map (fun X (i : Fin n) => X (τ i.castSucc)) =
        R.toMeasure.map (fun X (i : Fin n) => X (τ i.castSucc))) : Q = R := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  let D : Set (Set.Iic t) := {s | s.1 < t}
  have hD : Dense D := by
    intro x
    rw [closure_subtype]
    have heq : ((↑) : Set.Iic t → ℝ) '' D = Set.Iio t := by
      ext a
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro ha
        exact ⟨⟨a, le_of_lt ha⟩, ha, rfl⟩
    rw [heq, closure_Iio]
    exact x.2
  let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
  -- Strictly earlier evaluations determine continuous paths, including at the endpoint.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense Q.toMeasure R.toMeasure D hD
  intro F
  -- Sort the finite evaluations and append the endpoint to form a strict mesh.
  let e := F.orderIsoOfFin rfl
  let τ : Fin (F.card + 1) → Set.Iic t := Fin.snoc (fun i => (e i).1.1) ⟨t, le_rfl⟩
  have hτ : StrictMono τ := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij; exact (lt_irrefl _ hij).elim
      · intro hij
        simp only [τ, Fin.snoc_castSucc, Fin.snoc_last]
        change (e i).1.1.1 < t
        exact (e i).1.2
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij
        have := Fin.le_last j.castSucc
        omega
      · intro hij
        simpa [τ] using e.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hlast : (τ (Fin.last F.card)).1 = t := by simp [τ]
  have hm := hmesh F.card τ hτ hlast
  -- Measurably reindex the mesh evaluations by the original finite set.
  let p : (Fin F.card → ℝ) → (F → ℝ) := fun u x => u (e.symm x)
  have hp : Measurable p := Measurable.of_eval fun x => measurable_pi_apply (e.symm x)
  have heval : Measurable (fun X : BackwardPolymerPath t => fun i : Fin F.card => X (τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hmap := congrArg (Measure.map p) hm
  rw [Measure.map_map hp heval, Measure.map_map hp heval] at hmap
  simpa only [Function.comp_def, p, τ, Fin.snoc_castSucc, OrderIso.apply_symm_apply] using hmap

/-- The common mesh densities determine the generic polymer law, by the dense
evaluation argument in `sem-pol.a` and `backwardPolymer_unique`. -/
theorem genericPolymer_unique (γ : AppendixCExtension.Gamma) (t y : ℝ)
    (Q R : BackwardPolymerLaw t)
    (hQ : is_generic_polymer γ t y Q) (hR : is_generic_polymer γ t y R) : Q = R := by
  apply backwardPolymerLaw_eq_of_mesh_map_eq Q R
  intro n τ hτ ht
  exact (hQ.2 n τ hτ ht).trans (hR.2 n τ hτ ht).symm

/-- The ICM boundary for each generic profile is supplied by
`GreensCDRP.cicm_withDensity_mem_icm`, as required in `sem-pol.a`. -/
theorem genericProfile_boundary_mem_icm (γ : AppendixCExtension.Gamma) (r : ℝ)
    (hprofile : genericProfile γ r ∈ GreensCDRP.cicm) :
    volume.withDensity (fun x => ENNReal.ofReal (genericProfile γ r x)) ∈
      GreensCDRP.icm := by
  exact GreensCDRP.cicm_withDensity_mem_icm ⟨genericProfile γ r, hprofile⟩

/-- A generic family is unique once its mesh laws exist, by
`genericPolymer_unique` (`NEBus245`). -/
theorem genericPolymerFamily_unique (γ : AppendixCExtension.Gamma)
    (Q R : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (hR : is_generic_polymer_family γ R) : Q = R := by
  funext t y
  exact genericPolymer_unique γ t y (Q t y) (R t y) (hQ t y) (hR t y)

-- The mesh exponent is the displacement of one anchored cocycle profile.
private theorem genericMeshDensity_eq (γ : AppendixCExtension.Gamma)
    (hadd : ∀ r x s y t z : ℝ,
      genericCocycle γ r x s y + genericCocycle γ s y t z =
        genericCocycle γ r x t z)
    (r t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (hr : (τ 0).1 = r) (ht : (τ (Fin.last n)).1 = t) (u : Fin n → ℝ) :
    genericPolymerMeshDensity γ t y n τ hτ u =
      (∏ i : Fin n, genericGreen γ (τ i.castSucc).1 (Fin.snoc (α := fun _ => ℝ) u y i.castSucc)
        (τ i.succ).1 (Fin.snoc (α := fun _ => ℝ) u y i.succ) (hτ Fin.castSucc_lt_succ)) *
      (Real.exp (genericCocycle γ r 0 r (Fin.snoc (α := fun _ => ℝ) u y 0)) /
        Real.exp (genericCocycle γ r 0 t y)) := by
  let a (i : Fin (n + 1)) := genericCocycle γ r 0 (τ i).1 (Fin.snoc (α := fun _ => ℝ) u y i)
  have hstep (i : Fin n) :
      genericCocycle γ (τ i.succ).1 (Fin.snoc (α := fun _ => ℝ) u y i.succ)
        (τ i.castSucc).1 (Fin.snoc (α := fun _ => ℝ) u y i.castSucc) = a i.castSucc - a i.succ :=
    eq_sub_of_add_eq (add_comm _ _ |>.trans (hadd _ _ _ _ _ _))
  have hsum : (∑ i : Fin n, (a i.castSucc - a i.succ)) = a 0 - a (Fin.last n) := by
    rw [Finset.sum_sub_distrib]
    have he := (Fin.sum_univ_castSucc a).symm.trans (Fin.sum_univ_succ a)
    linarith
  simp only [genericPolymerMeshDensity, genericPolymerDensity, genericRecoveryIntegrand,
    Finset.prod_mul_distrib, hstep]
  rw [← Real.exp_sum, hsum, Real.exp_sub]
  simp only [a, hr, ht, Fin.snoc_last]

private theorem window_mesh_of_recovery
    (γ : AppendixCExtension.Gamma) (z : NormalizedGreenFunction)
    (hadd : ∀ r x s y t z : ℝ,
      genericCocycle γ r x s y + genericCocycle γ s y t z =
        genericCocycle γ r x t z)
    (r t y : ℝ) (hrt : r < t)
    (hgreen : ∀ (a x b v : ℝ), r ≤ a → ∀ hab : a < b,
      greenFunction z 1 a x b v hab = genericGreen γ a x b v hab)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    (hrec : Integrable (genericRecoveryIntegrand γ r 0 r t y hrt) ∧
      Real.exp (genericCocycle γ r 0 t y) = ∫ x, genericRecoveryIntegrand γ r 0 r t y hrt x)
    (hprofile : genericProfile γ r ∈ cicm)
    (L : PathLaw r t) (k : ℕ) (τ : Fin (k + 2) → Set.Icc r t) (hτ : StrictMono τ)
    (hr : (τ 0).1 = r) (ht : (τ (Fin.last (k + 1))).1 = t)
    (hgrid : ∃ hPair hp hf hField hStep,
      L.toMeasure.map (pathGrid τ) =
        m2mFiniteDimLaw z 1 r t hrt (volume.withDensity (fun x =>
          ENNReal.ofReal (genericProfile γ r x))) (Measure.dirac y)
          hPair τ hτ hr ht hp hf hField hStep) :
    let σ : Fin (k + 2) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
    have hσ : StrictMono σ := fun _ _ hij => hτ hij
    L.toMeasure.map (fun X i => X (τ i.castSucc)) =
      volume.withDensity (fun u =>
        ENNReal.ofReal (genericPolymerMeshDensity γ t y (k + 1) σ hσ u)) := by
  intro σ hσ
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (genericProfile γ r x)
  let μ := volume.withDensity F
  have hμ := genericProfile_boundary_mem_icm γ r hprofile
  let : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hμ)
  obtain ⟨hPair, hp, hf, hField, hStep, hgrid⟩ := hgrid
  have hF : Measurable F := by
    unfold F genericProfile genericCocycle
    exact (γ.2.continuous.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))).exp.ennreal_ofReal
  -- Recovery identifies the terminal partition of the finite polymer.
  have hD : measureToMeasurePartitionFunction z 1 r t hrt μ (Measure.dirac y) =
      ENNReal.ofReal (Real.exp (genericCocycle γ r 0 t y)) := by
    rw [measureToMeasurePartitionFunction, lintegral_dirac,
      hrec.2, ofReal_integral_eq_lintegral_ofReal hrec.1]
    · unfold superposition μ
      rw [lintegral_withDensity_eq_lintegral_mul _ hF]
      · apply lintegral_congr
        intro x
        change F x * ENNReal.ofReal (greenFunction z 1 r x t y hrt) = _
        rw [hgreen r x t y le_rfl hrt, genericRecoveryIntegrand, ENNReal.ofReal_mul
          (hpos r t hrt x y).le, mul_comm]
        rfl
      · exact (measurable_segment_green z 1 r t hrt id (fun _ => y)
          measurable_id measurable_const).ennreal_ofReal
    · exact Eventually.of_forall fun x => mul_nonneg (hpos r t hrt x y).le (Real.exp_pos _).le
  -- Use the companion endpoint-inclusive grid test, then evaluate its terminal Dirac.
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  let init : (Fin (k + 2) → ℝ) → (Fin (k + 1) → ℝ) := fun q i => q i.castSucc
  have hinit : Measurable init := Measurable.of_eval fun _ => measurable_pi_apply _
  have heval : Measurable (fun (X : GreensCDRP.Path r t) (i : Fin (k + 1)) => X (τ i.castSucc)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  rw [lintegral_map hH heval]
  change (∫⁻ X, (H ∘ init) (pathGrid τ X) ∂L.toMeasure) = _
  rw [m2m_grid_lintegral_local z 1 r t hrt μ (Measure.dirac y) hPair L τ hτ hr ht
    ⟨hp, hf, hField, hStep, hgrid⟩ (H ∘ init) (hH.comp hinit)]
  have hinitSnoc (u : Fin (k + 1) → ℝ) :
      (H ∘ init) (Fin.snoc (α := fun _ => ℝ) u y) = H u := by
    simp only [Function.comp_apply, init, Fin.snoc_castSucc]
  simp only [lintegral_dirac, hD, Fin.cons_snoc_eq_snoc_cons, hinitSnoc]
  -- Move the density of the initial boundary into the same Lebesgue product.
  let g (u : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal (∏ i : Fin (k + 1), greenFunction z 1 (τ i.castSucc).1
      (Fin.snoc (α := fun _ => ℝ) u y i.castSucc) (τ i.succ).1 (Fin.snoc (α := fun _ => ℝ) u y i.succ) (hτ Fin.castSucc_lt_succ)) /
        ENNReal.ofReal (Real.exp (genericCocycle γ r 0 t y))) * H u
  let D : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (genericPolymerMeshDensity γ t y (k + 1) σ hσ u)
  have hDm : Measurable D := (measurable_genericMeshDensity γ t y _ σ hσ).ennreal_ofReal
  have hg : Measurable g := by
    have hsnoc : Measurable (fun u : Fin (k + 1) → ℝ => Fin.snoc (α := fun _ => ℝ) u y) :=
      (Continuous.finSnoc (A := fun _ => ℝ) continuous_id continuous_const).measurable
    exact ((Finset.measurable_prod _ fun i _ =>
      measurable_segment_green z 1 _ _ _ _ _ ((measurable_pi_apply _).comp hsnoc)
        ((measurable_pi_apply _).comp hsnoc)).ennreal_ofReal.div_const _).mul hH
  change (∫⁻ x, ∫⁻ w : Fin k → ℝ, g (Fin.cons x w) ∂volume ∂μ) =
    ∫⁻ u, H u ∂(volume.withDensity D)
  rw [lintegral_withDensity_eq_lintegral_mul _ hDm hH]
  have hweight (u : Fin (k + 1) → ℝ) : F (u 0) * g u = D u * H u := by
    -- Cocycle additivity telescopes the step factors and cancels the partition.
    dsimp only [F, g, D]
    simp_rw [hgreen _ _ _ _ (τ _).2.1]
    rw [genericMeshDensity_eq γ hadd r t y _ σ hσ hr ht]
    simp only [σ]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hpos _ _ _ _ _).le),
      ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    have hzero : Fin.snoc (α := fun _ => ℝ) u y 0 = u 0 := by
      exact Fin.snoc_apply_zero (α := fun _ => ℝ) y u
    rw [hzero]
    simp only [genericProfile, div_eq_mul_inv]
    ac_rfl
  have hcons : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst (fun j => ?_) i
    simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hF]
  · change _ = ∫⁻ u, (D u * H u) ∂Measure.pi (fun _ => volume)
    rw [show (fun _ : Fin (k + 1) => (volume : Measure ℝ)) =
      Fin.cons volume (fun _ : Fin k => volume) from
        funext fun i => Fin.cases rfl (fun _ => rfl) i,
      lintegral_prepend_coordinate _ _ _ (show Measurable (fun u => D u * H u) from hDm.mul hH)]
    simp_rw [← hweight, Fin.cons_zero]
    have hm : Measurable (fun p : ℝ × (Fin k → ℝ) => F p.1 * g (Fin.cons p.1 p.2)) :=
      (hF.comp measurable_fst).mul (hg.comp hcons)
    calc
      _ = ∫⁻ x, ∫⁻ w : Fin k → ℝ, F x * g (Fin.cons x w) := by
        exact lintegral_congr fun x =>
          (lintegral_const_mul (F x) (hg.comp (hcons.comp
            ((measurable_const (a := x)).prodMk measurable_id)))).symm
      _ = _ := (lintegral_prod _ hm.aemeasurable).symm.trans
        (lintegral_prod_symm _ hm.aemeasurable)
  · exact Measurable.lintegral_prod_right (hg.comp hcons)

private theorem window_mesh_of_submesh
    (γ : AppendixCExtension.Gamma) {r t : ℝ} (hrt : r < t) (y : ℝ)
    (hnorm : ∀ (a b : ℝ) (hab : a < b) (v : ℝ),
      Integrable (fun x => genericPolymerDensity γ a b hab x v) ∧
      (∫ x, genericPolymerDensity γ a b hab x v) = 1)
    (hck : ∀ (a x b c v : ℝ) (hab : a < b) (hbc : b < c),
      Integrable (fun w =>
        genericPolymerDensity γ b c hbc w v * genericPolymerDensity γ a b hab x w) ∧
      genericPolymerDensity γ a c (hab.trans hbc) x v =
        ∫ w, genericPolymerDensity γ b c hbc w v * genericPolymerDensity γ a b hab x w)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    (L : PathLaw r t)
    (hL : ∀ (k : ℕ) (σ : Fin (k + 2) → Set.Icc r t) (hσ : StrictMono σ),
      (σ 0).1 = r → (σ (Fin.last (k + 1))).1 = t →
      let σ' : Fin (k + 2) → Set.Iic t := fun i => ⟨(σ i).1, (σ i).2.2⟩
      have hσ' : StrictMono σ' := fun _ _ hij => hσ hij
      L.toMeasure.map (fun X i => X (σ i.castSucc)) =
        volume.withDensity (fun u => ENNReal.ofReal
          (genericPolymerMeshDensity γ t y (k + 1) σ' hσ' u)))
    (n : ℕ) (τ : Fin (n + 1) → Set.Icc r t) (hτ : StrictMono τ)
    (ht : (τ (Fin.last n)).1 = t) :
    let τ' : Fin (n + 1) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
    have hτ' : StrictMono τ' := fun _ _ hij => hτ hij
    L.toMeasure.map (fun X i => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n τ' hτ' u)) := by
  classical
  intro τ' hτ'
  -- Place the requested mesh in an endpoint-inclusive grid of the finite window.
  obtain ⟨k, σ, hσ, hstart, hend, hcover⟩ :=
    exists_sorted_path_grid r t hrt (Finset.univ.image τ)
  have hmem (i : Fin n) : ∃ j : Fin (k + 1), σ j.castSucc = τ i.castSucc := by
    obtain ⟨j, hj⟩ := hcover _ (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    have hjlast : j ≠ Fin.last (k + 1) := by
      intro he
      have hlt : (τ i.castSucc).1 < (τ (Fin.last n)).1 := hτ (Fin.castSucc_lt_last i)
      have htj := congrArg Subtype.val (hj.symm.trans ((congrArg σ he).trans hend))
      exact hlt.ne (htj.trans ht.symm)
    exact ⟨j.castPred hjlast, by rwa [Fin.castSucc_castPred]⟩
  choose j hj using hmem
  have hjmono : StrictMono j := by
    intro a b hab
    apply Fin.castSucc_lt_castSucc_iff.mp
    apply hσ.lt_iff_lt.mp
    rw [hj, hj]
    exact hτ (Fin.castSucc_lt_castSucc_iff.mpr hab)
  let ι := OrderEmbedding.ofStrictMono j hjmono
  let σ' : Fin (k + 2) → Set.Iic t := fun i => ⟨(σ i).1, (σ i).2.2⟩
  have hσ' : StrictMono σ' := fun _ _ hij => hσ hij
  have hproj := genericPolymerMesh_map_submesh γ hnorm hck hpos y σ' hσ' τ' hτ' ι
    (fun i => Subtype.ext (congrArg (fun a : Set.Icc r t => a.1) (hj i)))
    (Subtype.ext ((congrArg (fun a : Set.Icc r t => a.1) hend).trans ht.symm))
  have heval : Measurable (fun (X : GreensCDRP.Path r t) (i : Fin (k + 1)) =>
      X (σ i.castSucc)) := .of_eval fun _ => ContinuousMap.measurable_eval _
  have hrestrict : Measurable (fun (q : Fin (k + 1) → ℝ) => q ∘ ι) :=
    .of_eval fun i => measurable_pi_apply (ι i)
  have hcomp : (fun (q : Fin (k + 1) → ℝ) => q ∘ ι) ∘ (fun (X : GreensCDRP.Path r t) i =>
      X (σ i.castSucc)) = (fun X i => X (τ i.castSucc)) := by
    funext X i
    exact congrArg X (hj i)
  -- Project the finite-window law using normalization and composition of the mesh densities.
  rw [← hL k σ hσ (congrArg Subtype.val hstart) (congrArg Subtype.val hend),
    Measure.map_map hrestrict heval, hcomp] at hproj
  exact hproj

private theorem window_endpoint_grid_eq {r t y : ℝ} (hrt : r < t)
    {μ ν : Measure (GreensCDRP.Path r t)}
    (hμ : ∀ᵐ X ∂μ, X ⟨t, hrt.le, le_rfl⟩ = y)
    (hν : ∀ᵐ X ∂ν, X ⟨t, hrt.le, le_rfl⟩ = y)
    (k : ℕ) (τ : Fin (k + 2) → Set.Icc r t)
    (ht : (τ (Fin.last (k + 1))).1 = t)
    (hmesh : μ.map (fun X i => X (τ i.castSucc) : _ → Fin (k + 1) → ℝ) =
      ν.map (fun X i => X (τ i.castSucc))) :
    μ.map (pathGrid τ) = ν.map (pathGrid τ) := by
  let g (X : GreensCDRP.Path r t) (i : Fin (k + 1)) := X (τ i.castSucc)
  let snoc (u : Fin (k + 1) → ℝ) := Fin.snoc (α := fun _ => ℝ) u y
  have hsnoc : Measurable snoc :=
    (Continuous.finSnoc (A := fun _ => ℝ) continuous_id continuous_const).measurable
  have hg : Measurable g := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have heq (X : GreensCDRP.Path r t) (hX : X ⟨t, hrt.le, le_rfl⟩ = y) :
      pathGrid τ X = snoc (g X) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [pathGrid, snoc, Fin.snoc_last, show τ (Fin.last (k + 1)) =
        ⟨t, hrt.le, le_rfl⟩ from Subtype.ext ht] using hX
    · simp only [pathGrid, snoc, Fin.snoc_castSucc, g]
  rw [Measure.map_congr (hμ.mono heq), Measure.map_congr (hν.mono heq)]
  change μ.map (snoc ∘ g) = ν.map (snoc ∘ g)
  rw [← Measure.map_map hsnoc hg, ← Measure.map_map hsnoc hg]
  exact congrArg (Measure.map snoc) hmesh

private def IsGenericPolymerWindow (γ : AppendixCExtension.Gamma)
    (r t y : ℝ) (hrt : r < t) (L : PathLaw r t) : Prop :=
  (∀ᵐ X ∂L.toMeasure, X ⟨t, hrt.le, le_rfl⟩ = y) ∧
  (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2), L.toMeasure {X | pathHolderSeminorm η X < ⊤} = 1) ∧
  ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Icc r t) (hτ : StrictMono τ),
    (τ (Fin.last n)).1 = t →
    let σ : Fin (n + 1) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
    have hσ : StrictMono σ := fun _ _ hij => hτ hij
    L.toMeasure.map (fun X i => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n σ hσ u))

private theorem generic_window_consistency
    (γ : AppendixCExtension.Gamma) (t y : ℝ)
    (L : ∀ r : ℝ, r < t → PathLaw r t)
    (hL : ∀ (r : ℝ) (hr : r < t), IsGenericPolymerWindow γ r t y hr (L r hr))
    (r s : ℝ) (hr : r < t) (hs : s < t) (hrs : r ≤ s) :
    Measure.map (restrictPath hrs le_rfl) (L r hr).toMeasure = (L s hs).toMeasure := by
  -- Both laws have the same pin and the same mesh marginals in the shorter window.
  have hres := measurable_restrictPath hrs (le_refl t)
  let : IsProbabilityMeasure ((L r hr).toMeasure.map (restrictPath hrs le_rfl)) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).mpr inferInstance
  apply window_law_eq_of_sorted_grids hs
  intro k τ hτ _ hend
  have hpin : ∀ᵐ X ∂(L r hr).toMeasure.map (restrictPath hrs le_rfl),
      X ⟨t, hs.le, le_rfl⟩ = y :=
    (ae_map_iff hres.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr (hL r hr).1
  apply window_endpoint_grid_eq hs hpin (hL s hs).1 k τ hend
  let σ : Fin (k + 2) → Set.Icc r t := fun i => ⟨(τ i).1, hrs.trans (τ i).2.1, (τ i).2.2⟩
  have hσ : StrictMono σ := fun _ _ hij => hτ hij
  have heval : Measurable (fun (X : GreensCDRP.Path s t) (i : Fin (k + 1)) =>
      X (τ i.castSucc)) := .of_eval fun _ => ContinuousMap.measurable_eval _
  rw [Measure.map_map heval hres]
  exact ((hL r hr).2.2 (k + 1) σ hσ hend).trans ((hL s hs).2.2 (k + 1) τ hτ hend).symm

private theorem measurable_backward_window (r t : ℝ) :
    Measurable (backwardPolymerWindow r t) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

private theorem is_generic_polymer_of_windows
    (γ : AppendixCExtension.Gamma) (t y : ℝ) (Q : BackwardPolymerLaw t)
    (L : ∀ r : ℝ, r < t → PathLaw r t)
    (hL : ∀ (r : ℝ) (hr : r < t), IsGenericPolymerWindow γ r t y hr (L r hr))
    (hQ : ∀ (r : ℝ) (hr : r < t), backwardPolymerWindowLaw r t Q = L r hr) :
    is_generic_polymer γ t y Q := by
  constructor
  · -- The terminal pin transfers back along any window restriction.
    let r := t - 1
    have hr : r < t := by dsimp [r]; linarith
    have hpin := (hL r hr).1
    rw [← hQ r hr, backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map] at hpin
    exact (ae_map_iff (measurable_backward_window r t).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mp hpin
  · intro n τ hτ ht
    -- All observations of this mesh lie in a single finite window.
    let r := (τ 0).1 - 1
    have hr₀ : r < (τ 0).1 := sub_lt_self _ zero_lt_one
    have hr : r < t := hr₀.trans_le (τ 0).2
    let σ : Fin (n + 1) → Set.Icc r t :=
      fun i => ⟨(τ i).1, hr₀.le.trans (hτ.monotone (Fin.zero_le i)), (τ i).2⟩
    have hσ : StrictMono σ := fun _ _ hij => hτ hij
    have hm := (hL r hr).2.2 n σ hσ ht
    have heval : Measurable (fun (X : GreensCDRP.Path r t) (i : Fin n) =>
        X (σ i.castSucc)) := .of_eval fun _ => ContinuousMap.measurable_eval _
    rw [← hQ r hr, backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map heval (measurable_backward_window r t)] at hm
    exact hm

/-- Existence, uniqueness and local Hölder support of the generic backward
polymer on one environment event (`NEBus245` and `sem-pol.a`).
The recovery, additivity, positivity and profile premises are supplied by
`stationary_extension_properties_provider` (KM-PROVE-MAIN-EXTENSION). -/
theorem generic_polymer_exists_unique_provider_of_deps
    (h_stationary_extension_properties_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (_hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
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
        Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
      (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
        Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
        (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
          ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X := by
  classical
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨E, hEm, hEone, hE⟩ :=
    (h_stationary_extension_properties_provider M P hP ν hν).1
  -- A countable sequence of earlier restarts handles all real window starts.
  have hRest := ae_all_iff.mpr (fun n : ℕ => genericPolymer_restart_windows_ae M P ν hν (-(n : ℝ)))
  have hEae : ∀ᵐ γ ∂ν, γ ∈ E := (mem_ae_iff_prob_eq_one hEm).mpr hEone
  have hgood := hEae.and hRest
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro γ hγ
  have hg := not_not.mp (fun hb => hγ (hNsub hb))
  obtain ⟨hγE, hγRest⟩ := hg
  obtain ⟨hpos, hadd, hrec, hprofile⟩ := hE γ hγE
  have hnorm := genericPolymerDensity_normalized_of_recovery γ hadd hrec
  -- Transfer all three links of the composition identity from one earlier restart.
  have hck (r x s t y : ℝ) (hrs : r < s) (hst : s < t) :
      Integrable (fun w =>
        genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w) ∧
      genericPolymerDensity γ r t (hrs.trans hst) x y =
        ∫ w, genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hnr : -(n : ℝ) ≤ r := by linarith
    obtain ⟨z, _, hz, heq⟩ := hγRest n
    exact genericPolymerDensity_chapmanKolmogorov γ z hz hadd r x s t y hrs hst
      (fun a u b v hra hab => heq a u b v (hnr.trans hra) hab)
  have hwindow (t y r : ℝ) (hrt : r < t) :
      ∃ L : PathLaw r t, IsGenericPolymerWindow γ r t y hrt L := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hnr : -(n : ℝ) ≤ r := by linarith
    obtain ⟨z, hw, _, heq⟩ := hγRest n
    -- The matching Green field supplies the finite law for the same boundary profile.
    let μ := volume.withDensity (fun x => ENNReal.ofReal (genericProfile γ r x))
    have hμ := genericProfile_boundary_mem_icm γ r (hprofile r).1
    obtain ⟨L, hp, hH, hm⟩ := hw r t hrt ⟨μ, hμ⟩ y
    refine ⟨L, hp, hH, window_mesh_of_submesh γ hrt y hnorm hck hpos L ?_⟩
    intro k τ hτ hr ht
    exact window_mesh_of_recovery γ z hadd r t y hrt
      (fun a x b v hra hab => heq a x b v (hnr.trans hra) hab)
      hpos (hrec r 0 r t y hrt) (hprofile r).1 L k τ hτ hr ht (hm k τ hτ hr ht)
  -- Glue the compatible continuous windows and keep their Hölder support.
  have hroot (t y : ℝ) : ∃ Q : BackwardPolymerLaw t, is_generic_polymer γ t y Q ∧
      ∀ (α : ℝ≥0), 0 < α → α < 1 / 2 →
        ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X := by
    choose L hL using hwindow t y
    obtain ⟨Q, hQ⟩ := (existsUnique_backwardPolymerLaw_of_consistent_windows t L
      (generic_window_consistency γ t y L hL)).exists
    refine ⟨Q, is_generic_polymer_of_windows γ t y Q L hL hQ, ?_⟩
    intro α ha hb
    apply backwardPolymer_window_holder_support t α Q ha hb
    intro r hr
    rw [hQ r hr]
    apply (hL r hr).2.1
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  choose Q hQ using hroot
  have hfamily : is_generic_polymer_family γ Q := fun t y => (hQ t y).1
  -- Mesh uniqueness identifies every admissible family on this same event.
  refine ⟨⟨Q, hfamily, fun R hR => genericPolymerFamily_unique γ R Q hR hfamily⟩,
    hnorm, ?_⟩
  intro R hR t y α ha hb
  rw [genericPolymerFamily_unique γ R Q hR hfamily]
  exact (hQ t y).2 α ha hb

/-- The generic backward polymer exists uniquely, its density is normalized,
and its paths have local Hölder regularity, on one event (`NEBus245`). -/
theorem generic_polymer_exists_unique_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
      (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
        Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
        (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
          ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X := by
  exact generic_polymer_exists_unique_provider_of_deps
    stationary_extension_properties_provider M P hP ν hν

end KPZErgodicity

end
