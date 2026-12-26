module

public import KPZErgodicity.Main.BackwardPolymer.MeshTelescope
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import GreensCDRP.Polymer.GridDeletionAux
public import GreensCDRP.Polymer.InteriorGreenTest
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Order.Fin.InsertNth

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixC
open scoped ENNReal Topology

private theorem continuous_green_space (z : GreensCDRP.NormalizedGreenFunction)
    {r d : ℝ} (hrd : r < d) :
    Continuous (fun p : ℝ × ℝ => green z r p.1 d p.2 hrd) :=
  (GreensCDRP.continuous_greenFunction_strict_parameters z).comp
    (show Continuous (fun p : ℝ × ℝ =>
      (⟨(1, r, p.1, d, p.2), hrd⟩ : {q : ℝ × ℝ × ℝ × ℝ × ℝ // q.2.1 < q.2.2.2.1})) from
      Continuous.subtype_mk (by fun_prop) _)

private theorem lintegral_snoc {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ u, f u) = ∫⁻ v : Fin n → ℝ, ∫⁻ w : ℝ, f (Fin.snoc (α := fun _ => _) v w) := by
  simpa only [Fin.insertNth_last'] using
    (GreensCDRP.grid_lintegral_split (Fin.last n) f hf)

private noncomputable def meshGreen (z : GreensCDRP.NormalizedGreenFunction)
    {t : ℝ} {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (u : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i : Fin n, green z (τ i.castSucc).1 (u i.castSucc) (τ i.succ).1 (u i.succ)
    (hτ Fin.castSucc_lt_succ)

private theorem meshGreen_nonneg (z : GreensCDRP.NormalizedGreenFunction)
    (hp : ∀ (a u d v : ℝ) (h : a < d), 0 < green z a u d v h)
    {t : ℝ} {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (u : Fin (n + 1) → ℝ) : 0 ≤ meshGreen z τ hτ u :=
  Finset.prod_nonneg fun _ _ => (hp _ _ _ _ _).le

private theorem meshGreen_snoc (z : GreensCDRP.NormalizedGreenFunction)
    {t : ℝ} {n : ℕ} {τ : Fin (n + 1) → Set.Iic t} {a : Set.Iic t}
    (hτ : StrictMono τ) (ha : τ (Fin.last n) < a)
    (hσ : StrictMono (Fin.snoc (α := fun _ => _) τ a)) (v : Fin (n + 1) → ℝ) (w : ℝ) :
    meshGreen z (Fin.snoc (α := fun _ => _) τ a) hσ (Fin.snoc (α := fun _ => _) v w) =
      meshGreen z τ hτ v * green z (τ (Fin.last n)).1 (v (Fin.last n)) a.1 w ha := by
  simp only [meshGreen, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
    Fin.snoc_castSucc, Fin.snoc_last]

private theorem measurable_backward_mesh (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) {t : ℝ} (y : ℝ)
    {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (backwardPolymerMeshDensity z b lam sig t y n τ hτ) := by
  -- Each link is a continuous Green factor times a continuous cocycle factor.
  unfold backwardPolymerMeshDensity
  refine Finset.measurable_prod _ fun i _ => ?_
  have hu (j : Fin (n + 1)) : Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => _) u y j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using measurable_const
    · simpa only [Fin.snoc_castSucc] using measurable_pi_apply k
  change Measurable (fun u : Fin n → ℝ =>
    green z (τ i.castSucc).1 (Fin.snoc (α := fun _ => _) u y i.castSucc) (τ i.succ).1
      (Fin.snoc (α := fun _ => _) u y i.succ) (hτ Fin.castSucc_lt_succ) *
    Real.exp (b lam sig (((τ i.succ).1, Fin.snoc (α := fun _ => _) u y i.succ),
      ((τ i.castSucc).1, Fin.snoc (α := fun _ => _) u y i.castSucc))))
  exact ((continuous_green_space z _).measurable.comp
    ((hu i.castSucc).prodMk (hu i.succ))).mul
    ((b lam sig).continuous.measurable.comp
      ((measurable_const.prodMk (hu i.succ)).prodMk
        (measurable_const.prodMk (hu i.castSucc)))).exp

private theorem lintegral_backward_mesh (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) {t : ℝ} (y : ℝ)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q)
    {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (ht : (τ (Fin.last n)).1 = t)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (fun i => X (τ i.castSucc)) ∂Q.toMeasure) =
      ∫⁻ u, ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y n τ hτ u) * F u := by
  have heval : Measurable (fun (X : BackwardPolymerPath t) (i : Fin n) =>
      X (τ i.castSucc)) := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  rw [← lintegral_map hF heval, hQ.2 n τ hτ ht]
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_backward_mesh z b lam sig y τ hτ).ennreal_ofReal hF

private noncomputable def ratio (z : GreensCDRP.NormalizedGreenFunction)
    {r s t : ℝ} (hrs : r < s) (hst : s ≤ t) (x y u : ℝ) : ℝ :=
  green z r u s x hrs / green z r u t y (hrs.trans_le hst)

private theorem continuous_ratio (z : GreensCDRP.NormalizedGreenFunction)
    (hp : ∀ (a u d v : ℝ) (h : a < d), 0 < green z a u d v h)
    {r s t : ℝ} (hrs : r < s) (hst : s ≤ t) (x y : ℝ) :
    Continuous (ratio z hrs hst x y) :=
  ((continuous_green_space z hrs).comp (continuous_id.prodMk continuous_const)).div
    ((continuous_green_space z (hrs.trans_le hst)).comp
      (continuous_id.prodMk continuous_const)) fun u => (hp r u t y _).ne'

private theorem lintegral_ratio_mesh
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle}
    {lam : ℝ} {sig : BusemannSign} {t y : ℝ} {Q : BackwardPolymerLaw t}
    (hQ : is_backward_polymer z b lam sig t y Q)
    (hp : ∀ (a u d v : ℝ) (h : a < d), 0 < green z a u d v h)
    (htele : ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ),
    (τ (Fin.last n)).1 = t → ∀ u : Fin n → ℝ,
      backwardPolymerMeshDensity z b lam sig t y n τ hτ u =
        meshGreen z τ hτ (Fin.snoc (α := fun _ => _) u y) *
          Real.exp (b lam sig ((t, y), ((τ 0).1, Fin.snoc (α := fun _ => _) u y 0))))
    {r d s : ℝ} (hrd : r < d) (hds : d < s) (hst : s ≤ t)
    (x : ℝ)
    (hck : ∀ v : ℝ,
      Integrable (fun w => green z d w s x hds * green z r v d w hrd) ∧
      green z r v s x (hrd.trans hds) =
        ∫ w, green z d w s x hds * green z r v d w hrd)
    {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (hr : (τ (Fin.last n)).1 = r)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, ENNReal.ofReal (ratio z hds hst x y
          (X ⟨d, hds.le.trans hst⟩)) * F (fun i => X (τ i)) ∂Q.toMeasure) =
      ∫⁻ X, ENNReal.ofReal (ratio z (hrd.trans hds) hst x y
          (X ⟨r, (hrd.trans hds).le.trans hst⟩)) * F (fun i => X (τ i)) ∂Q.toMeasure := by
  let d' : Set.Iic t := ⟨d, hds.le.trans hst⟩
  let t' : Set.Iic t := ⟨t, le_rfl⟩
  let σ := Fin.snoc (α := fun _ => _) τ d'
  have hrd' : τ (Fin.last n) < d' := show (τ (Fin.last n)).1 < d by rw [hr]; exact hrd
  have hdt' : d' < t' := hds.trans_le hst
  have hrt' : τ (Fin.last n) < t' := hrd'.trans hdt'
  have hσ : StrictMono σ := by
    dsimp only [σ]
    rw [← Fin.insertNth_last']
    exact Fin.strictMono_insertNth_last hτ d' hrd'
  have hσlast : σ (Fin.last (n + 1)) < t' := by simpa only [σ, Fin.snoc_last] using hdt'
  have hσt : StrictMono (Fin.snoc (α := fun _ => _) σ t') := by
    rw [← Fin.insertNth_last']
    exact Fin.strictMono_insertNth_last hσ t' hσlast
  have hτt : StrictMono (Fin.snoc (α := fun _ => _) τ t') := by
    rw [← Fin.insertNth_last']
    exact Fin.strictMono_insertNth_last hτ t' hrt'
  let Fd := fun u : Fin (n + 2) → ℝ =>
    ENNReal.ofReal (ratio z hds hst x y (u (Fin.last (n + 1)))) * F (Fin.init u)
  let Fr := fun u : Fin (n + 1) → ℝ =>
    ENNReal.ofReal (ratio z (hrd.trans hds) hst x y (u (Fin.last n))) * F u
  have hFd : Measurable Fd :=
    ((continuous_ratio z hp hds hst x y).measurable.comp
      (measurable_pi_apply _)).ennreal_ofReal.mul
      (hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hFr : Measurable Fr :=
    ((continuous_ratio z hp (hrd.trans hds) hst x y).measurable.comp
      (measurable_pi_apply _)).ennreal_ofReal.mul hF
  -- Apply the same quenched mesh law to both meshes, with and without the later cut.
  have hd := lintegral_backward_mesh z b lam sig y Q hQ _ hσt
    (by simp only [Fin.snoc_last, t']) Fd hFd
  have he := lintegral_backward_mesh z b lam sig y Q hQ _ hτt
    (by simp only [Fin.snoc_last, t']) Fr hFr
  have hinit (X : BackwardPolymerPath t) :
      Fin.init (fun i => X (σ i)) = fun i => X (τ i) := by
    funext i
    simp only [Fin.init, σ, Fin.snoc_castSucc]
  have hlast : τ (Fin.last n) = ⟨r, (hrd.trans hds).le.trans hst⟩ := Subtype.ext hr
  simp only [Fd, Fin.snoc_castSucc, show σ (Fin.last (n + 1)) = d' from Fin.snoc_last _ _,
    hinit] at hd
  simp only [Fr, Fin.snoc_castSucc, hlast] at he
  -- Keep the earlier Green links and the telescoped cocycle weight fixed.
  let C := fun u : Fin (n + 1) → ℝ =>
    ENNReal.ofReal (meshGreen z τ hτ u * Real.exp (b lam sig ((t, y), ((τ 0).1, u 0)))) * F u
  have hleft (u : Fin (n + 1) → ℝ) (w : ℝ) :
      ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y (n + 2)
        (Fin.snoc (α := fun _ => _) σ t') hσt (Fin.snoc (α := fun _ => _) u w)) *
          (ENNReal.ofReal (ratio z hds hst x y w) * F u) =
        C u * ENNReal.ofReal
          (green z d w s x hds * green z r (u (Fin.last n)) d w hrd) := by
    rw [htele _ _ _ (by simp only [Fin.snoc_last, t']), meshGreen_snoc z hσ hσlast,
      meshGreen_snoc z hτ hrd']
    simp only [σ, Fin.snoc_last, Fin.snoc_apply_zero, d', t', hr]
    have hg := hp d w t y (hds.trans_le hst)
    dsimp only [C, ratio]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
      (meshGreen_nonneg z hp τ hτ u) (hp r _ d w hrd).le) hg.le) (Real.exp_pos _).le),
      mul_right_comm (ENNReal.ofReal _) (F u), ← ENNReal.ofReal_mul
      (mul_nonneg (meshGreen_nonneg z hp τ hτ u) (Real.exp_pos _).le)]
    congr 1
    field_simp [hg.ne']
  have hright (u : Fin (n + 1) → ℝ) :
      ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y (n + 1)
        (Fin.snoc (α := fun _ => _) τ t') hτt u) *
          (ENNReal.ofReal (ratio z (hrd.trans hds) hst x y (u (Fin.last n))) * F u) =
        C u * ENNReal.ofReal (green z r (u (Fin.last n)) s x (hrd.trans hds)) := by
    rw [htele _ _ _ (by simp only [Fin.snoc_last, t']), meshGreen_snoc z hτ hrt']
    simp only [Fin.snoc_apply_zero, t', hr]
    have hg := hp r (u (Fin.last n)) t y ((hrd.trans hds).trans_le hst)
    dsimp only [C, ratio]
    rw [← mul_assoc, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (meshGreen_nonneg z hp τ hτ u) hg.le) (Real.exp_pos _).le),
      mul_right_comm (ENNReal.ofReal _) (F u), ← ENNReal.ofReal_mul
      (mul_nonneg (meshGreen_nonneg z hp τ hτ u) (Real.exp_pos _).le)]
    congr 1
    field_simp [hg.ne']
  -- Tonelli integrates the later coordinate and Chapman–Kolmogorov collapses its two links.
  rw [hd, he]
  rw [lintegral_snoc]
  · apply lintegral_congr
    intro u
    simp only [Fin.snoc_last, Fin.init_snoc, hleft, hright]
    have hm : Measurable (fun w => green z d w s x hds * green z r (u (Fin.last n)) d w hrd) :=
      ((continuous_green_space z hds).comp (continuous_id.prodMk continuous_const)).measurable.mul
        ((continuous_green_space z hrd).comp (continuous_const.prodMk continuous_id)).measurable
    rw [lintegral_const_mul _ hm.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (hck (u (Fin.last n))).1
        (ae_of_all _ fun w => mul_nonneg (hp d w s x hds).le (hp r _ d w hrd).le),
      ← (hck (u (Fin.last n))).2]
  · exact (measurable_backward_mesh z b lam sig y _ hσt).ennreal_ofReal.mul hFd

/-- The finite-mesh calculation and its extension to the full earlier past
are steps used to prove the quotient limit in `eq:polyMG`; the mesh telescope
and Chapman–Kolmogorov identities are supplied by
`backwardPolymer_meshDensity_telescope_ae` and
`green_chapman_kolmogorov_ae`. -/
theorem backwardPolymer_greenRatio_condExp
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle}
    {lam : ℝ} {sig : BusemannSign} {t y : ℝ} {Q : BackwardPolymerLaw t}
    (hQ : is_backward_polymer z b lam sig t y Q)
    (hp : ∀ (a u d v : ℝ) (h : a < d), 0 < green z a u d v h)
    (htele : ∀ (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ),
      (τ (Fin.last n)).1 = t → ∀ u : Fin n → ℝ,
        backwardPolymerMeshDensity z b lam sig t y n τ hτ u =
          (∏ i : Fin n, GreensCDRP.sheGreen z 1
            ⟨((τ i.castSucc).1, Fin.snoc (α := fun _ => ℝ) u y i.castSucc,
              (τ i.succ).1, Fin.snoc (α := fun _ => ℝ) u y i.succ),
              hτ (Fin.castSucc_lt_succ (i := i))⟩) *
          Real.exp (b lam sig ((t, y), ((τ 0).1, Fin.snoc (α := fun _ => ℝ) u y 0))))
    {r d s : ℝ} (hrd : r < d) (hds : d < s) (hst : s ≤ t) (x : ℝ)
    (hck : ∀ v : ℝ,
      Integrable (fun w => green z d w s x hds * green z r v d w hrd) ∧
      green z r v s x (hrd.trans hds) =
        ∫ w, green z d w s x hds * green z r v d w hrd)
    (hY : Integrable (fun X : BackwardPolymerPath t =>
      green z d (X ⟨d, hds.le.trans hst⟩) s x hds /
        green z d (X ⟨d, hds.le.trans hst⟩) t y (hds.trans_le hst)) Q.toMeasure) :
    let Y := fun X : BackwardPolymerPath t => green z d (X ⟨d, hds.le.trans hst⟩) s x hds /
      green z d (X ⟨d, hds.le.trans hst⟩) t y (hds.trans_le hst)
    let M := fun X : BackwardPolymerPath t =>
      green z r (X ⟨r, (hrd.trans hds).le.trans hst⟩) s x (hrd.trans hds) /
        green z r (X ⟨r, (hrd.trans hds).le.trans hst⟩) t y ((hrd.trans hds).trans_le hst)
    Integrable M Q.toMeasure ∧
      M =ᵐ[Q.toMeasure] Q.toMeasure[Y | genericPolymerPast t r ((hrd.trans hds).le.trans hst)] := by
  classical
  intro Y M
  let hrt : r ≤ t := (hrd.trans hds).le.trans hst
  let past := fun (X : BackwardPolymerPath t) (a : Set.Iic r) => X ⟨a.1, a.2.trans hrt⟩
  have hpast : Measurable past :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hle : genericPolymerPast t r hrt ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) :=
    hpast.comap_le
  have hm : Measurable[genericPolymerPast t r hrt] M :=
    (continuous_ratio z hp (hrd.trans hds) hst x y).measurable.comp
      ((measurable_pi_apply (⟨r, le_rfl⟩ : Set.Iic r)).comp (comap_measurable past))
  have hM0 : ∀ X, 0 ≤ M X := fun X => (div_pos (hp r _ s x _) (hp r _ t y _)).le
  have hY0 : ∀ X, 0 ≤ Y X := fun X => (div_pos (hp d _ s x _) (hp d _ t y _)).le
  let μY := Q.toMeasure.withDensity (fun X => ENNReal.ofReal (Y X))
  let μM := Q.toMeasure.withDensity (fun X => ENNReal.ofReal (M X))
  let : IsFiniteMeasure μY := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hY0)).mp hY.2).ne
  -- Each cylinder is a Borel test of a strict mesh ending at the earlier cut.
  have hcyl (A : Set (Set.Iic r → ℝ)) (hA : A ∈ measurableCylinders (fun _ : Set.Iic r => ℝ)) :
      μY.map past A = μM.map past A := by
    have hAm := MeasurableSet.of_mem_measurableCylinders hA
    rw [Measure.map_apply hpast hAm, Measure.map_apply hpast hAm,
      withDensity_apply _ (hpast hAm), withDensity_apply _ (hpast hAm),
      ← lintegral_indicator (hpast hAm), ← lintegral_indicator (hpast hAm)]
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hA
    let J' := insert (⟨r, le_rfl⟩ : Set.Iic r) J
    have hJ' : 0 < J'.card := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
    let n := J'.card - 1
    have hn : J'.card = n + 1 := by dsimp [n]; omega
    let e := J'.orderIsoOfFin hn
    let τ : Fin (n + 1) → Set.Iic t := fun i => ⟨(e i).1.1, (e i).1.2.trans hrt⟩
    have hτ : StrictMono τ := fun _ _ hij => e.strictMono hij
    have hr : (τ (Fin.last n)).1 = r := by
      let j := e.symm ⟨⟨r, le_rfl⟩, Finset.mem_insert_self _ _⟩
      apply le_antisymm (e (Fin.last n)).1.2
      have hj := e.monotone (Fin.le_last j)
      rw [show e j = ⟨⟨r, le_rfl⟩, Finset.mem_insert_self _ _⟩ from e.apply_symm_apply _] at hj
      exact hj
    let p : (Fin (n + 1) → ℝ) → (J → ℝ) := fun u j =>
      u (e.symm ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
    have hp' : Measurable p := Measurable.of_eval fun _ => measurable_pi_apply _
    let F := fun u => (p ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) u
    have hF : Measurable F := measurable_const.indicator (hp' hS)
    have htest (X : BackwardPolymerPath t) :
        p (fun i => X (τ i)) = J.restrict (past X) := by
      funext j
      simp only [p, τ, OrderIso.apply_symm_apply]
      rfl
    have hind (X : BackwardPolymerPath t) (v : ℝ≥0∞) :
        (past ⁻¹' cylinder J S).indicator (fun _ => v) X = v * F (fun i => X (τ i)) := by
      by_cases hX : X ∈ past ⁻¹' cylinder J S
      · have hU : (fun i => X (τ i)) ∈ p ⁻¹' S := by
          change p (fun i => X (τ i)) ∈ S
          rw [htest]
          exact hX
        simp only [Set.indicator_of_mem hX, F, Set.indicator_of_mem hU, mul_one]
      · have hU : (fun i => X (τ i)) ∉ p ⁻¹' S := by
          change p (fun i => X (τ i)) ∉ S
          rw [htest]
          exact hX
        simp only [Set.indicator_of_notMem hX, F, Set.indicator_of_notMem hU, mul_zero]
    simp_rw [show ∀ (f : BackwardPolymerPath t → ℝ≥0∞) X,
      (past ⁻¹' cylinder J S).indicator f X =
        f X * F (fun i => X (τ i)) from fun f X => by
          simpa only [Set.indicator_apply] using hind X (f X)]
    exact lintegral_ratio_mesh hQ hp htele hrd hds hst x hck τ hτ hr F hF
  -- Finite weighted measures agreeing on cylinders agree on the full past.
  have hweights : μY.map past = μM.map past :=
    ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders hcyl (hcyl _ (univ_mem_measurableCylinders _))
  have hM : Integrable M Q.toMeasure := by
    refine ⟨(hm.mono hle le_rfl).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hM0)]
    have hmass := congrArg (fun μ : Measure (Set.Iic r → ℝ) => μ Set.univ) hweights
    simp only [Measure.map_apply hpast MeasurableSet.univ, Set.preimage_univ] at hmass
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmass]
    exact measure_lt_top μY _
  refine ⟨hM, ae_eq_condExp_of_forall_setIntegral_eq hle hY
    (fun _ _ _ => hM.integrableOn) ?_ hm.aestronglyMeasurable⟩
  intro A hA _
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hmass := congrArg (fun μ : Measure (Set.Iic r → ℝ) => μ S) hweights
  simp only [Measure.map_apply hpast hS, μY, μM, withDensity_apply _ (hpast hS)] at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hY.integrableOn (ae_of_all _ hY0),
    ← ofReal_integral_eq_lintegral_ofReal hM.integrableOn (ae_of_all _ hM0)] at hmass
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hM0) (integral_nonneg hY0)).mp hmass.symm

end KPZErgodicity

end
