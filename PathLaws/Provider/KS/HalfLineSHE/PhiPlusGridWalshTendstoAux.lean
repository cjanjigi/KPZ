module

public import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGridMild
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.IsGridMildIdentity
public import PathLaws.Frozen.KS.HalfLineSHE.IsPrecutGridField
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation
import PathLaws.Frozen.KS.HalfLineSHE.PhiPlusGridTendsto
import PathLaws.Frozen.KS.HalfLineSHE.PhiPlusGridFourthMomentLe
import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvivalEvents
import GreensCDRP.Walsh.IntegralUnique
import GreensCDRP.Walsh.Defs
import PathLaws.StochasticIntegral.L2Aux
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory Set

/-- The tilted laws from `eq:Qdef` agree across certificates by `eq_of_isTiltedPolymer`. -/
theorem tilted_laws_eq (z : NormalizedGreenFunction) (θ : ℝ)
    (t : Ioi (0 : ℝ)) (x : ℝ)
    (hD₁ hD₂ : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hP₁ : 0 < tiltedPartition z θ t x t.2 hD₁)
    (hP₂ : 0 < tiltedPartition z θ t x t.2 hD₂)
    (Q R : PathLaw 0 t)
    (hQ : IsTiltedPolymer z θ t x t.2 hD₁ hP₁ Q)
    (hR : IsTiltedPolymer z θ t x t.2 hD₂ hP₂ R) : Q = R := by
  have hD : hD₁ = hD₂ := Subsingleton.elim _ _
  subst hD₂
  have hP : hP₁ = hP₂ := Subsingleton.elim _ _
  subst hP₂
  apply eq_of_isTiltedPolymer z θ t x <;> assumption

open scoped ENNReal PathLaws.KS
open Filter Topology

/-- The terminal pin in `eq:Qdef` identifies the pre-cut and closed-grid
partitions at positive endpoints, using `positiveGridSurvival_events` (KS-E41). -/
private theorem phiPrecutGrid_eq_phiPlusGrid (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ) (hx : 0 < x)
    (hD : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hDpos : 0 < tiltedPartition z θ t x t.2 hD)
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z θ t x t.2 hD hDpos Q}) :
    phiPrecutGrid ε z θ t x t.2 hD hDpos Q = phiPlusGrid ε z θ t x t.2 hD hDpos Q := by
  -- On pinned paths the extra terminal test always holds.
  have heq : positiveGridSurvival ε t =ᵐ[Q.1.toMeasure] positivePrecutGridSurvival ε t := by
    filter_upwards [Q.2.1] with Y hY
    exact propext ((positiveGridSurvival_events ε t t.2).2.2 Y (hY ▸ hx))
  simp only [phiPrecutGrid, phiPlusGrid, Measure.real, measure_congr heq]

/-- Realize `phiPlusGrid_mild` on the same conull set with the same Walsh integral
for every dyadic mesh in `eq:phiepsmild` (KS-E41). -/
theorem exists_common_dyadic_grid_mild {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      (∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n)) ∧
    ∃ hGrid : ∀ (n : ℕ) (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight (dyadicMesh n) s ⟨t, hst⟩ y x) (positiveOrthant _),
    ∃ J : {J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P //
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J},
      ∀ (n : ℕ) (t x : Ioi (0 : ℝ)),
        ∃ X : WalshTerm P W (gridWalshIntegrand (dyadicMesh n) (Φ n) t x (hGrid n t x)),
          IsGridMildIdentity P (dyadicMesh n) θ (Φ n) t x (hGrid n t x) J X := by
  classical
  -- Intersect the mesh events and restrict the first mesh's measurable family.
  choose E hEm hEae Q hQm hD hDpos hQ hGrid Φ hΦm hΦa hΦ J hJ hMild using
    fun n : ℕ => phiPlusGrid_mild P W hW Z hZ (dyadicMesh n) θ
  let Ecommon := ⋂ n, E n
  have hEcommon : MeasurableSet Ecommon := MeasurableSet.iInter hEm
  have hEcommonAE : ∀ᵐ ω ∂P, ω ∈ Ecommon := by
    simpa only [Ecommon, mem_iInter] using (ae_all_iff.2 hEae)
  let restrict (n : ℕ) (ω : Ecommon) : E n := ⟨ω, mem_iInter.mp ω.2 n⟩
  refine ⟨Ecommon, hEcommon, hEcommonAE, fun t x ω => Q 0 t x (restrict 0 ω),
    fun t x => (hQm 0 t x).comp (measurable_subtype_coe.subtype_mk),
    fun t x ω => hD 0 t x (restrict 0 ω), fun t x ω => hDpos 0 t x (restrict 0 ω),
    fun t x ω => hQ 0 t x (restrict 0 ω), Φ, ?_, hGrid, ⟨J 0, hJ 0⟩, ?_⟩
  · intro n
    refine ⟨hΦm n, hΦa n, fun t x ω => ?_⟩
    -- The tilted law and the pre-cut partition agree across the mesh certificates.
    have hLaw := tilted_laws_eq (Z ω) θ t x _ _ _ _ _ _
      (hQ n t x (restrict n ω)) (hQ 0 t x (restrict 0 ω))
    rw [hΦ n t x (restrict n ω)]
    simp only [phiPrecutGrid, hLaw]
    rfl
  · intro n t x
    obtain ⟨hf, X, hX, hidentity⟩ := hMild n t x x.2
    refine ⟨⟨X, hX⟩, hf, ?_⟩
    -- The Walsh operator is uniquely determined on the common filtration.
    have hop := walshIntegral_unique P W 0 _ (J n) (J 0) (hJ n) (hJ 0)
    filter_upwards [hidentity] with ω hω
    obtain ⟨he, hid⟩ := hω
    change Φ n t x ω = _ + (J 0 X : Ω → ℝ) ω
    rw [hΦ n t x ⟨ω, he⟩, phiPrecutGrid_eq_phiPlusGrid _ _ _ _ _ x.2, ← hop]
    exact hid

private theorem phiPlusGrid_eq_of_tilt_eq (ε : Ioi (0 : ℝ))
    (z : NormalizedGreenFunction) (t : Ioi (0 : ℝ)) (x θ θ' : ℝ) (hθ : θ = θ')
    (hD : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hD' : Integrable (tiltedPartitionWeight z θ' t x t.2))
    (hP : 0 < tiltedPartition z θ t x t.2 hD)
    (hP' : 0 < tiltedPartition z θ' t x t.2 hD')
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z θ t x t.2 hD hP Q})
    (R : {R : PathLaw 0 t // IsTiltedPolymer z θ' t x t.2 hD' hP' R}) :
    phiPlusGrid ε z θ t x t.2 hD hP Q = phiPlusGrid ε z θ' t x t.2 hD' hP' R := by
  subst θ'
  have hLaw := tilted_laws_eq z θ t x hD hD' hP hP' Q.1 R.1 Q.2 R.2
  simp only [phiPlusGrid, hLaw]

/-- The grid fields give an adapted version of the partition in `eq:phidef`
by `phiPlusGrid_tendsto` for `eq:limphi` (KS-E42), with the prescribed initial and boundary values. -/
theorem exists_halfLinePartition_of_dyadic_grid {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    {E : Set Ω} (hEae : ∀ᵐ ω ∂P, ω ∈ E)
    {Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t}
    {hD : ∀ (t : Ioi (0 : ℝ)) x (ω : E), Integrable (tiltedPartitionWeight (Z ω) θ t x t.2)}
    {hDpos : ∀ (t : Ioi (0 : ℝ)) x (ω : E), 0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω)}
    {hQ : ∀ (t : Ioi (0 : ℝ)) x (ω : E), IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω)
      (hDpos t x ω) (Q t x ω)}
    {Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ}
    (hΦ : ∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n)) :
    ∃ U : halfLineDomain σ₊ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₊ θ U ∧ IsHalfLineField P W σ₊ U ∧
      ∀ p : halfLineInterior σ₊, ∀ᵐ ω ∂P,
        Tendsto (fun n => Φ n ⟨p.1.1.1, p.2.1⟩ p.1.1.2 ω) atTop (𝓝 (U p.1 ω)) := by
  classical
  -- Take the measurable lower limit in the interior and prescribe the traces.
  let U (p : halfLineDomain σ₊) (ω : Ω) : ℝ :=
    if ht : 0 < p.1.1 then
      if p.1.2 = 0 then 0 else liminf (fun n => Φ n ⟨p.1.1, ht⟩ p.1.2 ω) atTop
    else Real.exp (θ * p.1.2)
  have hjoint : Measurable (fun q : Ω × halfLineDomain σ₊ => U q.2 q.1) := by
    let S : Set (Ω × halfLineDomain σ₊) := {q | 0 < q.2.1.1}
    have hS : MeasurableSet S :=
      measurableSet_lt measurable_const (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd))
    have hx : Measurable (fun q : Ω × halfLineDomain σ₊ => q.2.1.2) :=
      measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
    change Measurable (fun q : Ω × halfLineDomain σ₊ => if ht : q ∈ S then
      if q.2.1.2 = 0 then 0 else liminf (fun n => Φ n ⟨q.2.1.1, ht⟩ q.2.1.2 q.1) atTop
      else Real.exp (θ * q.2.1.2))
    refine Measurable.dite (s := S)
      (f := fun q => if q.1.2.1.2 = 0 then 0 else
        liminf (fun n => Φ n ⟨q.1.2.1.1, q.2⟩ q.1.2.1.2 q.1.1) atTop) (g := fun q => Real.exp (θ * q.1.2.1.2)) ?_
      ((measurable_const.mul (hx.comp measurable_subtype_coe)).exp) hS
    refine Measurable.ite (measurableSet_eq_fun (hx.comp measurable_subtype_coe) measurable_const)
      measurable_const (Measurable.liminf fun n => ?_)
    refine (hΦ n).1.comp (f := fun q : S => (q.1.1, (⟨q.1.2.1.1, q.2⟩, q.1.2.1.2))) ?_
    exact (measurable_fst.comp measurable_subtype_coe).prodMk
      (((measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)).comp
        measurable_subtype_coe).subtype_mk.prodMk (hx.comp measurable_subtype_coe))
  have hadapt (p : halfLineDomain σ₊) :
      Measurable[noiseFiltration P W 0 p.1.1 p.2.1] (U p) := by
    by_cases ht : 0 < p.1.1
    · by_cases hx : p.1.2 = 0
      · simpa only [U, dite_eq_left ht, ite_eq_left hx] using
          (measurable_const (a := (0 : ℝ)) :
            Measurable[noiseFiltration P W 0 p.1.1 p.2.1] (fun _ : Ω => (0 : ℝ)))
      · simpa only [U, dite_eq_left ht, ite_eq_right hx] using
          (Measurable.liminf fun n => (hΦ n).2.1 ⟨p.1.1, ht⟩ p.1.2)
    · simp only [U, dite_eq_right ht]
      exact measurable_const
  have htrace : HasHalfLineTraces σ₊ θ U := by
    intro p ω
    constructor
    · intro ht
      have hnt : ¬ 0 < p.1.1 := by rw [ht]; exact lt_irrefl _
      simp only [U, dite_eq_right hnt, one_mul]
    · intro hx
      have ht : 0 < p.1.1 := p.2.1.lt_of_ne' (fun e => p.2.2.2 (Prod.ext e hx))
      simp only [U, dite_eq_left ht, ite_eq_left hx]
  -- Use the terminal pin and uniqueness of the tilted law to transfer the dyadic limit.
  have hp (p : halfLineInterior σ₊) : ∀ᵐ ω ∂P,
      (∃ hD' : Integrable (tiltedPartitionWeight (Z ω) (σ₊.1 * θ) p.1.1.1 p.1.1.2 p.2.1),
        ∃ hP' : 0 < tiltedPartition (Z ω) (σ₊.1 * θ) p.1.1.1 p.1.1.2 p.2.1 hD',
        ∃ R : {R : PathLaw 0 p.1.1.1 // IsTiltedPolymer (Z ω) (σ₊.1 * θ)
            p.1.1.1 p.1.1.2 p.2.1 hD' hP' R},
          U p.1 ω = phiHalfLine σ₊ (Z ω) θ ⟨p.1.1.1, p.2.1⟩ p.1.1.2 hD' hP' R) ∧
      Tendsto (fun n => Φ n ⟨p.1.1.1, p.2.1⟩ p.1.1.2 ω) atTop (𝓝 (U p.1 ω)) := by
    let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
    let x := p.1.1.2
    have hx : 0 < x := by simpa only [x, one_mul] using p.2.2
    filter_upwards [hEae, phiPlusGrid_tendsto P W hW Z hZ θ t x t.2 hx] with ω hw hlim
    obtain ⟨hD', hP', R, _, hconv⟩ := hlim
    have hvalues (n : ℕ) : Φ n t x ω =
        phiPlusGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x t.2 hD' hP' R := by
      rw [(hΦ n).2.2 t x ⟨ω, hw⟩, phiPrecutGrid_eq_phiPlusGrid _ _ _ _ _ hx]
      exact phiPlusGrid_eq_of_tilt_eq _ _ _ _ _ _ (one_mul θ).symm _ _ _ _ _ _
    have hlim' : Tendsto (fun n => Φ n t x ω) atTop
        (𝓝 (phiHalfLine σ₊ (Z ω) θ t x hD' hP' R)) := by
      simpa only [hvalues] using hconv
    have hvalue : U p.1 ω = phiHalfLine σ₊ (Z ω) θ t x hD' hP' R := by
      simpa only [U, dite_eq_left p.2.1, ite_eq_right (show p.1.1.2 ≠ 0 from hx.ne')] using hlim'.liminf_eq
    exact ⟨⟨hD', hP', R, hvalue⟩, hvalue.symm ▸ hlim'⟩
  exact ⟨U, ⟨htrace, fun p => (hp p).mono fun _ h => h.1⟩, ⟨hjoint, hadapt⟩,
    fun p => (hp p).mono fun _ h => h.2⟩

private theorem integral_abs_sub_sq_eq_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : Lp ℝ 2 μ) :
    Integrable (fun a => |f a - g a| ^ 2) μ ∧
      (∫ a, |f a - g a| ^ 2 ∂μ) = ‖f - g‖ ^ 2 := by
  have hcoe := Lp.coeFn_sub f g
  have hsq : (fun a => (f - g) a ^ 2) =ᵐ[μ] fun a => |f a - g a| ^ 2 := by
    filter_upwards [hcoe] with a ha
    simpa only [Pi.sub_apply, sq_abs] using congrArg (· ^ (2 : ℕ)) ha
  obtain ⟨hi, heq⟩ := PathLaws.integral_sq_eq_norm_sq (f - g)
  exact ⟨hi.congr hsq, (integral_congr_ae hsq.symm).trans heq⟩

/-- For `eq:secondmomentintegrals`, use the integrable square majorant first for
uniform integrability in almost every probability section and then for dominated
convergence in spacetime. Closedness supplies the killed Walsh term. Walsh linearity,
isometry and Fubini give the identity and the convergence in `eq:stochtermconverges`. -/
theorem walshTerm_tendsto_of_dominated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (J : {J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P //
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J})
    (t : Ioi (0 : ℝ)) (F : ℕ → Ω × (ℝ × ℝ) → ℝ) (H B : Ω × (ℝ × ℝ) → ℝ)
    (X : ∀ n, WalshTerm P W (F n))
    (hB : Integrable B (P.prod volume))
    (hbound : ∀ n, ∀ᵐ q ∂P.prod volume, |F n q - H q| ^ 2 ≤ B q)
    (hlim : ∀ᵐ q ∂P.prod volume, Tendsto (fun n => F n q) atTop (𝓝 (H q)))
    (hsupport : ∀ n q, q.2.1 ∉ Ioo 0 (t : ℝ) → F n q = 0 ∧ H q = 0) :
    ∃ Y : WalshTerm P W H,
      (∀ n,
        let f := fun ω => |walshTerm J (X n) ω - walshTerm J Y ω| ^ 2
        let g := fun (q : ℝ × ℝ) ω => |F n (ω, q) - H (ω, q)| ^ 2
        let μ := volume.restrict (Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ))
        Integrable f P ∧ (∀ᵐ q ∂μ, Integrable (g q) P) ∧
          Integrable (fun q => ∫ ω, g q ω ∂P) μ ∧
          (∫ ω, f ω ∂P) = ∫ q, (∫ ω, g q ω ∂P) ∂μ) ∧
      TendstoInMeasure P (fun n => walshTerm J (X n)) atTop (walshTerm J Y) := by
  let ν : Measure (Ω × (ℝ × ℝ)) := P.prod volume
  let u n : Lp ℝ 2 ν := (X n).1
  let D n (q : Ω × (ℝ × ℝ)) := |F n q - H q| ^ 2
  have hF (n : ℕ) : MemLp (F n) 2 ν := (Lp.memLp (u n)).ae_eq (X n).2
  have hHm : AEStronglyMeasurable H ν :=
    (aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hF n).aemeasurable) hlim).aestronglyMeasurable
  have hD (n : ℕ) : Integrable (D n) ν := hB.mono'
    ((((hF n).aestronglyMeasurable.sub hHm).norm).pow 2) <| (hbound n).mono fun q hq => by
      simpa only [D, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using hq
  have hH : MemLp H 2 ν := by
    have hsub : MemLp (fun q => F 0 q - H q) 2 ν :=
      (memLp_two_iff_integrable_sq ((hF 0).aestronglyMeasurable.sub hHm)).2 (by simpa only [D, sq_abs, Pi.sub_apply] using hD 0)
    have heq : F 0 - (fun q => F 0 q - H q) = H := funext fun q => sub_sub_cancel _ _
    rw [← heq]
    exact (hF 0).sub hsub
  let v := hH.toLp H
  let S := Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ)
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  have hprod : P.prod μ = ν.restrict (univ ×ˢ S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hle : P.prod μ ≤ ν := by rw [hprod]; exact Measure.restrict_le_self
  have hDr (n : ℕ) : Integrable (D n) (P.prod μ) := by rw [hprod]; exact (hD n).restrict
  have hBr : Integrable B (P.prod μ) := by rw [hprod]; exact hB.restrict
  have hDnonneg (n : ℕ) (q : Ω × (ℝ × ℝ)) : 0 ≤ D n q := sq_nonneg _
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := P)).quasiMeasurePreserving
  have hsections (n : ℕ) : ∀ᵐ q ∂μ, Integrable (fun ω => D n (ω, q)) P :=
    ((integrable_prod_iff' (hDr n).1).1 (hDr n)).1
  have hdom (n : ℕ) : ∀ᵐ q ∂μ, ∀ᵐ ω ∂P, D n (ω, q) ≤ B (ω, q) :=
    Measure.ae_ae_of_ae_prod (hswap.ae (ae_mono hle (hbound n)))
  let M (q : ℝ × ℝ) := ∫ ω, B (ω, q) ∂P
  let G n (q : ℝ × ℝ) := ∫ ω, D n (ω, q) ∂P
  have hMsections : ∀ᵐ q ∂μ, Integrable (fun ω => B (ω, q)) P :=
    ((integrable_prod_iff' hBr.1).1 hBr).1
  -- The majorant supplied by the fourth-moment estimate has integrable probability
  -- sections. Domination gives uniform integrability of the squared differences.
  have hinner : ∀ᵐ q ∂μ, Tendsto (fun n => G n q) atTop (𝓝 0) := by
    have hlimSections : ∀ᵐ q ∂μ, ∀ᵐ ω ∂P,
        Tendsto (fun n => F n (ω, q)) atTop (𝓝 (H (ω, q))) :=
      Measure.ae_ae_of_ae_prod (hswap.ae (ae_mono hle hlim))
    filter_upwards [hlimSections, hMsections, ae_all_iff.2 hsections, ae_all_iff.2 hdom]
      with q hq hBq hDq hbq
    have hui : UnifIntegrable (fun n ω => D n (ω, q)) 1 P := by
      refine (unifIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 hBq)).ae_mono (fun n => (hDq n).1) (fun n => ?_)
      exact (hbq n).mono fun ω hw => enorm_le_iff_norm_le.2 (by
        rw [Real.norm_of_nonneg (hDnonneg n (ω, q))]
        exact hw.trans (le_abs_self _))
    have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n => D n (ω, q)) atTop (𝓝 (0 : ℝ)) :=
      hq.mono fun ω hw => by
        simpa only [D, sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((hw.sub_const (H (ω, q))).abs.pow 2)
    have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hDq n).1) (MemLp.zero : MemLp (0 : Ω → ℝ) 1 P) hui hpoint
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1).congr fun n => ?_
    simp only [Function.comp_apply, sub_zero, G]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hDnonneg n (ω, q)) (hDq n).1,
      eLpNorm_one_eq_lintegral_enorm (hDq n).1]
    simp only [← ofReal_norm, Real.norm_of_nonneg (hDnonneg n _)]
  -- Integrate the inner expectations in spacetime with the heat-square envelope.
  have houter : Tendsto (fun n => ∫ q, G n q ∂μ) atTop (𝓝 0) := by
    have hboundG (n : ℕ) : ∀ᵐ q ∂μ, ‖G n q‖ ≤ M q := by
      filter_upwards [hMsections, hsections n, hdom n] with q hBq hDq hbq
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => hDnonneg n (ω, q))]
      exact integral_mono_ae hDq hBq hbq
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence M
      (fun n => (hDr n).integral_prod_right.1) hBr.integral_prod_right hboundG hinner
  -- The squared differences vanish outside the time support.
  have hiterated (n : ℕ) : (∫ q, D n q ∂ν) = ∫ q, G n q ∂μ := by
    calc
      _ = ∫ q, D n q ∂P.prod μ := by
        rw [hprod]
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro q hq
        have ht : q.2.1 ∉ Ioo 0 (t : ℝ) := fun ht => hq ⟨mem_univ _, ht, mem_univ _⟩
        simp only [D, (hsupport n q ht).1, (hsupport n q ht).2, sub_self, abs_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = _ := integral_prod_symm (D n) (hDr n)
  have hnorm (n : ℕ) : (∫ q, D n q ∂ν) = ‖u n - v‖ ^ 2 := by
    refine (integral_congr_ae ?_).trans (integral_abs_sub_sq_eq_norm_sq (u n) v).2
    filter_upwards [(X n).2, hH.coeFn_toLp] with q hq hq'
    change |F n q - H q| ^ 2 = |u n q - v q| ^ 2
    rw [show u n q = F n q from hq, show v q = H q from hq']
  have hu : Tendsto u atTop (𝓝 v) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp houter
    rw [Real.sqrt_zero] at hs
    refine tendsto_iff_norm_sub_tendsto_zero.2 (hs.congr fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [← hiterated n, hnorm n, Real.sqrt_sq (norm_nonneg _)]
  -- Closedness certifies that the limiting integrand has a Walsh integral.
  have hv : v ∈ walshDomain P 0 (noiseFiltration P W 0) :=
    (isClosed_walshDomain P 0 _).mem_of_tendsto hu (Eventually.of_forall fun n => (X n).1.2)
  let Y : WalshTerm P W H := ⟨⟨v, hv⟩, hH.coeFn_toLp⟩
  -- Walsh linearity and the isometry identify the output square norm.
  have hItoNorm (n : ℕ) : ‖J.1 (X n).1 - J.1 Y.1‖ ^ 2 = ∫ q, G n q ∂μ := by
    calc
      _ = ‖u n - v‖ ^ 2 := by rw [← map_sub, LinearIsometry.norm_map]; rfl
      _ = ∫ q, D n q ∂ν := (hnorm n).symm
      _ = _ := hiterated n
  have hIto (n : ℕ) :=
    integral_abs_sub_sq_eq_norm_sq (J.1 (X n).1) (J.1 Y.1)
  refine ⟨Y, fun n => ⟨(hIto n).1, hsections n, (hDr n).integral_prod_right,
    (hIto n).2.trans (hItoNorm n)⟩, ?_⟩
  -- The iterated isometry and the spacetime limit give convergence in probability.
  apply tendstoInMeasure_of_tendsto_Lp
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp houter
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← hItoNorm n, Real.sqrt_sq (norm_nonneg _)]

/-- Transfer `phiPlusGrid_fourthMoment_le` from its conull subtype measure to the
ambient grid fields for the fourth-moment bound used in `eq:stochtermconverges` (KS-E43). -/
theorem precutGrid_fourthMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    {E : Set Ω} (hEae : ∀ᵐ ω ∂P, ω ∈ E)
    {Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t}
    {hD : ∀ (t : Ioi (0 : ℝ)) x (ω : E), Integrable (tiltedPartitionWeight (Z ω) θ t x t.2)}
    {hDpos : ∀ (t : Ioi (0 : ℝ)) x (ω : E), 0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω)}
    {hQ : ∀ (t : Ioi (0 : ℝ)) x (ω : E), IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω)
      (hDpos t x ω) (Q t x ω)}
    {Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ}
    (hΦ : ∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n))
    (t : Ioi (0 : ℝ)) :
    ∃ C : ℝ, ∀ (s : Ioi (0 : ℝ)) (y : ℝ), (s : ℝ) ≤ t → ∀ n,
      Integrable (fun ω => |Φ n s y ω| ^ 4) P ∧
        (∫ ω, |Φ n s y ω| ^ 4 ∂P) ≤ C * Real.exp (4 * θ * y) := by
  obtain ⟨C, hC⟩ := phiPlusGrid_fourthMoment_le t θ t.2
  refine ⟨C, fun s y hst n => ?_⟩
  obtain ⟨R, _, hR⟩ := hC P W hW Z hZ s y s.2 hst
  obtain ⟨hI, hbound⟩ := hR n
  let f (ω : Ω) := |Φ n s y ω| ^ (4 : ℕ)
  let g (ω : R.E) := |phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) s y s.2
      (R.hD ω) (R.hDpos ω) ⟨R.Q ω, R.hQ ω⟩| ^ (4 : ℕ)
  -- Restrict the identification to the moment theorem's carrier. The two
  -- law certificates there agree by uniqueness in eq:Qdef.
  have heq : (fun ω : R.E => f ω) =ᵐ[P.comap (Subtype.val : R.E → Ω)] g := by
    have ha : ∀ᵐ (ω : R.E) ∂P.comap (Subtype.val : R.E → Ω), (ω : Ω) ∈ E :=
      (ae_restrict_iff_subtype R.hE).1 (ae_mono Measure.restrict_le_self hEae)
    filter_upwards [ha] with ω hw
    have hvalue := (hΦ n).2.2 s y ⟨ω, hw⟩
    have hsame : ∀ (a : ℝ) (ha : a = θ)
        (hD' : Integrable (tiltedPartitionWeight (Z ω) a s y s.2))
        (hP' : 0 < tiltedPartition (Z ω) a s y s.2 hD')
        (R' : {R' : PathLaw 0 s // IsTiltedPolymer (Z ω) a s y s.2 hD' hP' R'}),
        Φ n s y ω = phiPrecutGrid (dyadicMesh n) (Z ω) a s y s.2 hD' hP' R' := by
      intro a ha hD' hP' R'
      subst a
      have hLaw := tilted_laws_eq (Z ω) θ s y _ _ _ _ _ _ (hQ s y ⟨ω, hw⟩) R'.2
      rw [hvalue]
      simp only [phiPrecutGrid, hLaw]
    exact congrArg (fun z : ℝ => |z| ^ (4 : ℕ))
      (hsame _ (one_mul θ) _ _ ⟨R.Q ω, R.hQ ω⟩)
  have hf : Integrable f P := by
    have hh : IntegrableOn f R.E P :=
      (integrableOn_iff_comap_subtypeVal R.hE).2 (hI.congr heq.symm)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem R.hEae] at hh
  refine ⟨hf, ?_⟩
  calc
    (∫ ω, f ω ∂P) = ∫ ω : R.E, f ω ∂P.comap (Subtype.val : R.E → Ω) := by
      rw [integral_subtype_comap R.hE f, Measure.restrict_eq_self_of_ae_mem R.hEae]
    _ = ∫ ω : R.E, g ω ∂P.comap (Subtype.val : R.E → Ω) := integral_congr_ae heq
    _ ≤ _ := (le_max_left _ _).trans hbound

end PathLaws.KS

end
