module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorDeformation
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.NestedMoment
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorCharts
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

section
open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private theorem restrict_box_Ioo_eq_Icc {k : ℕ} (l u : Fin k → ℝ) :
    (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun i => Ioo (l i) (u i)) =
      volume.restrict (univ.pi fun i => Icc (l i) (u i)) := by
  change (Measure.pi fun _ : Fin k => volume).restrict _ = (Measure.pi fun _ : Fin k => volume).restrict _
  simp only [Measure.restrict_pi_pi, restrict_Ioo_eq_restrict_Icc]

-- A coordinatewise increasing substitution gives the product of the scalar Jacobians.
private theorem integral_chart_substitution {k : ℕ}
    (l u l' u' : Fin k → ℝ) (p d : Fin k → ℝ → ℝ)
    (hp : ∀ i, BijOn (p i) (Ioo (l i) (u i)) (Ioo (l' i) (u' i)))
    (hd : ∀ i t, t ∈ Ioo (l i) (u i) → HasDerivAt (p i) (d i t) t ∧ 0 ≤ d i t)
    (G : (Fin k → ℝ) → ℂ) (hG : IntegrableOn G (univ.pi fun i => Icc (l' i) (u' i))) :
    let J := fun x : Fin k → ℝ => ((∏ i, d i (x i) : ℝ) : ℂ) * G (fun i => p i (x i))
    IntegrableOn J (univ.pi fun i => Icc (l i) (u i)) ∧
      (∫ y in (univ : Set (Fin k)).pi (fun i => Icc (l' i) (u' i)), G y) =
        ∫ x in (univ : Set (Fin k)).pi (fun i => Icc (l i) (u i)), J x := by
  intro J
  let S := (univ : Set (Fin k)).pi fun i => Ioo (l i) (u i)
  let T := (univ : Set (Fin k)).pi fun i => Ioo (l' i) (u' i)
  let P := fun x : Fin k → ℝ => fun i => p i (x i)
  let D := fun (x : Fin k → ℝ) (i : Fin k) => (1 : ℝ →L[ℝ] ℝ).smulRight (d i (x i))
  let A := fun x => ContinuousLinearMap.pi fun i => (D x i).comp (ContinuousLinearMap.proj i)
  have himage : P '' S = T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_univ_pi.mpr fun i => (hp i).mapsTo (mem_univ_pi.mp hx i)
    · intro y hy
      have h (i) := (hp i).surjOn (mem_univ_pi.mp hy i)
      exact ⟨fun i => (h i).choose, mem_univ_pi.mpr fun i => (h i).choose_spec.1,
        funext fun i => (h i).choose_spec.2⟩
  have hinj : InjOn P S := by
    intro x hx y hy h
    exact funext fun i => (hp i).injOn (mem_univ_pi.mp hx i) (mem_univ_pi.mp hy i)
      (congrFun h i)
  have hderiv (x : Fin k → ℝ) (hx : x ∈ S) : HasFDerivWithinAt P (A x) S x := by
    apply HasFDerivAt.hasFDerivWithinAt
    apply hasFDerivAt_pi.mpr
    intro i
    exact (hd i (x i) (mem_univ_pi.mp hx i)).1.hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hj : (fun x => |(A x).det| • G (P x)) =ᵐ[volume.restrict S] J := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hdet : (A x).det = ∏ i, d i (x i) := by
      change (LinearMap.pi fun i => (D x i).toLinearMap.comp (LinearMap.proj i)).det = _
      rw [LinearMap.det_pi]
      simp only [D, LinearMap.det_ring, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, one_smul]
    change |(A x).det| • G (P x) = J x
    rw [hdet, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hd i (x i) (mem_univ_pi.mp hx i)).2)]
    rfl
  simp only [IntegrableOn, ← restrict_box_Ioo_eq_Icc] at hG ⊢
  change Integrable G (volume.restrict T) at hG
  change Integrable J (volume.restrict S) ∧
    (∫ y in T, G y) = ∫ x in S, J x
  rw [← himage] at hG ⊢
  exact ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hderiv hinj G).trans
    (integrable_congr hj)).mp hG, (integral_image_eq_integral_abs_det_fderiv_smul volume hS hderiv hinj G).trans
    (integral_congr_ae hj)⟩

private theorem circleMap_half_turn (c : ℂ) (r θ : ℝ) (j : Fin 2) :
    circleMap c r (θ + if j = 0 then Real.pi else -Real.pi) = circleMap c (-r) θ := by
  have h : Complex.exp (((if j = 0 then Real.pi else -Real.pi : ℝ) : ℂ) * I) = -1 := by
    split_ifs
    · exact Complex.exp_pi_mul_I
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
  simp only [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, h, mul_neg, mul_one,
    Complex.ofReal_neg, neg_mul]

private theorem circleAngle_hasDerivAt (a R t : ℝ) (hR : 0 ≤ R) (ht : t ∈ Ioo (0 : ℝ) 1)
    (j : Fin 2) :
    let p := 2 * Real.pi * t + if j = 0 then Real.pi else -Real.pi
    HasDerivAt (interpolatedContour a R 0)
      ((circleMap 0 (R / 2) p * I) * (2 * Real.pi : ℝ)) t := by
  intro p
  have hp : HasDerivAt
      (fun t : ℝ => 2 * Real.pi * t + if j = 0 then Real.pi else -Real.pi) (2 * Real.pi) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const
      (if j = 0 then Real.pi else -Real.pi))
  dsimp only [p]
  have hc := (hasDerivAt_circleMap ((a + R / 2 : ℝ) : ℂ) (R / 2) (2 * Real.pi * t + if j = 0 then Real.pi else -Real.pi)).scomp t hp
  refine (show HasDerivAt _ _ t from ?_)
  rw [mul_comm _ (↑(2 * Real.pi) : ℂ), ← Complex.real_smul]
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  change interpolatedContour a R 0 x = circleMap ((a + R / 2 : ℝ) : ℂ) (R / 2) (2 * Real.pi * x + if j = 0 then Real.pi else -Real.pi)
  rw [circleMap_half_turn, interpolatedContour_zero a R x hR (Ioo_subset_Icc_self hx), neg_div]

-- Subdivide at the half-turn, so each angle map is increasing and has no wrap point.
private theorem integral_initial_circle_angles {k : ℕ} (a : Fin k → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (F : (Fin k → ℂ) → ℂ) :
    let c := fun i => (((a i + R / 2 : ℝ) : ℂ))
    let G := fun t : Fin k → ℝ =>
      F (fun i => interpolatedContour (a i) R 0 (t i)) *
        ∏ i, deriv (interpolatedContour (a i) R 0) (t i)
    let H := fun t : Fin k → ℝ => F (fun i => circleMap (c i) (R / 2) (t i)) *
      ∏ i, circleMap 0 (R / 2) (t i) * I
    IntegrableOn G (univ.pi fun _ => Icc 0 1) →
      IntegrableOn H (univ.pi fun _ => Icc 0 (2 * Real.pi)) →
      (∫ t in (univ : Set (Fin k)).pi (fun _ => Icc 0 1), G t) =
        ∫ t in (univ : Set (Fin k)).pi (fun _ => Icc 0 (2 * Real.pi)), H t := by
  intro c G H hG hH
  let l : Fin 2 → ℝ := ![0, 1 / 2]
  let u : Fin 2 → ℝ := ![1 / 2, 1]
  let l' : Fin 2 → ℝ := ![Real.pi, 0]
  let u' : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
  let p := fun (j : Fin 2) (t : ℝ) => 2 * Real.pi * t + if j = 0 then Real.pi else -Real.pi
  have hdiv : Pairwise (fun j j' => Disjoint (Ioc (l j) (u j)) (Ioc (l j') (u j'))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Ioc_disjoint_Ioc_of_le le_rfl
    · exact (Ioc_disjoint_Ioc_of_le le_rfl (a := l 0) (d := u 1)).symm
    · exact (hij rfl).elim
  have hdiv' : Pairwise (fun j j' => Disjoint (Ioc (l' j) (u' j)) (Ioc (l' j') (u' j'))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (Ioc_disjoint_Ioc_of_le le_rfl (a := l' 1) (d := u' 0)).symm
    · exact Ioc_disjoint_Ioc_of_le le_rfl
    · exact (hij rfl).elim
  have hcover : ⋃ j, Ioc (l j) (u j) = Ioc 0 1 := by
    rw [show (⋃ j, Ioc (l j) (u j)) = Ioc (l 0) (u 0) ∪ Ioc (l 1) (u 1) by
    ext t; simp only [mem_iUnion, mem_union]; constructor
    · rintro ⟨j, hj⟩; fin_cases j; exact Or.inl hj; exact Or.inr hj
    · rintro (h | h); exact ⟨0, h⟩; exact ⟨1, h⟩]
    exact Ioc_union_Ioc_eq_Ioc (by norm_num [l, u]) (by norm_num [u])
  have hcover' : ⋃ j, Ioc (l' j) (u' j) = Ioc 0 (2 * Real.pi) := by
    rw [show (⋃ j, Ioc (l' j) (u' j)) = Ioc (l' 1) (u' 1) ∪ Ioc (l' 0) (u' 0) by
    ext t; simp only [mem_iUnion, mem_union]; constructor
    · rintro ⟨j, hj⟩; fin_cases j; exact Or.inr hj; exact Or.inl hj
    · rintro (h | h); exact ⟨1, h⟩; exact ⟨0, h⟩]
    exact Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by change Real.pi ≤ 2 * Real.pi; linarith [Real.pi_pos])
  have hparts := integral_box_partition _ _ (fun _ => l') (fun _ => u')
    (fun _ => hdiv') (fun _ => hcover') H hH
  rw [(integral_box_partition _ _ (fun _ => l) (fun _ => u) (fun _ => hdiv) (fun _ => hcover) G hG).2,
    hparts.2]
  apply Finset.sum_congr rfl
  intro b _
  have hpd (j : Fin 2) (t : ℝ) : HasDerivAt (p j) (2 * Real.pi) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (2 * Real.pi)).add_const
      (if j = 0 then Real.pi else -Real.pi))
  have hp (j : Fin 2) : BijOn (p j) (Ioo (l j) (u j)) (Ioo (l' j) (u' j)) := by
    have hm : StrictMono (p j) := fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h Real.two_pi_pos) _
    have hl : p j (l j) = l' j := by
      fin_cases j
      · simp [p, l, l']
      · simp [p, l, l']; ring
    have hu : p j (u j) = u' j := by fin_cases j <;> (simp [p, u, u']; ring)
    rw [← hl, ← hu, ← (show Continuous (p j) from by dsimp only [p]; fun_prop).image_Ioo_of_strictMono hm]
    exact ⟨mapsTo_image _ _, hm.injective.injOn, surjOn_image _ _⟩
  have hchange := integral_chart_substitution (fun i => l (b i)) (fun i => u (b i))
    (fun i => l' (b i)) (fun i => u' (b i))
    (p ∘ b) (fun _ _ => 2 * Real.pi) (fun i => hp (b i))
    (fun i t _ => ⟨hpd (b i) t, Real.two_pi_pos.le⟩) H (hparts.1 b)
  refine Eq.trans ?_ hchange.2.symm
  rw [← restrict_box_Ioo_eq_Icc]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  intro t ht
  have ht' (i) : t i ∈ Ioo (0 : ℝ) 1 := by
    have hi := mem_univ_pi.mp ht i
    generalize b i = j at hi
    fin_cases j <;> simp [l, u] at hi <;> exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hpos (i) : circleMap (c i) (R / 2) (p (b i) (t i)) = interpolatedContour (a i) R 0 (t i) := by
    dsimp only [p]
    rw [circleMap_half_turn, interpolatedContour_zero (a i) R (t i) hR (Ioo_subset_Icc_self (ht' i)),
      neg_div]
  have htan (i) := (circleAngle_hasDerivAt (a i) R (t i) hR (ht' i) (b i)).deriv
  change G t = ((∏ _ : Fin k, 2 * Real.pi : ℝ) : ℂ) * H (fun i => p (b i) (t i))
  rw [Complex.ofReal_prod]
  simp only [G, H, hpos, htan, p, Finset.prod_mul_distrib]
  ring

private local instance : MeasureSpace CircleAngle := Measure.Subtype.measureSpace

private theorem circleAngle_coe_measurePreserving (k : ℕ) :
    MeasurePreserving (fun t : Fin k → CircleAngle => fun i => (t i).1)
      (angleMeasure k) (volume.restrict ((univ : Set (Fin k)).pi fun _ => Icc 0 (2 * Real.pi))) := by
  change MeasurePreserving _ _ ((Measure.pi fun _ : Fin k => volume).restrict _)
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ => measurePreserving_subtype_coe measurableSet_Icc

private theorem nestedAngleIntegrand_at_one (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (r : ℝ) (t : Fin k → CircleAngle) :
    nestedAngleIntegrand (N := N) q γ c (fun _ => r) (fun _ => 1) t =
      (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k *
        (nestedCoefficient N k q γ (fun i => circleMap (c i) r (t i).1) *
          ∏ i, circleMap 0 r (t i).1 * I) := by
  simp only [nestedAngleIntegrand, nestedRow, nestedPair, nestedCoefficient, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow, div_eq_mul_inv, one_mul, mul_inv_rev]
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ac_rfl

/-- At the initial endpoint in BCF `vertLines`, the change of angles
turns the product integral into the nested-circle moment of `mukdef`. -/
private theorem vertLines_initial_moment (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1)
    (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) :
    let G := fun t : Fin k → ℝ =>
      nestedCoefficient N k q γ (fun i => interpolatedContour (a i).1 R 0 (t i)) *
        ∏ i, deriv (interpolatedContour (a i).1 R 0) (t i)
    Integrable G (angleVolume k) ∧
      Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))) (qWhittakerLaw N q γ) ∧
      ((-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k * (∫ t, G t ∂angleVolume k)).re =
        ∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ) := by
  intro G
  let c := fun i => ((((a i).1 + R / 2 : ℝ) : ℂ))
  let A : ℂ := (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k
  let H := fun t : Fin k → ℝ =>
    nestedCoefficient N k q γ (fun i => circleMap (c i) (R / 2) (t i)) *
      ∏ i, circleMap 0 (R / 2) (t i) * I
  obtain ⟨hr, hz, ho, hn⟩ := vertLines_initial_circles q a ha R hR
  obtain ⟨hint, hm, heq⟩ := qWhittaker_last_moment_nested_circle N k q γ c (fun _ => R / 2)
    (fun _ => hr) hz hn ho
  have hG := (vertLines_bounded N k q γ a ha R hR).1 0 (by norm_num)
  refine ⟨hG, hm, ?_⟩
  have hA : A ≠ 0 := pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)))
  have hHmeas : Measurable H := by
    have hz' (i : Fin k) : Measurable (fun t : Fin k → ℝ => circleMap (c i) (R / 2) (t i)) :=
      ((continuous_circleMap _ _).comp (continuous_apply i)).measurable
    refine (Finset.measurable_fun_prod _ fun j _ => ?_).mul
      (Finset.measurable_fun_prod _ fun j _ =>
        ((continuous_circleMap _ _).comp (continuous_apply j)).measurable.mul_const I)
    refine (((hz' j).const_mul ((γ.1 : ℂ) * ((q.1 : ℂ) - 1))).cexp.div
      ((hz' j).mul (((hz' j).const_sub 1).pow_const _))).mul ?_
    apply Finset.measurable_fun_prod
    intro i _
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact (((hz' i).sub (hz' j)).const_mul _).div ((hz' i).sub ((hz' j).const_mul _))
    · simp only [hij, ite_false]
      exact measurable_const
  let μ := volume.restrict ((univ : Set (Fin k)).pi fun _ => Icc 0 (2 * Real.pi))
  have hmap := circleAngle_coe_measurePreserving k
  have hH : Integrable H μ := by
    change Integrable H (volume.restrict ((univ : Set (Fin k)).pi fun _ => Icc 0 (2 * Real.pi)))
    rw [← hmap.map_eq]
    apply (integrable_map_measure hHmeas.aestronglyMeasurable hmap.measurable.aemeasurable).2
    have hscaled := hint.const_mul A⁻¹
    refine hscaled.congr (.of_forall fun t => ?_)
    change A⁻¹ * nestedAngleIntegrand (N := N) q γ c (fun _ => R / 2) (fun _ => 1) t = _
    rw [nestedAngleIntegrand_at_one]
    change A⁻¹ * (A * H (fun i => (t i).1)) = H (fun i => (t i).1)
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  have heqH : (∫ t, nestedAngleIntegrand (N := N) q γ c (fun _ => R / 2) (fun _ => 1) t
      ∂angleMeasure k) = A * (∫ t, H t ∂μ) := by
    simp_rw [nestedAngleIntegrand_at_one, integral_const_mul]
    refine congrArg (A * ·) ?_
    exact (hmap.map_eq ▸ integral_map hmap.measurable.aemeasurable hHmeas.aestronglyMeasurable).symm
  have hchange : (∫ t, G t ∂angleVolume k) = ∫ t, H t ∂μ := by
    have hh := integral_initial_circle_angles (fun i => (a i).1) R (by linarith only [hr])
      (nestedCoefficient N k q γ)
    have hμ : (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun _ => Icc 0 1) = angleVolume k :=
      Measure.restrict_pi_pi _ _
    simp only [IntegrableOn, hμ] at hh
    exact hh hG hH
  rw [← heq, heqH, hchange]

end
end

section
open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private theorem sectorBreak_partition {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    (Pairwise fun i j : Fin 4 =>
      Disjoint (Ioc (sectorBreak s i.castSucc) (sectorBreak s i.succ))
        (Ioc (sectorBreak s j.castSucc) (sectorBreak s j.succ))) ∧
      (⋃ j : Fin 4, Ioc (sectorBreak s j.castSucc) (sectorBreak s j.succ)) = Ioc 0 1 := by
  have hm := (sectorBreak_strictMono hs).monotone
  refine ⟨?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hm (by
        change (i.1 + 1 : ℕ) ≤ j.1
        exact h))
    · exact (Ioc_disjoint_Ioc_of_le (hm (by
        change (j.1 + 1 : ℕ) ≤ i.1
        exact h))).symm
  · ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(show 0 ≤ sectorBreak s j.castSucc from hm (Fin.zero_le _)).trans_lt hj.1,
        hj.2.trans (show sectorBreak s j.succ ≤ 1 from hm (Fin.le_last _))⟩
    · intro ht
      by_cases h₀ : t ≤ s
      · exact ⟨0, ht.1, h₀⟩
      by_cases h₁ : t ≤ 1 / 2
      · exact ⟨1, lt_of_not_ge h₀, h₁⟩
      by_cases h₂ : t ≤ 1 - s
      · exact ⟨2, lt_of_not_ge h₁, h₂⟩
      exact ⟨3, lt_of_not_ge h₂, ht.2⟩

private def sectorPiece (cap positive : Bool) : Fin 4 :=
  if cap then (if positive then 2 else 1) else (if positive then 0 else 3)

private def sectorPieces (k : ℕ) : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin k → Fin 4) where
  toFun b i := sectorPiece (b.1 i) (b.2 i)
  invFun b := (fun i => sectorCap (b i), fun i => decide (b i = 0 ∨ b i = 2))
  left_inv b := by
    have hcap (c p : Bool) : sectorCap (sectorPiece c p) = c := by cases c <;> cases p <;> rfl
    have hpos (c p : Bool) : decide (sectorPiece c p = 0 ∨ sectorPiece c p = 2) = p := by
      cases c <;> cases p <;> rfl
    exact Prod.ext (funext fun i => hcap (b.1 i) (b.2 i)) (funext fun i => hpos (b.1 i) (b.2 i))
  right_inv b := by
    funext i
    dsimp only
    generalize b i = j
    fin_cases j <;> rfl

private theorem sliceDomain_partition (R : ℝ) (hR : 0 < R) (cap : Bool) :
    let d := if cap then φ else R
    sliceDomain R cap = Icc (-d) d ∧
      Pairwise (fun i j : Bool => Disjoint
        (Ioc (sectorLower R (sectorPiece cap i)) (sectorUpper R (sectorPiece cap i)))
        (Ioc (sectorLower R (sectorPiece cap j)) (sectorUpper R (sectorPiece cap j)))) ∧
      (⋃ j : Bool, Ioc (sectorLower R (sectorPiece cap j)) (sectorUpper R (sectorPiece cap j))) =
        Ioc (-d) d := by
  intro d
  have hd : 0 ≤ d := by
    cases cap
    · exact hR.le
    · exact φ_pos.le
  have hl : sectorLower R (sectorPiece cap false) = -d ∧
      sectorLower R (sectorPiece cap true) = 0 := by cases cap <;> exact ⟨rfl, rfl⟩
  have hu : sectorUpper R (sectorPiece cap false) = 0 ∧
      sectorUpper R (sectorPiece cap true) = d := by cases cap <;> exact ⟨rfl, rfl⟩
  refine ⟨by cases cap <;> rfl, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [hl.1, hl.2, hu.1, hu.2]
      exact Ioc_disjoint_Ioc_of_le le_rfl
    · rw [hl.1, hl.2, hu.1, hu.2]
      exact (Ioc_disjoint_Ioc_of_le (a := -d) (d := d) le_rfl).symm
    · exact (hij rfl).elim
  · rw [show (⋃ j : Bool, Ioc (sectorLower R (sectorPiece cap j)) (sectorUpper R (sectorPiece cap j))) =
      Ioc (-d) 0 ∪ Ioc 0 d by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨j, hj⟩
          cases j
          · exact Or.inl (hl.1 ▸ hu.1 ▸ hj)
          · exact Or.inr (hl.2 ▸ hu.2 ▸ hj)
        · rintro (h | h)
          · exact ⟨false, hl.1.symm ▸ hu.1.symm ▸ h⟩
          · exact ⟨true, hl.2.symm ▸ hu.2.symm ▸ h⟩]
    exact Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hd) hd

private theorem vertMomentIntegrand_eq (N k : ℕ) (q : QParameter) (γ : PositiveTime) (z : Fin k → ℂ × ℂ) :
    vertMomentIntegrand N k q γ z =
      nestedCoefficient N k q γ (fun i => (z i).1) * ∏ i, (z i).2 := by
  simp only [vertMomentIntegrand, nestedCoefficient, div_eq_mul_inv, Finset.prod_mul_distrib]
  ac_rfl

/-- At the sector endpoint in BCF `vertLines`, each coordinate is
integrated on the ray pair or the closing arc with its oriented tangent. -/
private theorem vertLines_sector_integral (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1)
    (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) :
    let G := fun t : Fin k → ℝ =>
      nestedCoefficient N k q γ (fun i => interpolatedContour (a i).1 R 1 (t i)) *
        ∏ i, deriv (interpolatedContour (a i).1 R 1) (t i)
    Integrable G (angleVolume k) ∧
      (∀ cap, Integrable (sliceIntegrand N k q γ a R cap)) ∧
      (∫ t, G t ∂angleVolume k) = ∑ cap : Fin k → Bool, ∫ t, sliceIntegrand N k q γ a R cap t := by
  intro G
  have hG := (vertLines_bounded N k q γ a ha R hR).1 1 (by norm_num)
  have hI := (vertLines_sum_limit N k q γ a ha).1 R hR
  refine ⟨hG, hI, ?_⟩
  have hR0 := (div_pos two_pos (sub_pos.mpr q.2.2)).trans_le hR
  obtain ⟨s, hs, hswitch⟩ := exists_sector_switch R hR0
  let l := fun j : Fin 4 => sectorBreak s j.castSucc
  let u := fun j : Fin 4 => sectorBreak s j.succ
  let H := fun (cap : Fin k → Bool) (t : Fin k → ℝ) =>
    vertMomentIntegrand N k q γ (fun i => sliceChart (a i).1 R (cap i) (t i))
  rcases sectorBreak_partition hs with ⟨hdisj, hcover⟩
  have hμ : (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun _ => Icc 0 1) = angleVolume k :=
    Measure.restrict_pi_pi _ _
  have hG' : IntegrableOn G (univ.pi fun _ => Icc 0 1) := by
    simpa only [IntegrableOn, hμ] using hG
  rw [← hμ, (integral_box_partition (fun _ => 0) (fun _ => 1) (fun _ => l) (fun _ => u)
    (fun _ => hdisj) (fun _ => hcover) G hG').2]
  let d := fun (cap : Bool) => if cap then φ else R
  have hDomain (cap : Bool) : sliceDomain R cap = Icc (-d cap) (d cap) :=
    (sliceDomain_partition R hR0 cap).1
  have hsum (cap : Fin k → Bool) :
      (∀ b : Fin k → Bool, IntegrableOn (H cap) (univ.pi fun i => Icc
        (sectorLower R (sectorPiece (cap i) (b i))) (sectorUpper R (sectorPiece (cap i) (b i))))) ∧
      (∫ t, sliceIntegrand N k q γ a R cap t) = ∑ b : Fin k → Bool,
        ∫ t in (univ : Set (Fin k)).pi (fun i => Icc
          (sectorLower R (sectorPiece (cap i) (b i))) (sectorUpper R (sectorPiece (cap i) (b i)))), H cap t := by
    have hm : MeasurableSet ((univ : Set (Fin k)).pi fun i => sliceDomain R (cap i)) := by
      simp only [hDomain]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hi := (integrable_indicator_iff hm).1 (hI cap)
    change IntegrableOn (H cap) _ at hi
    simp only [hDomain] at hi
    change _ ∧ (∫ t, ((univ : Set (Fin k)).pi fun i => sliceDomain R (cap i)).indicator (H cap) t) = _
    rw [integral_indicator hm]
    simp only [hDomain]
    exact integral_box_partition (fun i => -d (cap i)) (fun i => d (cap i))
      (fun i j => sectorLower R (sectorPiece (cap i) j)) (fun i j => sectorUpper R (sectorPiece (cap i) j))
      (fun i => (sliceDomain_partition R hR0 (cap i)).2.1)
      (fun i => (sliceDomain_partition R hR0 (cap i)).2.2) (H cap) hi
  simp_rw [fun cap => (hsum cap).2]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (sectorPieces k).symm _ _ fun b => ?_
  let cap := fun i => sectorCap (b i)
  let p := fun i => sectorParameter R (b i)
  have hc (i) : sectorPiece (((sectorPieces k).symm b).1 i) (((sectorPieces k).symm b).2 i) = b i :=
    congrFun ((sectorPieces k).apply_symm_apply b) i
  simp only [hc]
  change (∫ t in (univ : Set (Fin k)).pi (fun i => Icc (l (b i)) (u (b i))), G t) =
    ∫ t in (univ : Set (Fin k)).pi (fun i => Icc (sectorLower R (b i)) (sectorUpper R (b i))), H cap t
  have hpiece := (hsum ((sectorPieces k).symm b).1).1 ((sectorPieces k).symm b).2
  simp only [hc] at hpiece
  have hchange := integral_chart_substitution (fun i => l (b i)) (fun i => u (b i))
    (fun i => sectorLower R (b i)) (fun i => sectorUpper R (b i)) p
    (fun i => deriv (p i)) (fun i => sectorParameter_bijOn R hR0 hs hswitch (b i))
    (fun i _ ht => sectorParameter_deriv R hR0 hs (b i) ht) (H cap) hpiece
  refine Eq.trans ?_ hchange.2.symm
  rw [← restrict_box_Ioo_eq_Icc]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  intro t ht
  have hp (i) := sectorParameter_position (a i).1 R hR0 hs hswitch (b i) (mem_univ_pi.mp ht i)
  have hd (i) := sectorParameter_tangent (a i).1 R hR0 hs hswitch (b i) (mem_univ_pi.mp ht i)
  change G t = ((∏ i, deriv (p i) (t i) : ℝ) : ℂ) * H cap (fun i => p i (t i))
  rw [Complex.ofReal_prod]
  simp only [G, H, vertMomentIntegrand_eq, hp, hd, p, cap, Finset.prod_mul_distrib]
  ac_rfl

/-- BCF `vertLines` for the zero-drift moment. First deform the nested
circles to bounded sectors, then remove the closing arcs by the product bound. -/
private theorem qWhittaker_last_moment_vertLines (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1) :
    Integrable (rayIntegrand N k q γ a) ∧
      Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))) (qWhittakerLaw N q γ) ∧
      ((-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k * (∫ t, rayIntegrand N k q γ a t)).re =
        ∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ) := by
  let R₀ := 2 / (1 - q.1)
  let A : ℂ := (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k
  let f := fun R => ∑ cap : Fin k → Bool, ∫ t, sliceIntegrand N k q γ a R cap t
  let M := ∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ)
  have hM := (vertLines_initial_moment N k q γ a ha R₀ le_rfl).2.1
  obtain ⟨_, hRay, hlim⟩ := vertLines_sum_limit N k q γ a ha
  refine ⟨hRay, hM, ?_⟩
  -- At every large cutoff, the bounded integral is exactly the moment.
  have hevent : (fun R => (A * f R).re) =ᶠ[atTop] fun _ => M := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hcircle := (vertLines_initial_moment N k q γ a ha R hR).2.2
    have hbounded := (vertLines_bounded N k q γ a ha R hR).2
    have hsector := (vertLines_sector_integral N k q γ a ha R hR).2.2
    dsimp only [f]
    rw [← hsector, ← hbounded]
    exact hcircle
  have hcont : Continuous (fun z : ℂ => (A * z).re) :=
    Complex.continuous_re.comp (continuous_const.mul continuous_id)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr' hevent.symm)

open scoped ComplexConjugate

private theorem qLaplaceContour_reflect (a t : ℝ) (ht : t ≠ 0) :
    (qLaplaceContour a (-t)).1 = conj (qLaplaceContour a t).1 ∧
      (qLaplaceContour a (-t)).2 = -conj (qLaplaceContour a t).2 := by
  constructor
  · simp only [qLaplaceContour, abs_neg, mul_neg, Complex.ofReal_neg, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add, mul_neg]
  · rcases lt_or_gt_of_ne ht with hn | hp
    · simp only [qLaplaceContour, ite_eq_left hn, ite_eq_right (by linarith : ¬ -t < 0),
        map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
      ring
    · simp only [qLaplaceContour, ite_eq_right hp.not_gt, ite_eq_left (neg_neg_of_pos hp),
        map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
      ring

private theorem nestedCoefficient_conj (N k : ℕ) (q : QParameter) (γ : PositiveTime) (z : Fin k → ℂ) :
    conj (nestedCoefficient N k q γ z) = nestedCoefficient N k q γ (fun i => conj (z i)) := by
  simp only [nestedCoefficient, map_prod, map_mul, map_div₀, map_sub, map_pow, map_one,
    Complex.conj_ofReal, ← Complex.exp_conj, apply_ite]

/-- Reflection of all real contour parameters in BCF `vertLines`
preserves the normalized integral under complex conjugation. -/
private theorem qWhittaker_vertLines_integral_real (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (hint : Integrable (rayIntegrand N k q γ a)) :
    let X := (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k * (∫ t, rayIntegrand N k q γ a t)
    conj X = X := by
  intro X
  let A : ℂ := (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k
  let H := fun t => A * rayIntegrand N k q γ a t
  have hH : Integrable H := hint.const_mul A
  have hX : X = ∫ t, H t := (integral_const_mul A (rayIntegrand N k q γ a)).symm
  have hA : conj A = (-1 : ℂ) ^ k * A := by
    have h : conj (-(2 * (Real.pi : ℂ) * I)) = - (-(2 * (Real.pi : ℂ) * I)) := by
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    dsimp only [A]
    rw [map_pow, map_inv₀, h, inv_neg, ← neg_one_mul ((-(2 * (Real.pi : ℂ) * I))⁻¹), mul_pow]
  have hreflect : (fun t : Fin k → ℝ => conj (H t)) =ᵐ[volume] fun t => H (-t) := by
    have hne : ∀ᵐ t : Fin k → ℝ, ∀ i, t i ≠ 0 := eventually_all.mpr fun i =>
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => (volume : Measure ℝ)) (i := i) |>.eventually
        ((volume : Measure ℝ).ae_ne 0)
    filter_upwards [hne] with t ht
    have hrel (i) := qLaplaceContour_reflect (a i).1 (t i) (ht i)
    simp only [H, rayIntegrand, vertMomentIntegrand_eq, map_mul, hA, nestedCoefficient_conj,
      map_prod, Pi.neg_apply, fun i => (hrel i).1, fun i => (hrel i).2, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [hX, ← integral_conj, integral_congr_ae hreflect]
  have hneg := Measure.measurePreserving_neg (volume : Measure (Fin k → ℝ))
  have hm : AEStronglyMeasurable H (Measure.map Neg.neg (volume : Measure (Fin k → ℝ))) := by
    rw [hneg.map_eq]
    exact hH.aestronglyMeasurable
  have he := integral_map hneg.measurable.aemeasurable hm
  rw [hneg.map_eq] at he
  exact he.symm

/-- The complex-valued form of BCF `vertLines` used in the residue expansion. -/
private theorem qWhittaker_last_moment_vertLines_complex (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1) :
    Integrable (rayIntegrand N k q γ a) ∧
      Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))) (qWhittakerLaw N q γ) ∧
      (-(2 * (Real.pi : ℂ) * I))⁻¹ ^ k * (∫ t, rayIntegrand N k q γ a t) =
        Complex.ofReal (∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ)) := by
  obtain ⟨hint, hm, hre⟩ := qWhittaker_last_moment_vertLines N k q γ a ha
  refine ⟨hint, hm, ?_⟩
  have heq := Complex.conj_eq_iff_re.mp (qWhittaker_vertLines_integral_real N k q γ a hint)
  rw [← hre]
  exact heq.symm

end
end
