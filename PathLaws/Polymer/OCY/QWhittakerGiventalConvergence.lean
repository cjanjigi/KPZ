module

public import PathLaws.Polymer.OCY.QWhittakerRecursion
public import PathLaws.Whittaker.RowGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Convergence of the centered Givental sums -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY PathLaws.Whittaker
open scoped BigOperators ENNReal Topology Classical

namespace KPZErgodicity.GridTail

noncomputable section

/-- In Borodin–Corwin `epsreceqn`, a fixed box of centered lower rows
satisfies the moving interlacing inequalities when the upper row stays
in the same box and the mesh is sufficiently small. -/
private theorem eventually_interlaces_of_centered_rows_bounded
    (N : ℕ) (τ : PositiveTime) (R : ℝ) :
    ∀ᶠ ε : PositiveTime in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ∀ (lam : QPartition (N + 1)) (mu : QPartition N),
        (∀ j, |qWhittakerRescale (N + 1) τ ε lam j| ≤ R) →
        (∀ j, |qWhittakerRescale N τ ε mu j| ≤ R) →
        ∀ i : Fin (N + 1), mu.1 i ≤ lam.1 i.castSucc ∧ lam.1 i.succ ≤ mu.1 i := by
  -- The logarithmic expansion of the interlacing window is uniform in the entries.
  have hlog := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_comap : Tendsto (Subtype.val : PositiveTime → ℝ)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)))
  filter_upwards [(tendsto_atBot.1 hlog) (-2 * R)] with ε hε lam mu htop hlower i
  change Real.log ε.1 ≤ -2 * R at hε
  -- Use real differences so that the identities precede the natural-number inequalities.
  have hleft :
      qWhittakerRescale (N + 1) τ ε lam i.castSucc - qWhittakerRescale N τ ε mu i =
        ε.1 * ((lam.1 i.castSucc : ℝ) - mu.1 i) + Real.log ε.1 := by
    simp only [qWhittakerRescale, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hright :
      qWhittakerRescale N τ ε mu i - qWhittakerRescale (N + 1) τ ε lam i.succ =
        ε.1 * ((mu.1 i : ℝ) - lam.1 i.succ) + Real.log ε.1 := by
    simp only [qWhittakerRescale, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  -- The box bounds both centered gaps from below by minus twice its radius.
  have h₁ : 0 ≤ ε.1 * ((lam.1 i.castSucc : ℝ) - mu.1 i) :=
    by linarith only [hleft, hε, (abs_le.mp (htop i.castSucc)).1, (abs_le.mp (hlower i)).2]
  have h₂ : 0 ≤ ε.1 * ((mu.1 i : ℝ) - lam.1 i.succ) :=
    by linarith only [hright, hε, (abs_le.mp (hlower i)).1, (abs_le.mp (htop i.succ)).2]
  exact ⟨Nat.cast_le.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ ε.2)),
    Nat.cast_le.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂ ε.2))⟩

/-- For the moving lattice in Borodin–Corwin `qwhitconvTHM`, convergence
of the two centered rows suffices for the normalized branching-weight limit. -/
private theorem tendsto_skew_row_of_centered_rows_tendsto (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition (N + 1)) (mu : PositiveTime → QPartition N)
    (x : TodaState (N + 1)) (y : TodaState N)
    (hx : Tendsto (fun ε => qWhittakerRescale (N + 1) τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x))
    (hy : Tendsto (fun ε => qWhittakerRescale N τ ε (mu ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y)) :
    Tendsto (fun ε : PositiveTime =>
      let q := qWhittakerQ ε
      ∏ i : Fin (N + 1),
        qPochhammerInf q q.1 *
          qPochhammer q q.1 ((lam ε).1 i.castSucc - (lam ε).1 i.succ) /
          (qPochhammer q q.1 ((lam ε).1 i.castSucc - (mu ε).1 i) *
            qPochhammer q q.1 ((mu ε).1 i - (lam ε).1 i.succ)))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (↑(Real.exp (-(∑ i, (Real.exp (y i - x i.castSucc) +
          Real.exp (x i.succ - y i))))) : ℂ)) := by
  classical
  let R := max ‖x‖ ‖y‖ + 1
  have hRx : ‖x‖ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hRy : ‖y‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  -- Convergent centered rows eventually lie in a fixed box.
  let interlaces (ε : PositiveTime) : Prop :=
    ∀ i : Fin (N + 1), (mu ε).1 i ≤ (lam ε).1 i.castSucc ∧ (lam ε).1 i.succ ≤ (mu ε).1 i
  have hgood : ∀ᶠ ε in comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ)), interlaces ε := by
    filter_upwards [eventually_interlaces_of_centered_rows_bounded N τ R,
      hx.norm.eventually_lt_const hRx, hy.norm.eventually_lt_const hRy] with ε h hεx hεy
    refine h (lam ε) (mu ε) (fun j => ?_) (fun j => ?_)
    · exact ((norm_le_pi_norm _ j).trans hεx.le).trans_eq rfl
    · exact ((norm_le_pi_norm _ j).trans hεy.le).trans_eq rfl
  -- Fill the exceptional meshes with zero partitions to apply the all-mesh row theorem.
  let upper (ε : PositiveTime) : QPartition (N + 1) :=
    if interlaces ε then lam ε else ⟨fun _ => 0, antitone_const⟩
  let lower (ε : PositiveTime) : QPartition N :=
    if interlaces ε then mu ε else ⟨fun _ => 0, antitone_const⟩
  have hall (ε : PositiveTime) (i : Fin (N + 1)) :
      (lower ε).1 i ≤ (upper ε).1 i.castSucc ∧ (upper ε).1 i.succ ≤ (lower ε).1 i := by
    by_cases he : interlaces ε
    · simpa only [upper, lower, ite_eq_left he] using he i
    · simp only [upper, lower, ite_eq_right he, le_refl, and_self]
  have hupper : Tendsto (fun ε => qWhittakerRescale (N + 1) τ ε (upper ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x) :=
    hx.congr' (hgood.mono fun ε he => by simp only [upper, ite_eq_left he])
  have hlower : Tendsto (fun ε => qWhittakerRescale N τ ε (lower ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y) :=
    hy.congr' (hgood.mono fun ε he => by simp only [lower, ite_eq_left he])
  exact (tendsto_qWhittaker_skew_row N τ upper lower x y hall hupper hlower).congr'
    (hgood.mono fun ε he => by simp only [upper, lower, ite_eq_left he])

/-- Each real row is eventually in a cell of the moving partition lattice
in Borodin–Corwin `epsreceqn`. Its lower vertex converges to the row. -/
theorem exists_qWhittaker_lattice_cell (N : ℕ) (τ : PositiveTime) (x : TodaState N) :
    ∃ lam : PositiveTime → QPartition N,
      (∀ᶠ ε : PositiveTime in comap Subtype.val (𝓝[>] (0 : ℝ)),
        ∀ i, 0 ≤ x i - qWhittakerRescale N τ ε (lam ε) i ∧
          x i - qWhittakerRescale N τ ε (lam ε) i < ε.1) ∧
      Tendsto (fun ε => qWhittakerRescale N τ ε (lam ε))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x) := by
  classical
  let L := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  have hnear : Tendsto (Subtype.val : PositiveTime → ℝ) L (𝓝[>] (0 : ℝ)) := tendsto_comap
  have ht : Tendsto (Subtype.val : PositiveTime → ℝ) L (𝓝 0) :=
    hnear.mono_right nhdsWithin_le_nhds
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hnear
  have hmulLog : Tendsto (fun ε : PositiveTime => Real.log ε.1 * ε.1) L (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hnear
  let scaled (ε : PositiveTime) (i : Fin (N + 1)) :=
    τ.1 + ε.1 * x i - ((N : ℝ) - 2 * i.val) * (Real.log ε.1 * ε.1)
  let raw (ε : PositiveTime) (i : Fin (N + 1)) := scaled ε i / ε.1^2
  let p (ε : PositiveTime) (i : Fin (N + 1)) := ⌊raw ε i⌋₊
  -- The time translation eventually makes every coordinate nonnegative.
  have hpos : ∀ᶠ ε in L, ∀ i, 0 ≤ scaled ε i := by
    apply Filter.eventually_all.2
    intro i
    have hlim : Tendsto (fun ε => scaled ε i) L (𝓝 τ.1) := by
      simpa only [scaled, zero_mul, add_zero, mul_zero, sub_zero] using
        ((tendsto_const_nhds (x := τ.1)).add (ht.mul_const (x i))).sub
          (hmulLog.const_mul ((N : ℝ) - 2 * i.val))
    exact (hlim.eventually_const_lt τ.2).mono fun _ h => h.le
  -- The logarithmic offsets eventually make consecutive integer entries ordered.
  have hmono : ∀ᶠ ε in L, Antitone (p ε) := by
    have hgap : ∀ᶠ ε in L, ∀ i : Fin N, Real.log ε.1 ≤ (x i.castSucc - x i.succ) / 2 :=
      Filter.eventually_all.2 fun i => tendsto_atBot.1 hlog _
    filter_upwards [hgap] with ε hg
    rw [Fin.antitone_iff_succ_le]
    intro i
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ (sq_nonneg ε.1)
    have hm := mul_nonneg ε.2.le (show 0 ≤ x i.castSucc - x i.succ - 2 * Real.log ε.1 by
      linarith only [hg i])
    simp only [scaled, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    nlinarith only [hm]
  let lam (ε : PositiveTime) : QPartition N :=
    if h : Antitone (p ε) then ⟨p ε, h⟩ else ⟨fun _ => 0, antitone_const⟩
  have hcell : ∀ᶠ ε in L, ∀ i, 0 ≤ x i - qWhittakerRescale N τ ε (lam ε) i ∧
      x i - qWhittakerRescale N τ ε (lam ε) i < ε.1 := by
    filter_upwards [hpos, hmono] with ε hp hm i
    have heq :
        x i - qWhittakerRescale N τ ε (lam ε) i = ε.1 * (raw ε i - (p ε i : ℝ)) := by
      simp only [lam, dite_eq_left hm, raw, scaled, qWhittakerRescale]
      field_simp [ε.2.ne']
      ring
    have hr : 0 ≤ raw ε i := div_nonneg (hp i) (sq_nonneg _)
    rw [heq]
    exact ⟨mul_nonneg ε.2.le (sub_nonneg.mpr (Nat.floor_le hr)),
      (mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)) ε.2).trans_eq
        (mul_one _)⟩
  refine ⟨lam, hcell, tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  exact hcell.mono fun ε he => by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (he i).1]
    exact (he i).2.le

/-- In the compact Riemann-sum step of Borodin–Corwin `qwhitconvTHM`,
the step function of a finite set of mesh vertices is integrable and has
exactly the corresponding lattice sum as its integral. At a point of
one of the disjoint cells it equals the value at that cell's vertex. -/
theorem finite_mesh_sum_as_integral {ι κ : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 < h) (offset : ι → ℝ) (s : Finset κ)
    (index : κ → ι → ℤ) (hindex : Set.InjOn index (↑s : Set κ)) (f : κ → ℂ) :
    let step := fun t : ι → ℝ => ∑ k ∈ s,
      (Set.pi Set.univ (fun i => Ico (offset i + h * index k i)
        (offset i + h * index k i + h))).indicator (fun _ => f k) t
    Integrable step ∧ (∫ t, step t) = (h : ℂ)^Fintype.card ι * (∑ k ∈ s, f k) ∧
      ∀ k ∈ s, ∀ t : ι → ℝ, (∀ i, offset i + h * index k i ≤ t i ∧
        t i < offset i + h * index k i + h) → step t = f k := by
  let x (k : κ) (i : ι) := offset i + h * index k i
  let cell (k : κ) := Set.pi Set.univ fun i => Ico (x k i) (x k i + h)
  have hm (k : κ) : MeasurableSet (cell k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  -- Every cell has finite volume, equal to the product of its side lengths.
  have hv (k : κ) : volume (cell k) = ENNReal.ofReal (h ^ Fintype.card ι) := by
    change volume (Set.pi Set.univ (fun i => Ico (x k i) (x k i + h))) = _
    simp only [Real.volume_pi_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
      ENNReal.ofReal_pow hh.le]
  have hi (k : κ) : Integrable ((cell k).indicator (fun _ => f k)) := by
    apply IntegrableOn.integrable_indicator _ (hm k)
    exact integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top)
  change Integrable (fun t => ∑ k ∈ s, (cell k).indicator (fun _ => f k) t) ∧
    (∫ t, ∑ k ∈ s, (cell k).indicator (fun _ => f k) t) = _ ∧ _
  refine ⟨integrable_finsetSum s fun k _ => hi k, ?_, ?_⟩
  · rw [integral_finsetSum s (fun k _ => hi k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [integral_indicator (hm k), setIntegral_const, measureReal_def, hv,
        ENNReal.toReal_ofReal (pow_nonneg hh.le _), Complex.real_smul, Complex.ofReal_pow]
  · intro k hk t ht
    have hkt : t ∈ cell k := fun i _ => ht i
    have hfloor (l : κ) (hl : t ∈ cell l) (i : ι) :
        ⌊(t i - offset i) / h⌋ = index l i := by
      have hi' : x l i ≤ t i ∧ t i < x l i + h := hl i (Set.mem_univ i)
      apply Int.floor_eq_iff.mpr
      refine ⟨(le_div_iff₀ hh).2 ?_, (div_lt_iff₀ hh).2 ?_⟩ <;>
        dsimp only [x] at hi' <;> linarith only [hi'.1, hi'.2]
    change (∑ l ∈ s, (cell l).indicator (fun _ => f l) t) = f k
    rw [Finset.sum_eq_single_of_mem k hk]
    · exact Set.indicator_of_mem hkt _
    · intro l hl hlk
      refine Set.indicator_of_notMem (fun hlt => hlk (hindex hl hk ?_)) _
      exact funext fun i => (hfloor l hlt i).symm.trans (hfloor k hkt i)

/-- The full link in Borodin–Corwin `epsreceqn`, including its centered
spectral phase, converges to the Gauss–Givental link of `recWhit`. -/
theorem tendsto_centered_row_link (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition (N + 1)) (mu : PositiveTime → QPartition N)
    (x : TodaState (N + 1)) (y : TodaState N) (a : PositiveTime → ℝ) (b : ℝ)
    (hx : Tendsto (fun ε => qWhittakerRescale (N + 1) τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x))
    (hy : Tendsto (fun ε => qWhittakerRescale N τ ε (mu ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y))
    (ha : Tendsto a (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 b)) :
    Tendsto (fun ε : PositiveTime =>
      let q := qWhittakerQ ε
      Complex.exp (Complex.I * (a ε : ℂ) *
        ((trace (qWhittakerRescale (N + 1) τ ε (lam ε)) -
          trace (qWhittakerRescale N τ ε (mu ε)) : ℝ) : ℂ)) *
      ∏ i : Fin (N + 1),
        qPochhammerInf q q.1 *
          qPochhammer q q.1 ((lam ε).1 i.castSucc - (lam ε).1 i.succ) /
          (qPochhammer q q.1 ((lam ε).1 i.castSucc - (mu ε).1 i) *
            qPochhammer q q.1 ((mu ε).1 i - (lam ε).1 i.succ)))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (lambdaKernel N b x y)) := by
  -- Finite sums transfer convergence to the difference of the row traces.
  have htX := tendsto_finsetSum Finset.univ (fun i _ => tendsto_pi_nhds.1 hx i)
  have htY := tendsto_finsetSum Finset.univ (fun i _ => tendsto_pi_nhds.1 hy i)
  have hphase := ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha).const_mul
    Complex.I).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (htX.sub htY))
  -- Combine the phase limit with the normalized branching-weight limit.
  rw [lambdaKernel, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact hphase.cexp.mul (tendsto_skew_row_of_centered_rows_tendsto N τ lam mu x y hx hy)

open PathLaws.Macdonald (Interlaces partitionSize partitionsOfSize mem_partitionsOfSize)

/-- The rounding cells needed in Borodin–Corwin `epsreceqn` eventually
belong to the finite branching sum for any convergent upper row. -/
theorem exists_interlacing_lattice_cell (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition (N + 1)) (x : TodaState (N + 1)) (y : TodaState N)
    (hx : Tendsto (fun ε => qWhittakerRescale (N + 1) τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x)) :
    ∃ mu : PositiveTime → QPartition N,
      Tendsto (fun ε => qWhittakerRescale N τ ε (mu ε))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y) ∧
      ∀ᶠ ε : PositiveTime in comap Subtype.val (𝓝[>] (0 : ℝ)),
        mu ε ∈ ((Finset.range (partitionSize (lam ε) + 1)).biUnion fun d =>
          (partitionsOfSize N d).filter (fun nu => Interlaces nu.1 (lam ε).1)) ∧
        ∀ i, 0 ≤ y i - qWhittakerRescale N τ ε (mu ε) i ∧
          y i - qWhittakerRescale N τ ε (mu ε) i < ε.1 := by
  classical
  obtain ⟨mu, hcell, hy⟩ := exists_qWhittaker_lattice_cell N τ y
  refine ⟨mu, hy, ?_⟩
  let R := max ‖x‖ ‖y‖ + 1
  have hRx : ‖x‖ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hRy : ‖y‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  filter_upwards [hcell, eventually_interlaces_of_centered_rows_bounded N τ R,
    hx.norm.eventually_lt_const hRx, hy.norm.eventually_lt_const hRy] with ε hε hb hx' hy'
  have hmu := hb (lam ε) (mu ε)
    (fun j => (norm_le_pi_norm _ j).trans hx'.le) (fun j => (norm_le_pi_norm _ j).trans hy'.le)
  have hs : partitionSize (mu ε) ≤ partitionSize (lam ε) := by
    unfold partitionSize
    rw [Fin.sum_univ_castSucc (f := (lam ε).1)]
    exact (Finset.sum_le_sum fun i _ => (hmu i).1).trans (Nat.le_add_right _ _)
  exact ⟨Finset.mem_biUnion.mpr ⟨partitionSize (mu ε), Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
    Finset.mem_filter.mpr ⟨mem_partitionsOfSize.mpr rfl, hmu⟩⟩, hε⟩

/-- The coordinate offset of the centered lattice in Borodin–Corwin `epsreceqn`. -/
def rowOffset (N : ℕ) (τ ε : PositiveTime) (i : Fin (N + 1)) : ℝ :=
  -(ε.1 * (τ.1 / ε.1 ^ 2)) + ((N : ℝ) - 2 * i.val) * Real.log ε.1

/-- The integer coordinate of a centered lattice vertex in `epsreceqn`. -/
def rowIndex {N : ℕ} (mu : QPartition N) (i : Fin (N + 1)) : ℤ := mu.1 i

private theorem rowIndex_injective (N : ℕ) : Function.Injective (@rowIndex N) := by
  intro mu nu h
  apply Subtype.ext
  exact funext fun i => Int.ofNat_inj.mp (congrFun h i)

/-- The left-closed mesh cell used in the Riemann sums of `qwhitconvTHM`. -/
def rowCell (N : ℕ) (τ ε : PositiveTime) (mu : QPartition N) : Set (TodaState N) :=
  Set.pi Set.univ fun i =>
    Ico (rowOffset N τ ε i + ε.1 * rowIndex mu i) (rowOffset N τ ε i + ε.1 * rowIndex mu i + ε.1)

/-- Membership in a Riemann-sum cell of `qwhitconvTHM` is a coordinatewise rounding bound. -/
theorem rowCell_mem_iff (N : ℕ) (τ ε : PositiveTime) (mu : QPartition N)
    (y : TodaState N) :
    y ∈ rowCell N τ ε mu ↔
      ∀ i, 0 ≤ y i - qWhittakerRescale N τ ε mu i ∧ y i - qWhittakerRescale N τ ε mu i < ε.1 := by
  have h (i : Fin (N + 1)) :
      rowOffset N τ ε i + ε.1 * rowIndex mu i = qWhittakerRescale N τ ε mu i := by
    simp only [rowOffset, rowIndex, Int.cast_natCast, qWhittakerRescale]
    ring
  simp only [rowCell, Set.mem_pi, Set.mem_univ, true_implies, h, Set.mem_Ico,
    sub_nonneg, sub_lt_iff_lt_add']

private def centeredLink (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (mu : QPartition N) (b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (b : ℂ) *
    ((trace (qWhittakerRescale (N + 1) τ ε lam) -
      trace (qWhittakerRescale N τ ε mu) : ℝ) : ℂ)) * centeredWeight N ε lam mu

private def rowTerm (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (a : TodaState (N + 1)) (mu : QPartition N) : ℂ :=
  centeredP N τ ε mu (Fin.init a) * centeredLink N τ ε lam mu (a (Fin.last (N + 1)))

private def rowStep (N : ℕ) (τ ε : PositiveTime) (lam : QPartition (N + 1))
    (a : TodaState (N + 1)) (y : TodaState N) : ℂ :=
  ∑ mu ∈ lowerRows N lam, (rowCell N τ ε mu).indicator (fun _ => rowTerm N τ ε lam a mu) y

/-- The step-function integral is the recursion `epsreceqn`. Each of its
disjoint cells carries the corresponding centered branching summand. -/
private theorem rowStep_spec (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (a : TodaState (N + 1)) :
    Integrable (rowStep N τ ε lam a) ∧
      (∫ y, rowStep N τ ε lam a y) = centeredP (N + 1) τ ε lam a ∧
      ∀ mu ∈ lowerRows N lam, ∀ y ∈ rowCell N τ ε mu,
        rowStep N τ ε lam a y = rowTerm N τ ε lam a mu := by
  have h := finite_mesh_sum_as_integral ε.1 ε.2 (rowOffset N τ ε) (lowerRows N lam)
    rowIndex (rowIndex_injective N).injOn (rowTerm N τ ε lam a)
  refine ⟨h.1, h.2.1.trans ?_, fun mu hm y hy => h.2.2 mu hm y
    (fun i => hy i (Set.mem_univ i))⟩
  rw [centeredP_succ_lowerRows, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro mu _
  simp only [rowTerm, centeredLink, mul_assoc]
  rfl

private theorem norm_centeredLink (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (mu : QPartition N) (a : ℝ) :
    ‖centeredLink N τ ε lam mu a‖ = ‖centeredWeight N ε lam mu‖ := by
  simp [centeredLink, Complex.norm_exp, Complex.mul_re]

/-- The bound from Borodin–Corwin `epsreceqnbound` gives one integrable
majorant for all step functions whose upper vertices stay in a fixed box. -/
private theorem rowStep_dom (N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ G : TodaState N → ℝ, Integrable G ∧
      ∀ (τ ε : PositiveTime), ε.1 ≤ 1 →
      ∀ (lam : QPartition (N + 1)) (a : TodaState (N + 1)),
      ‖qWhittakerRescale (N + 1) τ ε lam‖ ≤ R →
      ∀ y, ‖rowStep N τ ε lam a y‖ ≤ G y := by
  obtain ⟨A, hA, d, hd⟩ := centeredP_polynomial N
  let c := Real.exp (-1) / 2
  obtain ⟨B, hB, htail⟩ := row_tail_on_mesh_cell c (by dsimp only [c]; positivity) d
  let G (y : TodaState N) :=
    A * (B * (1 + R)^d)^(N + 1) * ∏ i, Real.exp (-boxDistance (R + 1) (y i))
  have hG : Integrable G :=
    (Integrable.fintype_prod (fun _ => integrable_box_tail (R + 1))).const_mul _
  refine ⟨G, hG, ?_⟩
  intro τ ε hε lam a hx y
  have hG₀ : 0 ≤ G y := by dsimp only [G]; positivity
  by_cases hcell : ∃ mu ∈ lowerRows N lam, y ∈ rowCell N τ ε mu
  · obtain ⟨mu, hm, hy⟩ := hcell
    rw [(rowStep_spec N τ ε lam a).2.2 mu hm y hy]
    let x := qWhittakerRescale (N + 1) τ ε lam
    let z := qWhittakerRescale N τ ε mu
    let E (i : Fin (N + 1)) := Real.exp (z i - x i.castSucc) + Real.exp (x i.succ - z i)
    have hw : ‖centeredWeight N ε lam mu‖ ≤ ∏ i, Real.exp (-(c * E i)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      exact norm_qWhittaker_skew_row_le N τ ε hε lam mu
        (interlaces_of_mem_lowerRows N lam mu hm)
    have hentry (i : Fin (N + 1)) : (1 + |z i|)^d * Real.exp (-(c * E i)) ≤
        B * (1 + R)^d * Real.exp (-boxDistance (R + 1) (y i)) := by
      apply htail R (x i.castSucc) (x i.succ) (z i) (y i) hR
        ((abs_le.mp ((norm_le_pi_norm x i.castSucc).trans hx)).2)
        ((abs_le.mp ((norm_le_pi_norm x i.succ).trans hx)).1)
      have hi := (rowCell_mem_iff N τ ε mu y).1 hy i
      rw [abs_of_nonneg hi.1]
      exact hi.2.le.trans hε
    have hBprod : (∏ _ : Fin (N + 1), B * (1 + R)^d) = (B * (1 + R)^d)^(N + 1) := by simp
    calc
      _ = ‖centeredP N τ ε mu (Fin.init a)‖ * ‖centeredWeight N ε lam mu‖ := by
        rw [rowTerm, norm_mul, norm_centeredLink]
      _ ≤ (A * ∏ i, (1 + |z i|)^d) * ∏ i, Real.exp (-(c * E i)) :=
        mul_le_mul (hd τ ε hε mu _) hw (norm_nonneg _) (by positivity)
      _ ≤ G y := by
        dsimp only [G]
        rw [mul_assoc, ← Finset.prod_mul_distrib, ← hBprod]
        conv_rhs => rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hentry i)) hA.le
  · have hz : rowStep N τ ε lam a y = 0 := Finset.sum_eq_zero fun mu hm =>
      Set.indicator_of_notMem (fun hy => hcell ⟨mu, hm, hy⟩) _
    rwa [hz, norm_zero]

/-- Borodin–Corwin `qwhitconvTHM` along converging centered partition rows
and real spectral rows, for the Plancherel time translation in `Qlemma`. -/
theorem tendsto_centeredP (N : ℕ) (τ : PositiveTime) :
    ∀ (lam : PositiveTime → QPartition N) (a : PositiveTime → TodaState N) (x b : TodaState N),
      Tendsto (fun ε => qWhittakerRescale N τ ε (lam ε))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x) →
      Tendsto a (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 b) →
      Tendsto (fun ε => centeredP N τ ε (lam ε) (a ε))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (giventalIntegral N x b)) := by
  induction N with
  | zero => exact tendsto_centeredP_zero τ
  | succ N ih =>
    intro lam a x b hx ha
    let L := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
    let R := ‖x‖ + 1
    obtain ⟨G, hGi, hG⟩ := rowStep_dom N R (by positivity)
    have hε : ∀ᶠ ε in L, ε.1 ≤ 1 := by
      have ht : Tendsto (Subtype.val : PositiveTime → ℝ) L (𝓝 0) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      exact (ht.eventually_lt_const zero_lt_one).mono fun _ h => h.le
    have hxB := hx.norm.eventually_lt_const (lt_add_one ‖x‖)
    have hs ε := rowStep_spec N τ ε (lam ε) (a ε)
    let F (y : TodaState N) :=
      giventalIntegral N y (Fin.init b) * lambdaKernel N (b (Fin.last (N + 1))) x y
    -- On a fixed point, read the mesh sum at the eventual interlacing cell.
    have hpoint (y : TodaState N) :
        Tendsto (fun ε => rowStep N τ ε (lam ε) (a ε) y) L (𝓝 (F y)) := by
      obtain ⟨mu, hy, hmu⟩ := exists_interlacing_lattice_cell N τ lam x y hx
      have hai : Tendsto (fun ε => Fin.init (a ε)) L (𝓝 (Fin.init b)) :=
        tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.1 ha i.castSucc
      have hal := tendsto_pi_nhds.1 ha (Fin.last (N + 1))
      have hlink := tendsto_centered_row_link N τ lam mu x y
        (fun ε => a ε (Fin.last (N + 1))) (b (Fin.last (N + 1))) hx hy hal
      have hp : Tendsto (fun ε => rowTerm N τ ε (lam ε) (a ε) (mu ε)) L (𝓝 (F y)) :=
        (ih mu (fun ε => Fin.init (a ε)) y (Fin.init b) hy hai).mul hlink
      apply hp.congr'
      filter_upwards [hmu] with ε hm
      exact ((hs ε).2.2 (mu ε) hm.1 y ((rowCell_mem_iff N τ ε (mu ε) y).2 hm.2)).symm
    -- The box majorant permits dominated convergence on the whole lower-row space.
    have hdom : ∀ᶠ ε in L, ∀ᵐ y ∂(volume : Measure (TodaState N)),
        ‖rowStep N τ ε (lam ε) (a ε) y‖ ≤ G y := by
      filter_upwards [hε, hxB] with ε he hxe
      exact ae_of_all _ (hG τ ε he (lam ε) (a ε) hxe.le)
    have hlim := tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun ε => (hs ε).1.aestronglyMeasurable) hdom hGi (ae_of_all _ hpoint)
    have htarget : (∫ y, F y) = giventalIntegral (N + 1) x b := by
      have h := (givental_succ_lambda N x (Fin.init b) (b (Fin.last (N + 1)))).2
      rw [Fin.snoc_init_self] at h
      rw [h]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    rw [htarget] at hlim
    exact hlim.congr fun ε => (hs ε).2.1

end

end KPZErgodicity.GridTail
