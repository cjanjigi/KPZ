module

public import PathLaws.LastPassage.BrownianContinuumLimitMetricComposition

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Uniform distant-seam decay localizes every attaining seam over a compact set
of parents, including the empty set (DOV L:metric-strong). -/
theorem brownian_all_maximizers_localized_of_decay
    (g : C(X, ℝ))
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A)
    (K : Set X) (hK : IsCompact K) :
    ∃ Z : ℝ, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (⟨![x, y, t, s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
      g ⟨![x, y, t, s], htr.trans hrs⟩ =
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ → |z| ≤ Z := by
  -- Compactness bounds every coordinate and the continuous parent values.
  have hcoord (i : Fin 4) : ∃ M : ℝ, ∀ p ∈ K, |p.1 i| ≤ M := by
    have hc := hK.image ((continuous_apply i).comp continuous_subtype_val)
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
    exact ⟨M, fun p hp => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hM _ ⟨p, hp, rfl⟩⟩
  obtain ⟨M₀, h₀⟩ := hcoord 0
  obtain ⟨M₁, h₁⟩ := hcoord 1
  obtain ⟨M₂, h₂⟩ := hcoord 2
  obtain ⟨M₃, h₃⟩ := hcoord 3
  have hc := hK.image g.continuous
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  -- Both distant children lie below half the parent lower bound, with slack.
  obtain ⟨Z, hZ⟩ := hdecay (max M₀ M₁) (-M₂) M₃ (-B / 2 - 1)
  refine ⟨max Z 0, ?_⟩
  intro x y t r s htr hrs hp z heq
  by_contra hn
  have hz : Z ≤ |z| := (le_max_left Z 0).trans (le_of_not_ge hn)
  have hx : |x| ≤ max M₀ M₁ := (h₀ _ hp).trans (le_max_left _ _)
  have hy : |y| ≤ max M₀ M₁ := (h₁ _ hp).trans (le_max_right _ _)
  have ht : -M₂ ≤ t := by have h := h₂ _ hp; change |t| ≤ M₂ at h; linarith [neg_abs_le t]
  have hs : s ≤ M₃ := by have h := h₃ _ hp; change |s| ≤ M₃ at h; linarith [le_abs_self s]
  have hl := (hZ x z t r hx hz ht (hrs.le.trans hs) htr).1
  have hr := (hZ y z r s hy hz (ht.trans htr.le) hs hrs).2
  have hb := hB _ ⟨_, hp, rfl⟩
  simp only [Real.norm_eq_abs] at hb
  linarith [neg_abs_le (g ⟨![x, y, t, s], htr.trans hrs⟩)]

/-- The certified Brownian limit has simultaneous compact localization of all
attaining seams, by `brownian_limit_distant_seam_decay` (DOV L:metric-strong). -/
theorem brownian_limit_all_maximizers_localized
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : ProbabilityTheory.iIndepFun W μ) (P : ProbabilityMeasure C(X, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (q j)) (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ K : Set X, IsCompact K →
      ∃ Z : ℝ, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
        (⟨![x, y, t, s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
        g ⟨![x, y, t, s], htr.trans hrs⟩ =
          g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ → |z| ≤ Z := by
  filter_upwards [brownian_limit_distant_seam_decay μ W hW hind P φ hφ hlim] with g hg
  exact fun K hK => brownian_all_maximizers_localized_of_decay g hg K hK

/-- The Brownian subsequential law has independent slabs, attained composition,
and simultaneous localization of every attaining seam on compact parent sets,
by `brownian_limit_slab_independence_and_metric_composition` and
`brownian_limit_all_maximizers_localized` (DOV L:metric-strong). -/
theorem brownian_limit_slab_composition_and_all_maximizer_localization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure) ∧
      (∀ (ι : Type) (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
        [∀ i, SecondCountableTopology (Y i)] [∀ i, LocallyCompactSpace (Y i)]
        (c : ∀ i, C(Y i, X)) (a b : ι → ℝ),
        (∀ i y, a i ≤ (c i y).1 2) → (∀ i y, (c i y).1 3 ≤ b i) →
        (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) => g.comp (c i)) P.toMeasure) ∧
      (∀ᵐ g ∂P.toMeasure,
        (∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
          ∃ z : ℝ, (∀ w : ℝ, g ⟨![x, w, t, r], htr⟩ + g ⟨![w, y, r, s], hrs⟩ ≤
            g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) ∧
            g ⟨![x, y, t, s], htr.trans hrs⟩ =
              g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) ∧
        (∀ K : Set X, IsCompact K → ∃ Z : ℝ,
          ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
            (⟨![x, y, t, s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
            g ⟨![x, y, t, s], htr.trans hrs⟩ =
              g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ → |z| ≤ Z)) := by
  -- Retain the law, subsequence, slab certificate, and composition event.
  obtain ⟨P, φ, hφ, hslab, hindep, hcomp⟩ :=
    brownian_limit_slab_independence_and_metric_composition μ W hW hind
  refine ⟨P, φ, hφ, hslab, hindep, ?_⟩
  -- The same finite-dimensional certificate gives localization on that law.
  have hloc := brownian_limit_all_maximizers_localized μ W hW hind P φ hφ
    (brownian_slab_fdd_to_fdd μ W P φ hslab)
  filter_upwards [hcomp, hloc] with g hc hl
  exact ⟨hc, hl⟩

end PathLaws.DL
