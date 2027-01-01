/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutPenalty
import LGTLean.Reduction.GroundStateGap
import LGTLean.Reduction.LowStateHeights

/-!
# A penalty that selects one of several nearly degenerate ground states

Let `H = d + T` have a gap `Δ` on a subspace `K` above finitely many states with energies in
`[E₀, E₀ + δ]` (`LGT.FluxTail.IsGappedGroundSpaceOn`), and let `W` be their span. For a gauge theory
`K` is the space of the gauge-invariant states. Let `Ã` be a bounded self-adjoint operator that maps
`W` to `W`, and `v` in `W` a normalized vector with `Ã v = m v`, such that the other values of `Ã`
on `W` differ from `m` by at least `ε`. Let `h` be a bounded self-adjoint operator with
`⟨y, h y⟩ ≥ (λ / 2) ‖Y y‖²`, where `Y` is within `η` of `Ã - m` and `λ ≥ 4 Δ / ε²`.

* `LGT.FluxTail.IsGappedGroundSpaceOn.penalty_form_le`:
  `⟨y, (H + h) y⟩ ≥ (E₀ - λ η² / 2) ‖y‖² + Δ (‖y‖² - |⟨v, y⟩|²)` for the finitely supported `y` in
  `K`.
* `LGT.FluxTail.exists_isGappedGroundStateOn_of_form`: **a bound of this kind and a trial state `v`
  give a unique ground state with a gap**: if `⟨y, H y⟩ ≥ E₀ ‖y‖² + g (‖y‖² - |⟨v, y⟩|²)` on `K`
  and `⟨v, H v⟩ ≤ E₀ + σ`, there is a ground state on `K` with a gap `g - 2 σ`, near `v`.
* `LGT.FluxTail.IsGappedGroundSpaceOn.exists_isGappedGroundStateOn_penalty`: **`H + h` has a unique
  ground state on `K` near `v`, with a gap close to `Δ`.**
* `LGT.FluxTail.norm_sq_cut_le_of_overlap`: the probabilities in this ground state are at most twice
  those in `v`, up to a small number.

The Hamiltonian has a ground state on `K` because its diagonal part tends to infinity there.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.LocalCutoff LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)}
  {B : ℕ → Set X}

/-- **A bound of the form on the finitely supported vectors extends to the domain.** -/
theorem form_le_of_forall_eq (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {a c : ℝ} {v : ℓ²(X, ℂ)}
    (h : ∀ y ∈ K, (Function.support y).Finite →
      a * ‖y‖ ^ 2 ≤ energyForm d T y + c * ‖⟪v, y⟫_ℂ‖ ^ 2) {x z : ℓ²(X, ℂ)} (hx : x ∈ K)
    (hz : ∀ k, z k = d k * x k + T x k) :
    a * ‖x‖ ^ 2 ≤ (⟪x, z⟫_ℂ).re + c * ‖⟪v, x⟫_ℂ‖ ^ 2 := by
  have h1 := tendsto_cut_of_monotone hB hmono hex x
  have h2 := tendsto_cut_of_monotone hB hmono hex (z - T x)
  have hd : ∀ M k, cut (B M) (z - T x) k = d k * cut (B M) x k := fun M k ↦ by
    by_cases hk : k ∈ B M
    · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, lp.coeFn_sub, Pi.sub_apply, hz,
        add_sub_cancel_right]
    · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero]
  have h3 := le_of_tendsto_of_tendsto' ((h1.norm.pow 2).const_mul a)
    ((((Complex.continuous_re.tendsto _).comp (h1.inner h2)).add
      ((Complex.continuous_re.tendsto _).comp (h1.inner ((T.continuous.tendsto _).comp h1)))).add
        (((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) h1).norm.pow 2 |>.const_mul c)) fun M ↦ by
    have h4 := h _ (hBK M x hx) ((hB M).subset fun k hk ↦
      by_contra fun h0 ↦ hk (cut_apply_of_notMem h0 _))
    rw [energyForm, tsum_diag_eq_inner (hd M)] at h4
    exact h4
  refine h3.trans (le_of_eq ?_)
  rw [← Complex.add_re, ← inner_add_right, sub_add_cancel]

/-- **A unique ground state with a gap from a bound of the form.** Let `d'` agree with `d` on the
configurations `S` that occur in `K` and tend to infinity, let `K` be closed and invariant under
`T`, the phases of `d` and the restrictions to finite sets that exhaust the configurations. Let `v`
in `K` be normalized and in the domain of `H = d + T`, with `⟨v, H v⟩ ≤ E₀ + σ`, and let
`E₀ ‖y‖² + g (‖y‖² - |⟨v, y⟩|²) ≤ ⟨y, H y⟩` for the finitely supported `y` in `K`, `g > 0`. Then
`H` has a normalized ground state `χ` on `K` with the gap `g - 2 σ`, its energy is in
`[E₀, E₀ + σ]`, and `g (1 - |⟨v, χ⟩|²) ≤ σ`. -/
theorem exists_isGappedGroundStateOn_of_form [K.HasOrthogonalProjection] {d' : X → ℝ} {S : Set X}
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {E₀ σ g : ℝ} (hg : 0 < g)
    {v z : ℓ²(X, ℂ)} (hv : v ∈ K) (hv1 : ‖v‖ = 1) (hz : ∀ k, z k = d k * v k + T v k)
    (hzv : (⟪v, z⟫_ℂ).re ≤ E₀ + σ)
    (hform : ∀ y ∈ K, (Function.support y).Finite →
      E₀ * ‖y‖ ^ 2 + g * (‖y‖ ^ 2 - ‖⟪v, y⟫_ℂ‖ ^ 2) ≤ energyForm d T y) :
    ∃ (χ : ℓ²(X, ℂ)) (E₁ : ℝ), IsGappedGroundStateOn K d T χ E₁ (g - 2 * σ) ∧ E₀ ≤ E₁ ∧
      E₁ ≤ E₀ + σ ∧ g * (1 - ‖⟪v, χ⟫_ℂ‖ ^ 2) ≤ σ := by
  -- on `K` the two functions are the same
  have hdiag : ∀ ψ ∈ K, ∀ k, (d' k : ℂ) * ψ k = d k * ψ k := fun ψ hψ k ↦ by
    by_cases hk : k ∈ S
    · rw [hdd k hk]
    · rw [hKS ψ hψ k hk, mul_zero, mul_zero]
  have hdK' : ∀ s, ∀ ψ ∈ K, phase d' s ψ ∈ K := fun s ψ hψ ↦ by
    have h1 : phase d' s ψ = phase d s ψ := lp.ext (funext fun k ↦ by
      rw [phase_apply, phase_apply]
      by_cases hk : k ∈ S
      · rw [hdd k hk]
      · rw [hKS ψ hψ k hk, mul_zero, mul_zero])
    rw [h1]
    exact hdK s ψ hψ
  have hvX : Nonempty X := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : v = 0 := lp.ext (funext fun k ↦ (h0.false k).elim)
    rw [h1, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨x₀, hx₀⟩ := hd'.exists_forall_le
  -- a penalty for the complement of `K`
  set P := K.starProjection with hP
  have hPs : IsSelfAdjoint P := isSelfAdjoint_starProjection K
  set C : ℝ := E₀ + σ - d' x₀ + ‖T‖ + 1 with hC
  set Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := (C : ℂ) • (1 - P) with hQ
  have hQa : ∀ ψ, Q ψ = (C : ℂ) • (ψ - P ψ) := fun ψ ↦ rfl
  have hPK : ∀ ψ ∈ K, P ψ = ψ := fun ψ hψ ↦ K.starProjection_eq_self_iff.2 hψ
  have hQK : ∀ ψ ∈ K, Q ψ = 0 := fun ψ hψ ↦ by rw [hQa, hPK ψ hψ, sub_self, smul_zero]
  have hQs : IsSelfAdjoint Q :=
    (show IsSelfAdjoint (C : ℂ) from Complex.conj_ofReal C).smul ((IsSelfAdjoint.one _).sub hPs)
  obtain ⟨y₁, hy1, -, hy2⟩ := exists_apply_eq_groundEnergy hd' (hT.add hQs)
    (S := Set.univ) Set.univ_nonempty fun y _ x hx ↦ absurd (Set.mem_univ x) hx
  set E₁ := groundEnergy d' (T + Q) Set.univ with hE₁
  -- the trial state
  have hE₁le : E₁ ≤ E₀ + σ := by
    have h1 := form_le_of_forall_eq (d := d') (T := T + Q) (K := ⊤) (a := E₁) (c := 0) (v := 0)
      hB hmono hex (fun _ _ _ ↦ trivial) (fun y _ hy ↦ by
        have h2 := groundEnergy_mul_le (d := d') hx₀ (T + Q) (S := Set.univ) (y := y)
          ⟨hy, Set.subset_univ _⟩
        rw [zero_mul, add_zero]
        exact h2) (x := v) (z := z) trivial fun k ↦ by
          rw [add_apply, hQK v hv, add_zero, hz, hdiag v hv]
    rw [hv1, zero_mul, add_zero, one_pow, mul_one] at h1
    exact h1.trans hzv
  -- the ground state lies in `K`
  have hgraph := fun {a b : ℓ²(X, ℂ)} ↦ mem_graph_diagonalAddFlow (d := d') hT (x := a) (y := b)
  set r := y₁ - P y₁ with hr
  have hPV : ∀ t ψ, P (diagonalAddFlow d' hT t ψ) = diagonalAddFlow d' hT t (P ψ) := fun t ψ ↦
    (preserves_diagonalAddFlow hT hTK hdK').starProjection_apply t ψ
  have hy3 : (y₁, (E₁ : ℂ) • y₁ - (C : ℂ) • r) ∈ (diagonalAddFlow d' hT).generator.graph :=
    hgraph.2 fun k ↦ by
      have h1 := hy2 k
      rw [add_apply, hQa, lp.coeFn_add, Pi.add_apply] at h1
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h1]
      ring
  have hPgraph : ∀ {a b}, (a, b) ∈ (diagonalAddFlow d' hT).generator.graph →
      (P a, P b) ∈ (diagonalAddFlow d' hT).generator.graph := fun {a b} hab ↦ by
    rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph] at hab ⊢
    have h1 := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hab
    refine (h1.congr_deriv (map_smul P _ _)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (hPV t a).symm
  have hrP : P r = 0 := by
    rw [hr, map_sub, hPK _ (K.starProjection_apply_mem y₁), sub_self]
  have hrg : (r, ((E₁ - C : ℝ) : ℂ) • r) ∈ (diagonalAddFlow d' hT).generator.graph := by
    have h1 := (diagonalAddFlow d' hT).generator.graph.sub_mem hy3 (hPgraph hy3)
    have h2 : (E₁ : ℂ) • y₁ - (C : ℂ) • r - P ((E₁ : ℂ) • y₁ - (C : ℂ) • r) =
        ((E₁ - C : ℝ) : ℂ) • r := by
      rw [map_sub, map_smul, map_smul, hrP, hr]
      push_cast
      module
    rw [← h2]
    exact h1
  have hr0 : r = 0 := by
    by_contra h0
    have h1 : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    have h2 := form_le_of_forall_eq (d := d') (T := T) (K := ⊤) (a := d' x₀ - ‖T‖) (c := 0)
      (v := 0) hB hmono hex (fun _ _ _ ↦ trivial) (fun y _ hy ↦ by
        rw [zero_mul, add_zero, energyForm]
        have h3 : d' x₀ * ‖y‖ ^ 2 ≤ ∑' x, d' x * ‖y x‖ ^ 2 := by
          rw [← tsum_norm_sq, ← tsum_mul_left]
          exact Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hx₀ x) (sq_nonneg _))
            ((FluxTail.summable_norm_sq y).mul_left _) (summable_diag hy d')
        have h4 : -(‖T‖ * ‖y‖ ^ 2) ≤ (⟪y, T y⟫_ℂ).re := by
          have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
            ((norm_inner_le_norm (𝕜 := ℂ) y (T y)).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg y))))).1
          linarith [h5, show ‖y‖ * (‖T‖ * ‖y‖) = ‖T‖ * ‖y‖ ^ 2 by ring]
        linarith) (x := r) (z := ((E₁ - C : ℝ) : ℂ) • r) trivial (hgraph.1 hrg)
    have h3 : (⟪r, ((E₁ - C : ℝ) : ℂ) • r⟫_ℂ).re = (E₁ - C) * ‖r‖ ^ 2 := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    rw [h3, zero_mul, add_zero] at h2
    have h4 := le_of_mul_le_mul_right h2 h1
    linarith
  have hyK : y₁ ∈ K := by
    have h1 : P y₁ = y₁ := (sub_eq_zero.1 hr0).symm
    exact K.starProjection_eq_self_iff.1 h1
  have heig : ∀ k, (d k : ℂ) * y₁ k + T y₁ k = E₁ * y₁ k := fun k ↦ by
    rw [← hdiag y₁ hyK, ← hy2 k, add_apply, hQK y₁ hyK, add_zero]
  -- the overlap with `v`
  have hform' : ∀ y ∈ K, (Function.support y).Finite →
      (E₀ + g) * ‖y‖ ^ 2 ≤ energyForm d T y + g * ‖⟪v, y⟫_ℂ‖ ^ 2 := fun y hy hf ↦ by
    linarith [hform y hy hf]
  have h1 := form_le_of_forall_eq hB hmono hex hBK hform' (x := y₁) (z := (E₁ : ℂ) • y₁) hyK
    fun k ↦ (heig k).symm
  rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
    hy1, one_pow, mul_one, mul_one] at h1
  have h2 : ‖⟪v, y₁⟫_ℂ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans (by rw [hv1, hy1, one_mul]))
  have h3 : g * (1 - ‖⟪v, y₁⟫_ℂ‖ ^ 2) ≤ σ := by linarith
  refine ⟨y₁, E₁, ⟨hyK, hy1, heig, fun y hy hf h0 ↦ ?_⟩,
    by nlinarith [mul_nonneg hg.le (sub_nonneg.2 h2)], hE₁le, h3⟩
  -- a vector orthogonal to the ground state has a small overlap with `v`
  have h4 : ‖⟪v, y⟫_ℂ‖ ^ 2 ≤ (1 - ‖⟪v, y₁⟫_ℂ‖ ^ 2) * ‖y‖ ^ 2 := by
    set u := v - ⟪y₁, v⟫_ℂ • y₁ with hu
    have h5 : ⟪v, y⟫_ℂ = ⟪u, y⟫_ℂ := by
      rw [hu, inner_sub_left, inner_smul_left, h0, mul_zero, sub_zero]
    have h6 : ‖u‖ ^ 2 = 1 - ‖⟪v, y₁⟫_ℂ‖ ^ 2 := by
      have h7 : ⟪y₁, u⟫_ℂ = 0 := by
        rw [hu, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hy1]
        simp
      have h8 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (⟪y₁, v⟫_ℂ • y₁) u
        (by rw [inner_smul_left, h7, mul_zero])
      rw [hu, add_sub_cancel, ← hu, norm_smul, hy1, hv1, mul_one, norm_inner_symm] at h8
      simp only [← sq] at h8
      linarith
    rw [h5, ← h6, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have h5 := hform y hy hf
  have h6 := mul_le_mul_of_nonneg_left h4 hg.le
  have h7 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y‖)
  have h8 := mul_le_mul_of_nonneg_right hE₁le (sq_nonneg ‖y‖)
  change _ ≤ energyForm d T y
  nlinarith

/-- **The probabilities in a vector near `v`**: `P_χ(D) ≤ 2 P_v(D) + 2 (1 - |⟨v, χ⟩|²)`. -/
theorem norm_sq_cut_le_of_overlap {v χ : ℓ²(X, ℂ)} (hv : ‖v‖ = 1) (hχ : ‖χ‖ = 1) (D : Set X) :
    ‖cut D χ‖ ^ 2 ≤ 2 * ‖cut D v‖ ^ 2 + 2 * (1 - ‖⟪v, χ⟫_ℂ‖ ^ 2) := by
  set u := χ - ⟪v, χ⟫_ℂ • v with hu
  have h1 : ‖u‖ ^ 2 = 1 - ‖⟪v, χ⟫_ℂ‖ ^ 2 := by
    have h2 : ⟪v, u⟫_ℂ = 0 := by
      rw [hu, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (⟪v, χ⟫_ℂ • v) u
      (by rw [inner_smul_left, h2, mul_zero])
    rw [hu, add_sub_cancel, ← hu, norm_smul, hv, hχ, mul_one] at h3
    simp only [← sq] at h3
    linarith
  have h2 : ‖⟪v, χ⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hv, hχ, one_mul])
  have h3 : ‖cut D χ‖ ≤ ‖cut D v‖ + ‖u‖ := by
    have h4 : χ = ⟪v, χ⟫_ℂ • v + u := by rw [hu, add_sub_cancel]
    nth_rw 1 [h4]
    rw [map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_cut_apply_le _ _))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  rw [← h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  nlinarith [sq_nonneg (‖cut D v‖ - ‖u‖)]

namespace IsGappedGroundSpaceOn

variable {J : Type*} [Finite J] {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}

/-- **The energy with the penalty.** Let `A` be self-adjoint and map the span `W` of the low states
to itself, let `v` be in `W`, `‖v‖ ≤ 1`, and let `‖(A - m) w‖² ≥ ε² (‖w‖² - |⟨v, w⟩|²)` for `w` in
`W`; this holds if `A v = m v` and the other values of `A` on `W` differ from `m` by at least `ε`.
Let `Y` be within `η` of `A - m`, `λ ε² ≥ 4 Δ`, and `⟨y, h y⟩ ≥ (λ / 2) ‖Y y‖²`. Then
`⟨y, (H + h) y⟩ ≥ (E₀ - λ η² / 2) ‖y‖² + Δ (‖y‖² - |⟨v, y⟩|²)` for the finitely supported `y` in
`K`. -/
theorem penalty_form_le (hG : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) (hT : IsSelfAdjoint T) {A Y h : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : IsSelfAdjoint A)
    (hAW : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), A w ∈ Submodule.span ℂ (Set.range Ψ))
    {v : ℓ²(X, ℂ)} (hv : v ∈ Submodule.span ℂ (Set.range Ψ)) {m ε η lam : ℝ}
    (hsep : ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
      ε ^ 2 * (‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2) ≤ ‖A w - (m : ℂ) • w‖ ^ 2)
    (hY : ‖A - (m : ℂ) • 1 - Y‖ ≤ η) (hlam0 : 0 ≤ lam) (hlam : 4 * Δ ≤ lam * ε ^ 2)
    (hv1 : ‖v‖ ≤ 1) (hh : ∀ y, lam / 2 * ‖Y y‖ ^ 2 ≤ (⟪y, h y⟫_ℂ).re) {y : ℓ²(X, ℂ)} (hy : y ∈ K)
    (hfin : (Function.support y).Finite) :
    (E₀ - lam * η ^ 2 / 2) * ‖y‖ ^ 2 + Δ * (‖y‖ ^ 2 - ‖⟪v, y⟫_ℂ‖ ^ 2) ≤
      energyForm d (T + h) y := by
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hfd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  set w := W.starProjection y with hw
  have hwW : w ∈ W := W.starProjection_apply_mem y
  set u := y - w with hu
  have huW : ∀ x ∈ W, ⟪x, u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal y)
  have h1 := hG.le_energyForm hB hmono hex hBK hT hy hfin
  -- the overlap with `v`
  have hvy : ⟪v, y⟫_ℂ = ⟪v, w⟫_ℂ := by
    have h2 := huW v hv
    rwa [hu, inner_sub_right, sub_eq_zero] at h2
  have hvw : ‖⟪v, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv1)) 2
  -- `A - m` preserves the decomposition
  set D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := A - (m : ℂ) • 1 with hD
  have hDa : ∀ x, D x = A x - (m : ℂ) • x := fun _ ↦ rfl
  have h2 : ‖D w‖ ^ 2 ≤ ‖D y‖ ^ 2 := by
    have h3 : ⟪D w, D u⟫_ℂ = 0 := by
      have h4 : D w ∈ W := W.sub_mem (hAW w hwW) (W.smul_mem _ hwW)
      have h5 : ⟪D w, A u⟫_ℂ = ⟪A (D w), u⟫_ℂ :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) (D w) u).symm
      rw [hDa u, inner_sub_right, inner_smul_right, huW _ h4, h5, huW _ (hAW _ h4), mul_zero,
        sub_zero]
    have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h3
    rw [← map_add, hu, add_sub_cancel] at h4
    simp only [← sq] at h4
    rw [h4]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h3 : ‖D y‖ ≤ ‖Y y‖ + η * ‖y‖ := by
    have h4 : D y = Y y + (D - Y) y := (add_sub_cancel (Y y) (D y)).symm
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((D - Y).le_of_opNorm_le hY y))
  have h4 : ‖D y‖ ^ 2 ≤ 2 * ‖Y y‖ ^ 2 + 2 * (η ^ 2 * ‖y‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖Y y‖ - η * ‖y‖)]
  have h5 : Δ * (‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2) ≤ lam / 2 * ‖Y y‖ ^ 2 + lam * η ^ 2 / 2 * ‖y‖ ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_right hlam (sub_nonneg.2 hvw)
    have h7 := mul_le_mul_of_nonneg_left ((hsep w hwW).trans (h2.trans h4)) hlam0
    linarith
  have h6 : energyForm d (T + h) y = energyForm d T y + (⟪y, h y⟫_ℂ).re := by
    rw [energyForm, energyForm, add_apply, inner_add_right, Complex.add_re, add_assoc]
  rw [h6, hvy]
  linarith [hh y]

/-- **A penalty that selects the vacuum `v`.** Let `H = d + T` have the gap `Δ > 0` on `K` above the
states `Ψ_j`, with the hypotheses of `LGT.FluxTail.exists_isGappedGroundStateOn_of_form` on `K`, `d`
and `T`. Let `A`, `v`, `Y` and `h` be as in `LGT.FluxTail.IsGappedGroundSpaceOn.penalty_form_le`,
`v` normalized, `h` self-adjoint and preserving `K`, and `⟨v, h v⟩ ≤ θ`. With `σ = δ + λ η² / 2 + θ`
the Hamiltonian `H + h` has a normalized ground state `χ` on `K` with the gap `Δ - 2 σ`, and
`Δ (1 - |⟨v, χ⟩|²) ≤ σ`. -/
theorem exists_isGappedGroundStateOn_penalty [K.HasOrthogonalProjection]
    (hG : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) (hΔ : 0 < Δ) {d' : X → ℝ} {S : Set X}
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)
    {A Y h : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : IsSelfAdjoint A)
    (hAW : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), A w ∈ Submodule.span ℂ (Set.range Ψ))
    {v : ℓ²(X, ℂ)} (hv : v ∈ Submodule.span ℂ (Set.range Ψ)) (hv1 : ‖v‖ = 1) {m ε η lam θ : ℝ}
    (hsep : ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
      ε ^ 2 * (‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2) ≤ ‖A w - (m : ℂ) • w‖ ^ 2)
    (hY : ‖A - (m : ℂ) • 1 - Y‖ ≤ η) (hlam0 : 0 ≤ lam) (hlam : 4 * Δ ≤ lam * ε ^ 2)
    (hhs : IsSelfAdjoint h) (hhK : ∀ ψ ∈ K, h ψ ∈ K)
    (hh : ∀ y, lam / 2 * ‖Y y‖ ^ 2 ≤ (⟪y, h y⟫_ℂ).re) (hθ : (⟪v, h v⟫_ℂ).re ≤ θ) :
    ∃ (χ : ℓ²(X, ℂ)) (E₁ : ℝ),
      IsGappedGroundStateOn K d (T + h) χ E₁ (Δ - 2 * (δ + lam * η ^ 2 / 2 + θ)) ∧
      Δ * (1 - ‖⟪v, χ⟫_ℂ‖ ^ 2) ≤ δ + lam * η ^ 2 / 2 + θ := by
  have hWK : Submodule.span ℂ (Set.range Ψ) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hG.mem j
  obtain ⟨z, -, hz, -, hzE⟩ := hG.exists_energy_of_mem_span hv
  rw [hv1, one_pow, mul_one] at hzE
  obtain ⟨χ, E₁, h1, -, -, h2⟩ := exists_isGappedGroundStateOn_of_form (T := T + h)
    (E₀ := E₀ - lam * η ^ 2 / 2) (σ := δ + lam * η ^ 2 / 2 + θ) hd' hdd hKS (hT.add hhs)
    (fun ψ hψ ↦ K.add_mem (hTK ψ hψ) (hhK ψ hψ)) hdK hB hmono hex hBK hΔ (hWK hv) hv1
    (z := z + h v) (fun k ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hz, add_apply, lp.coeFn_add, Pi.add_apply, add_assoc])
    (by
      rw [inner_add_right, Complex.add_re]
      linarith)
    fun y hy hf ↦
      hG.penalty_form_le hB hmono hex hBK hT hA hAW hv hsep hY hlam0 hlam hv1.le hh hy hf
  exact ⟨χ, E₁, h1, h2⟩

end IsGappedGroundSpaceOn

end FluxTail

end LGT

end
