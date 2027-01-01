/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundVectorLimit
import LGTLean.Net.Leakage.Configurations

/-!
# Commutators with a Hamiltonian in a ground vector

Let `H` be a diagonal operator plus bounded symmetric terms on the finite combinations of a basis,
with the ground vector `Ω` and the energy `E₀`, and let the bounded operators `A` and `C` on `ℓ²` be
related by `C = [H, A]`, as an equality of matrix elements (`ManyBody.IsBoundedCommutator`). Then
`A Ω` lies in the domain of the closure of `H` and `(H - E₀) A Ω = C Ω`
(`ManyBody.IsBoundedCommutator.mem_closure_graph`). Hence

* `⟨Ω, [H, A] Ω⟩ = 0`;
* `⟨A Ω, [H, B] Ω⟩ = ⟨[H, A] Ω, B Ω⟩`;
* `δ (⟨A Ω, A Ω⟩ - |⟨Ω, A Ω⟩|²) ≤ Re ⟨A Ω, [H, A] Ω⟩`, if approximate ground vectors have the
  gap `δ`.

The first step holds because `H` is essentially self-adjoint on the finite combinations of the basis
(`ManyBody.IsDiagonalAddTerms.mem_closure_graph`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {H : Module.End ℂ M}

theorem toL2_basis_eq_ketL2 (k : κ) : toL2 b (b k) = ketL2 k := by
  ext j
  rw [toL2_apply, Module.Basis.repr_self, ketL2_apply]
  by_cases h : j = k
  · rw [h, Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne h, ite_eq_right h]

/-- **`H` is essentially self-adjoint** on the finite combinations of the basis: a vector `ψ` with
`⟨x, η⟩ = ⟨H x, ψ⟩` for all `x` lies in the domain of the closure of `H`, which maps it to `η`. -/
theorem IsDiagonalAddTerms.mem_closure_graph {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) {ψ η : ℓ²(κ, ℂ)}
    (hψ : ∀ x, ⟪toL2 b x, η⟫_ℂ = ⟪toL2 b (H x), ψ⟫_ℂ) :
    (ψ, η) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x))) := by
  have hbd : IsL2Bounded b (∑ a, T a) (∑ a, c a) :=
    IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a
  have hsym : ∀ x y, basisInner b ((∑ a, T a) x) y = basisInner b x ((∑ a, T a) y) :=
    fun x y ↦ by simp only [LinearMap.sum_apply, map_sum, h.symm]
  set W := extendL2 b (∑ a, T a) with hW
  have hW1 : ∀ x, W (toL2 b x) = toL2 b ((∑ a, T a) x) := extendL2_toL2 hbd
  have hHb : ∀ k, H (b k) = (ω k : ℂ) • b k + (∑ a, T a) (b k) := fun k ↦ by
    rw [h.apply_basis, LinearMap.sum_apply]
  -- the components of `η`
  have h1 : ∀ k, (ω k : ℂ) * ψ k = (η - W ψ) k := fun k ↦ by
    have h2 := hψ (b k)
    have h3 := isSymmetric_extendL2 hbd hsym (toL2 b (b k)) ψ
    rw [hHb, map_add, map_smul, inner_add_left, inner_smul_left, toL2_basis_eq_ketL2, inner_ketL2,
      inner_ketL2, ← hW1, toL2_basis_eq_ketL2, Complex.conj_ofReal] at h2
    rw [toL2_basis_eq_ketL2] at h3
    change ⟪W (ketL2 k), ψ⟫_ℂ = ⟪ketL2 k, W ψ⟫_ℂ at h3
    rw [h3, inner_ketL2] at h2
    rw [lp.coeFn_sub, Pi.sub_apply, h2]
    ring
  let x : Finset κ → M := fun s ↦ ∑ k ∈ s, ψ k • b k
  have hx : Tendsto (fun s ↦ toL2 b (x s)) atTop (𝓝 ψ) := by
    refine (hasSum_smul_ketL2 ψ).congr fun s ↦ ?_
    simp only [x, map_sum, map_smul, toL2_basis_eq_ketL2]
  refine mem_closure_of_tendsto (f := fun s ↦ (toL2 b (x s), toL2 b (H (x s)))) (b := atTop)
    (hx.prodMk_nhds ?_) (Eventually.of_forall fun s ↦ ⟨x s, rfl⟩)
  have h4 := Tendsto.add (f := fun s ↦ ∑ k ∈ s, (η - W ψ) k • ketL2 k)
    (hasSum_smul_ketL2 (η - W ψ)) ((W.continuous.tendsto ψ).comp hx)
  rw [sub_add_cancel] at h4
  refine h4.congr fun s ↦ ?_
  simp only [Function.comp_apply, x, map_sum, map_smul, toL2_basis_eq_ketL2, hHb, map_add,
    ← Finset.sum_add_distrib, smul_add, ← h1, smul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← hW1, toL2_basis_eq_ketL2, mul_comm]

/-- The closure of a symmetric graph is symmetric. -/
private theorem inner_comm_of_mem_closure {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {S : Set (𝓗 × 𝓗)} (hS : ∀ p ∈ S, ∀ q ∈ S, ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ)
    {p q : 𝓗 × 𝓗} (hp : p ∈ closure S) (hq : q ∈ closure S) : ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ := by
  have h1 : ∀ p ∈ S, ∀ q ∈ closure S, ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ := fun p hp q hq ↦
    closure_minimal (t := {q : 𝓗 × 𝓗 | ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ}) (fun q hq ↦ hS p hp q hq)
      (isClosed_eq (by fun_prop) (by fun_prop)) hq
  exact closure_minimal (t := {p : 𝓗 × 𝓗 | ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ}) (fun p hp ↦ h1 p hp q hq)
    (isClosed_eq (by fun_prop) (by fun_prop)) hp

variable (b H) in
/-- **The bounded operator `C` is the commutator `[H, A]`**: `⟨x, C y⟩ = ⟨H x, A y⟩ - ⟨x, A H y⟩`
for finite combinations `x`, `y` of the basis. -/
def IsBoundedCommutator (A C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) : Prop :=
  ∀ x y, ⟪toL2 b x, C (toL2 b y)⟫_ℂ =
    ⟪toL2 b (H x), A (toL2 b y)⟫_ℂ - ⟪toL2 b x, A (toL2 b (H y))⟫_ℂ

/-- It suffices to compare the matrix elements between the vectors of the basis. -/
theorem isBoundedCommutator_of_basis {A C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (h : ∀ j k, C (ketL2 k) j =
      ⟪toL2 b (H (b j)), A (ketL2 k)⟫_ℂ - A (toL2 b (H (b k))) j) :
    IsBoundedCommutator b H A C := by
  have h1 : ∀ x k, ⟪toL2 b x, C (ketL2 k)⟫_ℂ =
      ⟪toL2 b (H x), A (ketL2 k)⟫_ℂ - ⟪toL2 b x, A (toL2 b (H (b k)))⟫_ℂ := fun x k ↦ by
    induction b.mem_span x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [toL2_basis_eq_ketL2, inner_ketL2, inner_ketL2, h]
    | zero => simp
    | add x x' _ _ hx hx' =>
      simp only [map_add, inner_add_left, hx, hx']
      ring
    | smul r x _ hx =>
      simp only [map_smul, inner_smul_left, hx]
      ring
  intro x y
  induction b.mem_span y using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [toL2_basis_eq_ketL2, h1]
  | zero => simp
  | add y y' _ _ hy hy' =>
    simp only [map_add, inner_add_right, hy, hy']
    ring
  | smul r y _ hy =>
    simp only [map_smul, inner_smul_right, hy]
    ring

/-- `H` is symmetric: it commutes with the identity. -/
theorem IsDiagonalAddTerms.isBoundedCommutator_one {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) :
    IsBoundedCommutator b H 1 0 := by
  classical
  refine isBoundedCommutator_of_basis fun j k ↦ ?_
  have h1 := h.isSymmetric_sum Finset.univ (ketL2 j) (ketL2 k)
  change ⟪extendL2 b _ (ketL2 j), ketL2 k⟫_ℂ = ⟪ketL2 j, extendL2 b _ (ketL2 k)⟫_ℂ at h1
  rw [← toL2_basis_eq_ketL2 (b := b), ← toL2_basis_eq_ketL2 (b := b) k,
    extendL2_toL2 (h.isL2Bounded_sum _), extendL2_toL2 (h.isL2Bounded_sum _), toL2_basis_eq_ketL2,
    toL2_basis_eq_ketL2, inner_ketL2] at h1
  change (0 : ℂ) = ⟪toL2 b (H (b j)), ketL2 k⟫_ℂ - toL2 b (H (b k)) j
  rw [h.apply_basis', h.apply_basis', map_add, map_add, map_smul, map_smul, inner_add_left, h1,
    lp.coeFn_add, Pi.add_apply, inner_smul_left, lp.coeFn_smul, Pi.smul_apply,
    toL2_basis_eq_ketL2, toL2_basis_eq_ketL2, inner_ketL2, ketL2_apply,
    Complex.conj_ofReal, smul_eq_mul]
  by_cases hjk : j = k
  · rw [hjk]
    ring
  · rw [ite_eq_right hjk]
    ring

/-- **The gap on the domain of the closure**: if `H` has the gap `δ` above approximate ground
vectors, then `E₀ ‖x‖² + δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, y⟩` for the pairs
`(x, y)` in the closure of the graph of `H`. -/
theorem IsGroundVector.gap_le_of_mem_closure {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)}
    (hΩ : IsGroundVector b H E₀ Ω) {ι : Type*} {l : Filter ι} [l.NeBot]
    {χ : ι → ℓ²(κ, ℂ)} (hχ : ∀ i, ‖χ i‖ = 1) {E : ι → ℝ} (hE : ∀ i, E₀ ≤ E i) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : M, ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
      δ * (‖toL2 b x‖ ^ 2 - ‖⟪χ i, toL2 b x⟫_ℂ‖ ^ 2) ≤ (basisInner b x (H x)).re)
    {x y : ℓ²(κ, ℂ)}
    (h : (x, y) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x)))) :
    E₀ * ‖x‖ ^ 2 + δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  -- the overlaps with the approximate ground vectors converge
  have h1 : ∀ f : ℓ²(κ, ℂ), Tendsto (fun i ↦ ‖⟪χ i, f⟫_ℂ‖ ^ 2) l (𝓝 (‖⟪Ω, f⟫_ℂ‖ ^ 2)) := by
    intro f
    have h1 : ∀ g : ℓ²(κ, ℂ), ⟪g, ((innerSL ℂ f).smulRight f : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) g⟫_ℂ =
        ((‖⟪g, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, mul_comm,
        ← inner_conj_symm f g, Complex.mul_conj', Complex.ofReal_pow]
    have h2 := (Complex.continuous_re.tendsto _).comp
      (hΩ.tendsto_inner_apply hχ hE hδ hgap ((innerSL ℂ f).smulRight f))
    simpa only [Function.comp_def, h1, Complex.ofReal_re] using h2
  have h2 : ∀ x : M, E₀ * ‖toL2 b x‖ ^ 2 + δ * (‖toL2 b x‖ ^ 2 - ‖⟪Ω, toL2 b x⟫_ℂ‖ ^ 2) ≤
      (⟪toL2 b x, toL2 b (H x)⟫_ℂ).re := fun x ↦ by
    refine le_of_tendsto ((((h1 (toL2 b x)).const_sub (‖toL2 b x‖ ^ 2)).const_mul δ).const_add
      (E₀ * ‖toL2 b x‖ ^ 2)) ?_
    filter_upwards [hgap x] with i hi
    rw [inner_toL2]
    refine le_trans ?_ hi
    gcongr
    exact hE i
  have hcl : IsClosed {p : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) |
      E₀ * ‖p.1‖ ^ 2 + δ * (‖p.1‖ ^ 2 - ‖⟪Ω, p.1⟫_ℂ‖ ^ 2) ≤ (⟪p.1, p.2⟫_ℂ).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 := closure_minimal (s := Set.range fun x ↦ (toL2 b x, toL2 b (H x))) (by
    rintro _ ⟨x, rfl⟩
    exact h2 x) hcl h
  exact h3

namespace IsBoundedCommutator

variable {A C B C' : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {E₀ : ℝ} {Ω : ℓ²(κ, ℂ)} {τ : Type*} [Fintype τ]
  {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ} (hH : IsDiagonalAddTerms b H ω T c)
  (hΩ : IsGroundVector b H E₀ Ω)

include hH hΩ

/-- **`(H - E₀) A Ω = [H, A] Ω`** for the closure of `H`. -/
theorem mem_closure_graph (h : IsBoundedCommutator b H A C) :
    (A Ω, C Ω + (E₀ : ℂ) • A Ω) ∈ closure (Set.range fun x ↦ (toL2 b x, toL2 b (H x))) := by
  refine hH.mem_closure_graph fun x ↦ ?_
  have hcl : IsClosed {p : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) |
      ⟪toL2 b x, C p.1 + A p.2⟫_ℂ = ⟪toL2 b (H x), A p.1⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h1 := closure_minimal (s := Set.range fun x ↦ (toL2 b x, toL2 b (H x))) (by
    rintro _ ⟨y, rfl⟩
    change ⟪toL2 b x, C (toL2 b y) + A (toL2 b (H y))⟫_ℂ = _
    rw [inner_add_right, h x y, sub_add_cancel]) hcl hΩ.mem_closure
  rw [← map_smul]
  exact h1

/-- **The commutators are symmetric in the ground vector**:
`⟨A Ω, [H, B] Ω⟩ = ⟨[H, A] Ω, B Ω⟩`. -/
theorem inner_comm (h : IsBoundedCommutator b H A C) (h' : IsBoundedCommutator b H B C') :
    ⟪A Ω, C' Ω⟫_ℂ = ⟪C Ω, B Ω⟫_ℂ := by
  have hsym : ∀ x y, ⟪toL2 b x, toL2 b (H y)⟫_ℂ = ⟪toL2 b (H x), toL2 b y⟫_ℂ := fun x y ↦
    (sub_eq_zero.1 ((hH.isBoundedCommutator_one x y).symm.trans (inner_zero_right _))).symm
  have h2 := inner_comm_of_mem_closure (S := Set.range fun x ↦ (toL2 b x, toL2 b (H x))) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hsym x y) (h.mem_closure_graph hH hΩ) (h'.mem_closure_graph hH hΩ)
  dsimp only at h2
  rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h2
  exact add_right_cancel h2

/-- **The ground vector is stationary**: `⟨Ω, [H, A] Ω⟩ = 0`. -/
theorem inner_eq_zero (h : IsBoundedCommutator b H A C) : ⟪Ω, C Ω⟫_ℂ = 0 := by
  have h2 := hH.isBoundedCommutator_one.inner_comm hH hΩ h
  rwa [one_apply_eq_self, zero_apply, inner_zero_left] at h2

/-- **The gap inequality in the ground vector**:
`δ (‖A Ω‖² - |⟨Ω, A Ω⟩|²) ≤ Re ⟨A Ω, [H, A] Ω⟩`, if `H` has the gap `δ` above approximate ground
vectors. -/
theorem gap_le (h : IsBoundedCommutator b H A C) {ι : Type*} {l : Filter ι} [l.NeBot]
    {χ : ι → ℓ²(κ, ℂ)} (hχ : ∀ i, ‖χ i‖ = 1) {E : ι → ℝ} (hE : ∀ i, E₀ ≤ E i) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : M, ∀ᶠ i in l, E i * ‖toL2 b x‖ ^ 2 +
      δ * (‖toL2 b x‖ ^ 2 - ‖⟪χ i, toL2 b x⟫_ℂ‖ ^ 2) ≤ (basisInner b x (H x)).re) :
    δ * (‖A Ω‖ ^ 2 - ‖⟪Ω, A Ω⟫_ℂ‖ ^ 2) ≤ (⟪A Ω, C Ω⟫_ℂ).re := by
  have h3 := hΩ.gap_le_of_mem_closure hχ hE hδ hgap (h.mem_closure_graph hH hΩ)
  have h4 : (⟪A Ω, (E₀ : ℂ) • A Ω⟫_ℂ).re = E₀ * ‖A Ω‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  rw [inner_add_right, Complex.add_re, h4] at h3
  linarith

end IsBoundedCommutator

end ManyBody

end
