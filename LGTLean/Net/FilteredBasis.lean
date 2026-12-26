/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.SymmetricBasis
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card

/-!
# Eigenbases adapted to a filtration, and the growth of the powers of a subspace

* Let `F 0 ≤ F 1 ≤ …` be finite-dimensional subspaces that exhaust an inner product space and are
  invariant under a symmetric operator `T`. There is an orthonormal basis of eigenvectors `b k` of
  `T` with a degree `f k`, such that the vectors with `f k ≤ h` span `F h`
  (`ManyBody.exists_orthonormal_eigenbasis_filtered`).
* If `W` is the span of `m + 1` elements of a commutative algebra, the dimension of `W ^ h` is at
  most the binomial coefficient `(h + m)! / (h! m!)` (`ManyBody.finrank_pow_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

section Filtered

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The part of the step `h` of a filtration that is orthogonal to the previous step. -/
def filtrationLayer (F : ℕ → Submodule ℂ M) : ℕ → Submodule ℂ M
  | 0 => F 0
  | h + 1 => F (h + 1) ⊓ (F h)ᗮ

variable {F : ℕ → Submodule ℂ M} {T : M →ₗ[ℂ] M}

theorem filtrationLayer_le (h : ℕ) : filtrationLayer F h ≤ F h := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact inf_le_left

theorem inner_eq_zero_of_mem_filtrationLayer (hF : Monotone F) {h j : ℕ} (hj : j < h) {x y : M}
    (hx : x ∈ filtrationLayer F h) (hy : y ∈ F j) : ⟪x, y⟫_ℂ = 0 := by
  cases h with
  | zero => omega
  | succ h => exact (Submodule.mem_orthogonal' _ _).1 hx.2 y (hF (Nat.lt_succ_iff.1 hj) hy)

/-- **An orthonormal eigenbasis adapted to a filtration.** -/
theorem exists_orthonormal_eigenbasis_filtered (hT : T.IsSymmetric) (hF : Monotone F)
    [hfin : ∀ h, FiniteDimensional ℂ (F h)] (hinv : ∀ h, ∀ x ∈ F h, T x ∈ F h)
    (htop : ∀ x, ∃ h, x ∈ F h) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ M) (ev : κ → ℝ) (f : κ → ℕ), Orthonormal ℂ b ∧
      (∀ k, T (b k) = (ev k : ℂ) • b k) ∧ (∀ k, b k ∈ F (f k)) ∧
      ∀ h, ∀ x ∈ F h, ∀ k, h < f k → b.repr x k = 0 := by
  classical
  have hGfin : ∀ h, FiniteDimensional ℂ (filtrationLayer F h) := fun h ↦
    Submodule.finiteDimensional_of_le (filtrationLayer_le h)
  have hGinv : ∀ h, ∀ x ∈ filtrationLayer F h, T x ∈ filtrationLayer F h := fun h x hx ↦ by
    cases h with
    | zero => exact hinv 0 x hx
    | succ h =>
      refine ⟨hinv _ x hx.1, (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_⟩
      rw [← hT u x]
      exact (Submodule.mem_orthogonal _ _).1 hx.2 _ (hinv h u hu)
  let u := fun h ↦ (hT.restrict_invariant (hGinv h)).eigenvectorBasis rfl
  let e := fun h ↦ (hT.restrict_invariant (hGinv h)).eigenvalues rfl
  let v : (Σ h, Fin (Module.finrank ℂ (filtrationLayer F h))) → M := fun k ↦ (u k.1 k.2 : M)
  have hvmem : ∀ k, v k ∈ filtrationLayer F k.1 := fun k ↦ (u k.1 k.2).property
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨h, i⟩ ⟨h', i'⟩
    obtain hlt | rfl | hlt := lt_trichotomy h h'
    · rw [ite_eq_right fun h0 ↦ hlt.ne (congrArg Sigma.fst h0), ← inner_conj_symm,
        inner_eq_zero_of_mem_filtrationLayer hF hlt (hvmem ⟨h', i'⟩)
          (filtrationLayer_le _ (hvmem ⟨h, i⟩)), map_zero]
    · have h1 := orthonormal_iff_ite.1 (u h).orthonormal i i'
      refine (Submodule.coe_inner _ _ _).symm.trans (h1.trans (if_congr ?_ rfl rfl))
      simp
    · rw [ite_eq_right fun h0 ↦ hlt.ne' (congrArg Sigma.fst h0)]
      exact inner_eq_zero_of_mem_filtrationLayer hF hlt (hvmem ⟨h, i⟩)
        (filtrationLayer_le _ (hvmem ⟨h', i'⟩))
  have hG : ∀ h, filtrationLayer F h ≤ Submodule.span ℂ (Set.range v) := fun h x hx ↦ by
    have h1 := (u h).sum_repr ⟨x, hx⟩
    have h2 : x = ∑ i, (u h).repr ⟨x, hx⟩ i • v ⟨h, i⟩ := by
      have h3 := congrArg Subtype.val h1
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
      exact h3.symm
    rw [h2]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hFs : ∀ h, F h ≤ Submodule.span ℂ (Set.range v) := fun h ↦ by
    induction h with
    | zero => exact hG 0
    | succ h ih =>
      intro x hx
      have h1 : ((F h).starProjection x) ∈ F h := Submodule.starProjection_apply_mem _ _
      have h2 : x - (F h).starProjection x ∈ filtrationLayer F (h + 1) :=
        ⟨sub_mem hx (hF (Nat.le_succ h) h1), Submodule.sub_starProjection_mem_orthogonal x⟩
      rw [← add_sub_cancel ((F h).starProjection x) x]
      exact add_mem (ih h1) (hG _ h2)
  let b := Module.Basis.mk hv.linearIndependent fun x _ ↦ (htop x).elim fun h hx ↦ hFs h hx
  have hb : ∀ k, b k = v k := fun k ↦ Module.Basis.mk_apply _ _ k
  have hbo : Orthonormal ℂ b := by
    have : (b : _ → M) = v := funext hb
    rwa [this]
  refine ⟨_, b, fun k ↦ e k.1 k.2, fun k ↦ k.1, hbo, fun k ↦ ?_, fun k ↦ ?_,
    fun h x hx k hk ↦ ?_⟩
  · rw [hb]
    exact congrArg Subtype.val
      ((hT.restrict_invariant (hGinv k.1)).apply_eigenvectorBasis rfl k.2)
  · rw [hb]
    exact filtrationLayer_le _ (hvmem k)
  · have h1 := eq_basisInner b (B := innerₛₗ ℂ) fun i j ↦ by
      simpa using orthonormal_iff_ite.1 hbo i j
    have h2 : ⟪b k, x⟫_ℂ = basisInner b (b k) x :=
      LinearMap.congr_fun (LinearMap.congr_fun h1 (b k)) x
    rw [← basisInner_basis_left, ← h2, hb]
    exact inner_eq_zero_of_mem_filtrationLayer hF hk (hvmem k) hx

end Filtered

/-- **The dimension of the powers of a subspace.** -/
theorem finrank_pow_le {R : Type*} [CommRing R] [Algebra ℂ R] {A : Type*} [Fintype A]
    [DecidableEq A] {m : ℕ} (hm : Fintype.card A = m + 1) (g : A → R) (h : ℕ) :
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range g) ^ h) ≤ (h + m).choose m := by
  set P : (h : ℕ) → Sym A h → R := fun h σ ↦ ((σ : Multiset A).map g).prod
  have key : ∀ h, Submodule.span ℂ (Set.range g) ^ h ≤ Submodule.span ℂ (Set.range (P h)) := by
    intro h
    induction h with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span ⟨Sym.nil, by simp [P]⟩
    | succ h ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih le_rfl).trans ?_
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨σ, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a ::ₛ σ, by
        change (Multiset.map g (a ::ₘ (σ : Multiset A))).prod = _
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]⟩
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (P h))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine (Submodule.finrank_mono (key h)).trans ((finrank_range_le_card (P h)).trans ?_)
  rw [Sym.card_sym_eq_multichoose, hm, Nat.multichoose_eq,
    show m + 1 + h - 1 = h + m by omega, Nat.choose_symm_add]

/-- **The generating series of the dimensions**: if at most `(h + m)! / (h! m!)` indices have a
degree at most `h`, then `Σ_k z^{f k} ≤ (1 - z)^{-(m+1)}`. -/
theorem sum_pow_degree_le {κ : Type*} {f : κ → ℕ} {m : ℕ}
    (hf : ∀ (h : ℕ) (t : Finset κ), (∀ k ∈ t, f k ≤ h) → t.card ≤ (h + m).choose m) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) (t : Finset κ) : ∑ k ∈ t, z ^ f k ≤ 1 / (1 - z) ^ (m + 1) := by
  classical
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one m
    (r := z) (by rwa [Real.norm_of_nonneg hz0])
  calc ∑ k ∈ t, z ^ f k = ∑ h ∈ t.image f, ∑ k ∈ t with f k = h, z ^ f k :=
        (sum_fiberwise_of_maps_to (fun k hk ↦ mem_image_of_mem f hk) _).symm
    _ ≤ ∑ h ∈ t.image f, ((h + m).choose m : ℝ) * z ^ h := by
        refine sum_le_sum fun h _ ↦ ?_
        rw [sum_congr rfl fun k hk ↦ by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
        gcongr
        exact hf h _ fun k hk ↦ (mem_filter.1 hk).2.le
    _ ≤ _ := sum_le_hasSum _ (fun _ _ ↦ by positivity) hs

end ManyBody
