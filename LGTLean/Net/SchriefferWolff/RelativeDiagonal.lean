/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.Leakage.Monomial
import LGTLean.Net.SchriefferWolff.DiagonalOperator
import LGTLean.Net.SchriefferWolff.RelativeLevel

/-!
# Diagonal operators with relatively bounded terms

Let `ω` be a real function of the configurations `κ`, bounded or not, that index a basis `b`, and
let `A` be an operator on the finite combinations of the basis with

`‖A x‖ ≤ α ‖x‖ + β ‖(ω - c) x‖`

in the `ℓ²` norm of the coefficients (`ManyBody.IsRelL2Bounded`). An example is the hopping of
bosons, whose matrix elements grow like the occupations while `ω` contains a mass term or a
repulsion. This file gives the operator that `A` defines on the domain of `ω` in `ℓ²(κ, ℂ)`, with
the same bound (`ManyBody.relExtension`), and the perturbation theory of `ω + A`.

* **A criterion.** A monomial operator `A b_k = a_k b_{σ k}` with `|a_k| ≤ α + β |ω_k - c|`, and `σ`
  injective where `a_k ≠ 0`, has the bound `(α, β)`; the bounds of sums add up
  (`ManyBody.IsRelL2Bounded.of_basis`, `ManyBody.IsRelL2Bounded.sum`,
  `ManyBody.IsAdjointPair.isRelL2Bounded_add`).
* **A nondegenerate ground state.** Let `ω(k) ≥ ω(k₀) + Δ` for `k ≠ k₀`, let `A` be symmetric with
  the bound `(α, β)` for `c = ω(k₀)`, and `v = α + β Δ`, `10 v ≤ Δ`. Then `ω + A` has a unique
  ground state, all other eigenvalues are at least `ω(k₀) + Δ - 2 v`, and the energy is
  `ω(k₀) - Σ_q |a_q|² / (ω(s_q) - ω(k₀))` up to `200 v³ / Δ²`, if `A k₀ = Σ_q a_q |s_q⟩`
  (`ManyBody.IsRelL2Bounded.exists_groundState`).

For a bounded `A` (`β = 0`) see `ManyBody.IsDiagonalAddTerms.exists_groundState`, which has smaller
constants. A bound relative to `√(ω - c)` is `ManyBody.IsSqrtL2Bounded`; it is what the splitting of
all levels at once requires (`LGTLean.Net.SchriefferWolff.SeparatedLevels`).

The file states no gauge theory and belongs in QICLean. The statements are not taken from a source,
except for the second-order formula, see `LGTLean.Net.SchriefferWolff.RelativeLevel`.

## Main definitions

* `ManyBody.coreExtension` — an operator on a core, relatively bounded, extended to the domain.
* `ManyBody.IsRelL2Bounded`, `ManyBody.IsSqrtL2Bounded` — bounds relative to `ω` and to its square
  root.
* `ManyBody.relExtension` — the operator defined by `A` on the domain of `ω`.
-/

open Finset LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Extension from a core -/

section Core

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [AddCommGroup M] [Module ℂ M] (T : E →ₗ.[ℂ] E) (J : M →ₗ[ℂ] T.graph) (A : M →ₗ[ℂ] E)

/-- **The extension from a core.** Let `J` map a space onto a dense part of the graph of `T`. An
operator `A` on this space, bounded in the norm of the graph, extends to the domain of `T`. -/
def coreExtension : T.domain →ₗ[ℂ] E :=
  (A.extendOfNorm J).toLinearMap ∘ₗ
    (T.domain.subtype.prod T.toFun).codRestrict T.graph fun x ↦ T.mem_graph x

variable {T J A}

/-- A closed condition on `x`, `T x` and `V x` holds for the extension `V` on the whole domain if it
holds on the core. -/
theorem coreExtension_induction (hJ : DenseRange J) {C : ℝ} (hA : ∀ m, ‖A m‖ ≤ C * ‖J m‖)
    {p : E → E → E → Prop} (hp : IsClosed {z : E × E × E | p z.1 z.2.1 z.2.2})
    (h : ∀ m, p (J m).val.1 (J m).val.2 (A m)) (x : T.domain) :
    p x (T x) (coreExtension T J A x) := by
  have h1 : ∀ y : T.graph, p y.val.1 y.val.2 (A.extendOfNorm J y) := fun y ↦ by
    refine hJ.induction_on (p := fun y : T.graph ↦ p y.val.1 y.val.2 (A.extendOfNorm J y)) y
      (hp.preimage (f := fun y : T.graph ↦ (y.val.1, y.val.2, A.extendOfNorm J y)) ?_) fun m ↦ ?_
    · exact (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).prodMk (A.extendOfNorm J).continuous)
    · rw [LinearMap.extendOfNorm_eq hJ ⟨C, hA⟩]
      exact h m
  exact h1 ⟨(x, T x), T.mem_graph x⟩

theorem coreExtension_apply (hJ : DenseRange J) {C : ℝ} (hA : ∀ m, ‖A m‖ ≤ C * ‖J m‖) (m : M)
    (hm : (J m).val.1 ∈ T.domain) : coreExtension T J A ⟨(J m).val.1, hm⟩ = A m := by
  refine Eq.trans ?_ (LinearMap.extendOfNorm_eq hJ ⟨C, hA⟩ m)
  refine congrArg (A.extendOfNorm J) (Subtype.ext (Prod.ext rfl ?_))
  exact T.mem_graph_snd_inj (T.mem_graph ⟨(J m).val.1, hm⟩) (J m).property rfl

end Core

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}

/-! ### Relative bounds -/

/-- **A bound relative to a diagonal operator**: `‖A x‖ ≤ α ‖x‖ + β ‖(ω - c) x‖` in the `ℓ²` norm of
the coefficients in the basis `b`. -/
def IsRelL2Bounded (b : Module.Basis κ ℂ M) (ω : κ → ℝ) (c : ℝ) (A : Module.End ℂ M)
    (α β : ℝ) : Prop :=
  ∀ x, ‖toL2 b (A x)‖ ≤
    α * ‖toL2 b x‖ + β * ‖toL2 b (diagonalEnd b (fun k ↦ ((ω k - c : ℝ) : ℂ)) x)‖

/-- **A bound relative to the square root of a diagonal operator**: `‖A x‖ ≤ v ‖(ω - c)^(1/2) x‖` in
the `ℓ²` norm of the coefficients in the basis `b`. -/
def IsSqrtL2Bounded (b : Module.Basis κ ℂ M) (ω : κ → ℝ) (c : ℝ) (A : Module.End ℂ M)
    (v : ℝ) : Prop :=
  ∀ x, ‖toL2 b (A x)‖ ≤ v * ‖toL2 b (diagonalEnd b (fun k ↦ (√(ω k - c) : ℂ)) x)‖

/-- **The norm of the image under a monomial operator** `A b_k = a_k b_{σ k}`, with `σ` injective
where `a_k ≠ 0`, is at most that of the coefficients multiplied by `a`. -/
theorem norm_toL2_monomial_le {A : Module.End ℂ M} {a : κ → ℂ} {σ : κ → κ}
    (hA : ∀ k, A (b k) = a k • b (σ k)) (hσ : Set.InjOn σ {k | a k ≠ 0}) (x : M) :
    ‖toL2 b (A x)‖ ≤ ‖toL2 b (diagonalEnd b a x)‖ := by
  classical
  set B : Module.End ℂ M := b.constr ℂ fun k ↦ (if a k = 0 then (0 : ℂ) else 1) • b (σ k) with hB
  have h1 : IsL2Bounded b B 1 := by
    refine isL2Bounded_of_basis (fun k ↦ b.constr_basis ℂ _ k) (hσ.mono fun k hk ↦ ?_) zero_le_one
      fun k ↦ ?_
    · rw [Set.mem_ofPred_eq] at hk ⊢
      exact fun h ↦ hk (ite_eq_left h)
    · split_ifs <;> simp
  have h2 : A = B * diagonalEnd b a := b.ext fun k ↦ by
    rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, hA, hB, b.constr_basis, smul_smul]
    split_ifs with h
    · rw [h, zero_smul, mul_zero, zero_smul]
    · rw [mul_one]
  rw [h2, mul_apply_eq_comp, ← one_mul ‖toL2 b (diagonalEnd b a x)‖]
  exact h1 _

namespace IsRelL2Bounded

variable {c α β : ℝ} {A : Module.End ℂ M}

/-- A monomial operator whose coefficients satisfy `|a_k| ≤ α + β |ω_k - c|`. -/
theorem of_basis {a : κ → ℂ} {σ : κ → κ} (hA : ∀ k, A (b k) = a k • b (σ k))
    (hσ : Set.InjOn σ {k | a k ≠ 0}) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ k, ‖a k‖ ≤ α + β * |ω k - c|) : IsRelL2Bounded b ω c A α β := fun x ↦ by
  have h1 : diagonalEnd b (fun k ↦ ((α + β * |ω k - c| : ℝ) : ℂ)) x =
      (α : ℂ) • x + (β : ℂ) • diagonalEnd b (fun k ↦ ((|ω k - c| : ℝ) : ℂ)) x := by
    refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, repr_diagonalEnd,
      smul_eq_mul]
    push_cast
    ring
  refine (norm_toL2_monomial_le hA hσ x).trans ((norm_toL2_diagonalEnd_mono
    (g := fun k ↦ ((α + β * |ω k - c| : ℝ) : ℂ)) (fun k ↦ ?_) x).trans ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ha k
  · rw [h1, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
      Real.norm_of_nonneg hβ]
    gcongr
    exact norm_toL2_diagonalEnd_mono (fun k ↦ by
      rw [Complex.norm_real, Complex.norm_real, norm_abs_eq_norm]) x

theorem of_isL2Bounded (h : IsL2Bounded b A α) : IsRelL2Bounded b ω c A α 0 := fun x ↦ by
  rw [zero_mul, add_zero]
  exact h x

theorem add {B : Module.End ℂ M} {α' β' : ℝ} (h : IsRelL2Bounded b ω c A α β)
    (h' : IsRelL2Bounded b ω c B α' β') : IsRelL2Bounded b ω c (A + B) (α + α') (β + β') :=
  fun x ↦ by
    rw [LinearMap.add_apply, map_add]
    refine (norm_add_le _ _).trans ((add_le_add (h x) (h' x)).trans_eq ?_)
    ring

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {α β : ι → ℝ}
    (h : ∀ i ∈ s, IsRelL2Bounded b ω c (A i) (α i) (β i)) :
    IsRelL2Bounded b ω c (∑ i ∈ s, A i) (∑ i ∈ s, α i) (∑ i ∈ s, β i) := fun x ↦ by
  rw [LinearMap.sum_apply, map_sum, sum_mul, sum_mul, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ h i hi x)

theorem smul (h : IsRelL2Bounded b ω c A α β) (z : ℂ) :
    IsRelL2Bounded b ω c (z • A) (‖z‖ * α) (‖z‖ * β) := fun x ↦ by
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg z)

end IsRelL2Bounded

/-- The sum of an adjoint pair of monomial operators whose coefficients are at most
`α + β |ω_k - c|`. -/
theorem IsAdjointPair.isRelL2Bounded_add {A B : Module.End ℂ M} {a a' : κ → ℂ} {σ σ' : κ → κ}
    (h : IsAdjointPair b A B a a' σ σ') {c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ k, ‖a k‖ ≤ α + β * |ω k - c|) (ha' : ∀ k, ‖a' k‖ ≤ α + β * |ω k - c|) :
    IsRelL2Bounded b ω c (A + B) (2 * α) (2 * β) := by
  rw [two_mul, two_mul]
  exact (IsRelL2Bounded.of_basis h.left h.injOn hα hβ ha).add
    (.of_basis h.right h.symm.injOn hα hβ ha')

namespace IsSqrtL2Bounded

variable {c v : ℝ} {A : Module.End ℂ M}

/-- A monomial operator whose coefficients satisfy `|a_k|² ≤ v² (ω_k - c)`. -/
theorem of_basis {a : κ → ℂ} {σ : κ → κ} (hA : ∀ k, A (b k) = a k • b (σ k))
    (hσ : Set.InjOn σ {k | a k ≠ 0}) (hv : 0 ≤ v) (ha : ∀ k, ‖a k‖ ^ 2 ≤ v ^ 2 * (ω k - c)) :
    IsSqrtL2Bounded b ω c A v := fun x ↦ by
  have h1 : diagonalEnd b (fun k ↦ ((v * √(ω k - c) : ℝ) : ℂ)) x =
      (v : ℂ) • diagonalEnd b (fun k ↦ (√(ω k - c) : ℂ)) x := by
    refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
    simp only [map_smul, Finsupp.smul_apply, repr_diagonalEnd, smul_eq_mul]
    push_cast
    ring
  refine (norm_toL2_monomial_le hA hσ x).trans ((norm_toL2_diagonalEnd_mono
    (g := fun k ↦ ((v * √(ω k - c) : ℝ) : ℂ)) (fun k ↦ ?_) x).trans_eq ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (ha k))).mpr (ha k) |>.trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]
  · rw [h1, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv]

theorem add {B : Module.End ℂ M} {v' : ℝ} (h : IsSqrtL2Bounded b ω c A v)
    (h' : IsSqrtL2Bounded b ω c B v') : IsSqrtL2Bounded b ω c (A + B) (v + v') := fun x ↦ by
  rw [LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h x) (h' x))

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {v : ι → ℝ}
    (h : ∀ i ∈ s, IsSqrtL2Bounded b ω c (A i) (v i)) :
    IsSqrtL2Bounded b ω c (∑ i ∈ s, A i) (∑ i ∈ s, v i) := fun x ↦ by
  rw [LinearMap.sum_apply, map_sum, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ h i hi x)

theorem smul (h : IsSqrtL2Bounded b ω c A v) (z : ℂ) :
    IsSqrtL2Bounded b ω c (z • A) (‖z‖ * v) := fun x ↦ by
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg z)

/-- A bound relative to `√(ω - c)` gives one relative to `ω - c`. -/
theorem isRelL2Bounded (h : IsSqrtL2Bounded b ω c A v) (hv : 0 ≤ v) :
    IsRelL2Bounded b ω c A v v := fun x ↦ by
  have h1 : IsRelL2Bounded b ω c (diagonalEnd b fun k ↦ (√(ω k - c) : ℂ)) 1 1 :=
    .of_basis (σ := id) (diagonalEnd_basis _) Function.injective_id.injOn zero_le_one zero_le_one
      fun k ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [le_abs_self (ω k - c), abs_nonneg (ω k - c)]
  have h2 := (h x).trans (mul_le_mul_of_nonneg_left (h1 x) hv)
  rwa [one_mul, one_mul, mul_add] at h2

end IsSqrtL2Bounded

/-! ### The operator on the domain of the diagonal operator -/

section Extension

/-- Multiplication by `ω - c` on the finite combinations. -/
theorem diagonalEnd_sub_apply (c : ℝ) (x : M) :
    diagonalEnd b (fun k ↦ ((ω k - c : ℝ) : ℂ)) x =
      diagonalEnd b (fun k ↦ (ω k : ℂ)) x - (c : ℂ) • x := by
  refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr_diagonalEnd,
    smul_eq_mul]
  push_cast
  ring

variable (b ω) in
/-- The finite combinations of the basis in the graph of `ω`. -/
def diagonalCore : M →ₗ[ℂ] (diagonalOperator ω).graph :=
  ((toL2 b).prod (toL2 b ∘ₗ diagonalEnd b fun k ↦ (ω k : ℂ))).codRestrict _ fun x ↦
    toL2_mem_graph_diagonalOperator (diagonalEnd_basis _) x

/-- **The finite combinations of the basis are a core** of the diagonal operator. -/
theorem denseRange_diagonalCore : DenseRange (diagonalCore b ω) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  have h1 : HasSum (fun k ↦ (x k • toL2 b (b k), y k • toL2 b (b k))) (x, y) :=
    (hasSum_smul_toL2_basis x).prodMk (hasSum_smul_toL2_basis y)
  refine mem_closure_of_tendsto (b := Filter.atTop)
    (f := fun s : Finset κ ↦ diagonalCore b ω (∑ k ∈ s, x k • b k)) ?_
    (Filter.Eventually.of_forall fun s ↦ ⟨_, rfl⟩)
  rw [tendsto_subtype_rng]
  refine Filter.Tendsto.congr (fun s ↦ ?_) h1
  rw [mem_graph_diagonalOperator] at hxy
  refine Prod.ext ?_ ?_
  · change _ = toL2 b (∑ k ∈ s, x k • b k)
    rw [Prod.fst_sum, map_sum]
    exact sum_congr rfl fun k _ ↦ (map_smul _ _ _).symm
  · change _ = toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) (∑ k ∈ s, x k • b k))
    rw [Prod.snd_sum, map_sum, map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, diagonalEnd_basis, smul_smul, map_smul, hxy, mul_comm]

variable (b ω) in
/-- **The operator defined by `A` on the domain of the diagonal operator `ω`** in `ℓ²(κ, ℂ)`, for a
relatively bounded `A` on the finite combinations of the basis. -/
def relExtension (A : Module.End ℂ M) : (diagonalOperator ω).domain →ₗ[ℂ] ℓ²(κ, ℂ) :=
  coreExtension (diagonalOperator ω) (diagonalCore b ω) (toL2 b ∘ₗ A)

namespace IsRelL2Bounded

variable {c α β : ℝ} {A : Module.End ℂ M} (h : IsRelL2Bounded b ω c A α β) (hα : 0 ≤ α)
  (hβ : 0 ≤ β)
include h hα hβ

private theorem norm_le_core (x : M) :
    ‖(toL2 b ∘ₗ A) x‖ ≤ (α + β * (1 + |c|)) * ‖diagonalCore b ω x‖ := by
  have h1 : ‖toL2 b x‖ ≤ ‖diagonalCore b ω x‖ := norm_fst_le (diagonalCore b ω x).val
  have h2 : ‖toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) x)‖ ≤ ‖diagonalCore b ω x‖ :=
    norm_snd_le (diagonalCore b ω x).val
  have h3 := h x
  rw [diagonalEnd_sub_apply, map_sub, map_smul] at h3
  have h4 := norm_sub_le (toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) x)) ((c : ℂ) • toL2 b x)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h4
  refine h3.trans ?_
  calc _ ≤ α * ‖diagonalCore b ω x‖ +
        β * (‖diagonalCore b ω x‖ + |c| * ‖diagonalCore b ω x‖) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = _ := by ring

/-- It extends `A`. -/
theorem relExtension_toL2 (x : M) (hx : toL2 b x ∈ (diagonalOperator ω).domain) :
    relExtension b ω A ⟨toL2 b x, hx⟩ = toL2 b (A x) :=
  coreExtension_apply denseRange_diagonalCore (h.norm_le_core hα hβ) x hx

/-- A closed condition on `x`, `ω x` and `A x` that holds for the finite combinations of the basis
holds on the domain. -/
theorem relExtension_induction {p : ℓ²(κ, ℂ) → ℓ²(κ, ℂ) → ℓ²(κ, ℂ) → Prop}
    (hp : IsClosed {z : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) × ℓ²(κ, ℂ) | p z.1 z.2.1 z.2.2})
    (h' : ∀ x, p (toL2 b x) (toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) x)) (toL2 b (A x)))
    (x : (diagonalOperator ω).domain) : p x (diagonalOperator ω x) (relExtension b ω A x) :=
  coreExtension_induction denseRange_diagonalCore (h.norm_le_core hα hβ) hp h' x

/-- **The relative bound** holds on the domain. -/
theorem norm_relExtension_le (x : (diagonalOperator ω).domain) :
    ‖relExtension b ω A x‖ ≤
      α * ‖(x : ℓ²(κ, ℂ))‖ + β * ‖diagonalOperator ω x - (c : ℂ) • (x : ℓ²(κ, ℂ))‖ := by
  refine h.relExtension_induction hα hβ
    (p := fun x y z ↦ ‖z‖ ≤ α * ‖x‖ + β * ‖y - (c : ℂ) • x‖) (isClosed_le ?_ ?_) (fun x ↦ ?_) x
  · fun_prop
  · fun_prop
  · rw [← map_smul, ← map_sub, ← diagonalEnd_sub_apply]
    exact h x

/-- The bound relative to the square root holds on the domain. -/
theorem norm_relExtension_sq_le {c' v : ℝ} (hv : IsSqrtL2Bounded b ω c' A v)
    (hω : ∀ k, c' ≤ ω k) (x : (diagonalOperator ω).domain) :
    ‖relExtension b ω A x‖ ^ 2 ≤ v ^ 2 *
      RCLike.re ⟪(x : ℓ²(κ, ℂ)), diagonalOperator ω x - (c' : ℂ) • (x : ℓ²(κ, ℂ))⟫_ℂ := by
  refine h.relExtension_induction hα hβ
    (p := fun x y z ↦ ‖z‖ ^ 2 ≤ v ^ 2 * RCLike.re ⟪x, y - (c' : ℂ) • x⟫_ℂ) (isClosed_le ?_ ?_)
      (fun x ↦ ?_) x
  · fun_prop
  · fun_prop
  · rw [← map_smul, ← map_sub, ← diagonalEnd_sub_apply]
    have h1 : ‖toL2 b (diagonalEnd b (fun k ↦ (√(ω k - c') : ℂ)) x)‖ ^ 2 =
        RCLike.re ⟪toL2 b x, toL2 b (diagonalEnd b (fun k ↦ ((ω k - c' : ℝ) : ℂ)) x)⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine congrArg _ (tsum_congr fun k ↦ ?_)
      rw [toL2_apply, toL2_apply, toL2_apply, repr_diagonalEnd, repr_diagonalEnd, ← smul_eq_mul,
        ← smul_eq_mul, inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (hω k))]
    rw [← h1, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv x) 2

/-- The operator is symmetric on the domain if `A` is. -/
theorem relExtension_symm (hs : ∀ x y, basisInner b (A x) y = basisInner b x (A y))
    (x y : (diagonalOperator ω).domain) :
    ⟪relExtension b ω A x, y⟫_ℂ = ⟪(x : ℓ²(κ, ℂ)), relExtension b ω A y⟫_ℂ := by
  refine h.relExtension_induction hα hβ
    (p := fun x _ z ↦ ⟪z, y⟫_ℂ = ⟪x, relExtension b ω A y⟫_ℂ) (isClosed_eq ?_ ?_) (fun x ↦ ?_) x
  · fun_prop
  · fun_prop
  refine h.relExtension_induction hα hβ
    (p := fun y _ z ↦ ⟪toL2 b (A x), y⟫_ℂ = ⟪toL2 b x, z⟫_ℂ) (isClosed_eq ?_ ?_) (fun y ↦ ?_) y
  · fun_prop
  · fun_prop
  · rw [inner_toL2, inner_toL2, hs]

/-- The operator `ω + A` on the domain of `ω` extends the operator on the finite combinations of the
basis. -/
theorem toL2_mem_graph (x : M) :
    (toL2 b x, toL2 b ((diagonalEnd b (fun k ↦ (ω k : ℂ)) + A) x)) ∈
      (addOn (diagonalOperator ω) (relExtension b ω A)).graph := by
  have h1 := toL2_mem_graph_diagonalOperator (diagonalEnd_basis fun k ↦ (ω k : ℂ)) x (b := b)
  have h2 := LinearPMap.mem_domain_of_mem_graph h1
  refine mem_graph_addOn.mpr ⟨h2, ?_⟩
  rw [h.relExtension_toL2 hα hβ, LinearMap.add_apply, map_add,
    (diagonalOperator ω).mem_graph_snd_inj ((diagonalOperator ω).mem_graph ⟨_, h2⟩) h1 rfl]

/-! ### The ground state -/

/-- **A nondegenerate ground level under a relatively bounded perturbation**, to second order with
error bound. Let `ω(k) ≥ ω(k₀) + Δ` for all configurations `k ≠ k₀`, let `A` be symmetric with
`‖A x‖ ≤ α ‖x‖ + β ‖(ω - ω(k₀)) x‖`, and let `v = α + β Δ` satisfy `10 v ≤ Δ`. Let
`A k₀ = Σ_q a_q |s_q⟩` with configurations `s_q ≠ k₀` that are distinct where `a_q ≠ 0`. Then
`ω + A` is self-adjoint on the domain of `ω` and has a ground state, unique up to a factor, with
energy `ω(k₀) - Σ_q |a_q|² / (ω(s_q) - ω(k₀))` up to `200 v³ / Δ²`, and every other eigenvalue is at
least `ω(k₀) + Δ - 2 v`. -/
theorem exists_groundState {k₀ : κ} (hc : c = ω k₀) {Δ : ℝ} (hΔ : 0 < Δ)
    (hω : ∀ k, k ≠ k₀ → ω k₀ + Δ ≤ ω k)
    (hs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) (hv : 10 * (α + β * Δ) ≤ Δ)
    {Q : Type*} [Fintype Q] {s : Q → κ} {a : Q → ℂ} (hAk : A (b k₀) = ∑ q, a q • b (s q))
    (hinj : Set.InjOn s {q | a q ≠ 0}) (hs₀ : ∀ q, a q ≠ 0 → s q ≠ k₀) :
    IsSelfAdjoint (addOn (diagonalOperator ω) (relExtension b ω A)) ∧
      ∃ (e : ℝ) (x₀ : ℓ²(κ, ℂ)), ‖x₀‖ = 1 ∧
        (x₀, (e : ℂ) • x₀) ∈ (addOn (diagonalOperator ω) (relExtension b ω A)).graph ∧
        |e - ω k₀| ≤ 2 * (α + β * Δ) ∧
        (∀ (z : ℂ) (x : ℓ²(κ, ℂ)), x ≠ 0 →
          (x, z • x) ∈ (addOn (diagonalOperator ω) (relExtension b ω A)).graph →
            z.im = 0 ∧ (z = e ∧ x ∈ Submodule.span ℂ {x₀} ∨
              ω k₀ + Δ - 2 * (α + β * Δ) ≤ z.re)) ∧
        |e - (ω k₀ - ∑ q, ‖a q‖ ^ 2 / (ω (s q) - ω k₀))| ≤
          200 * (α + β * Δ) ^ 3 / Δ ^ 2 := by
  classical
  subst hc
  have hmem := fun x : M ↦
    toL2_mem_graph_diagonalOperator (diagonalEnd_basis fun k ↦ (ω k : ℂ)) x (b := b)
  have hdom := fun x : M ↦ LinearPMap.mem_domain_of_mem_graph (hmem x)
  have hTx : ∀ x : M, diagonalOperator ω ⟨toL2 b x, hdom x⟩ =
      toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) x) := fun x ↦
    (diagonalOperator ω).mem_graph_snd_inj ((diagonalOperator ω).mem_graph _) (hmem x) rfl
  have hVx : ∀ x : M, relExtension b ω A ⟨toL2 b x, hdom x⟩ = toL2 b (A x) := fun x ↦
    h.relExtension_toL2 hα hβ x _
  have hinner : ∀ x : ℓ²(κ, ℂ), ⟪toL2 b (b k₀), x⟫_ℂ = x k₀ := fun x ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_single k₀]
    · rw [toL2_apply, b.repr_self, Finsupp.single_eq_same]
      simp
    · intro k hk
      rw [toL2_apply, b.repr_self, Finsupp.single_eq_of_ne hk, inner_zero_left]
  obtain ⟨h1, e, x₀, h2, h3, h4, h5, h6⟩ := exists_groundState_of_relBounded
    (isSelfAdjoint_diagonalOperator ω) (c := ω k₀) hΔ ⟨toL2 b (b k₀), hdom _⟩
    (norm_toL2_basis k₀) (by rw [hTx, diagonalEnd_basis, map_smul]) (fun x hx ↦ by
      rw [hinner] at hx
      have h1 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (x : ℓ²(κ, ℂ)) (diagonalOperator ω x))
      have h2 := (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (x : ℓ²(κ, ℂ)) x)).mul_left
        (ω k₀ + Δ)
      rw [show (⟪(x : ℓ²(κ, ℂ)), x⟫_ℂ).re = ‖(x : ℓ²(κ, ℂ))‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _] at h2
      refine hasSum_le (fun k ↦ ?_) h2 h1
      rw [mem_graph_diagonalOperator.mp ((diagonalOperator ω).mem_graph x) k,
        ← smul_eq_mul (ω k : ℂ), inner_smul_right, Complex.re_ofReal_mul]
      by_cases hk : k = k₀
      · rw [hk, hx, inner_zero_left, Complex.zero_re, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hω k hk) 
          (inner_self_nonneg (𝕜 := ℂ) (x := (x : ℓ²(κ, ℂ)) k)))
    (h.relExtension_symm hα hβ hs) hα hβ (h.norm_relExtension_le hα hβ) hv
  refine ⟨h1, e, x₀, h2, h3, h4, h5, ?_⟩
  have hvec : b.repr (A (b k₀)) = ∑ q, Finsupp.single (s q) (a q) := by
    rw [hAk, map_sum]
    exact sum_congr rfl fun q _ ↦ by rw [map_smul, b.repr_self, Finsupp.smul_single_one]
  have h0 : b.repr (A (b k₀)) k₀ = 0 := by
    rw [hvec, Finsupp.finsetSum_apply]
    refine sum_eq_zero fun q _ ↦ ?_
    by_cases hq : a q = 0
    · rw [hq, Finsupp.single_zero, Finsupp.zero_apply]
    · exact Finsupp.single_eq_of_ne (hs₀ q hq).symm
  set w : M := diagonalEnd b (fun k ↦ (((ω k - ω k₀)⁻¹ : ℝ) : ℂ)) (A (b k₀)) with hw
  have h7 := h6 ⟨toL2 b w, hdom w⟩
    (by rw [hinner, toL2_apply, repr_diagonalEnd, h0, mul_zero]) (by
      rw [hTx, hVx, hinner, toL2_apply, h0, zero_smul, sub_zero, ← map_smul, ← map_sub,
        ← diagonalEnd_sub_apply]
      refine congrArg _ (b.repr.injective (Finsupp.ext fun k ↦ ?_))
      rw [repr_diagonalEnd, repr_diagonalEnd, ← mul_assoc, ← Complex.ofReal_mul]
      by_cases hk : k = k₀
      · rw [hk, h0, mul_zero]
      · rw [mul_inv_cancel₀ (by linarith [hω k hk]), Complex.ofReal_one, one_mul])
  rw [hVx, hinner, toL2_apply, h0, Complex.zero_re, add_zero, inner_toL2,
    basisInner_eq_sum b subset_rfl] at h7
  have h8 : (∑ k ∈ (b.repr (A (b k₀))).support, star (b.repr (A (b k₀)) k) * b.repr w k).re =
      ∑ q, ‖a q‖ ^ 2 / (ω (s q) - ω k₀) := by
    have h9 := Finsupp.sum_support_sum_single hinj fun k ↦ (ω k - ω k₀)⁻¹
    rw [← hvec] at h9
    simp only [inv_mul_eq_div] at h9
    rw [← h9, Complex.re_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hw, repr_diagonalEnd, mul_left_comm, Complex.re_ofReal_mul, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      inv_mul_eq_div]
  rwa [h8] at h7

end IsRelL2Bounded

end Extension

end ManyBody

end
