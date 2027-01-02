/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterStates

/-!
# Initializing some sites of a register in basis states

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`; the Hilbert space
has the basis `Config X = ∏ v, X v`. Let `S ⊆ V` be a region and `f` a vector on `S`, which may be
entangled. For a configuration `a`, `ManyBody.Registers.pin S a f` is the vector
`f ⊗ (⊗_{v ∉ S} e_{a v})`, in which the sites outside of `S` are in the basis states given by `a`.

## Main results

* `ManyBody.Registers.pin_norm`: `‖pin S a f‖ = ‖f‖`.
* `ManyBody.Registers.pin_product`: a product `⊗_v B v` of matrices on single sites that are trivial
  on `S` maps this vector to `f ⊗ (⊗_{v ∉ S} (column a v of B v))`. In Lean this vector is
  `ManyBody.Registers.attach`.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Registers

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S : Finset V}

/-- The vector `f ⊗ (⊗_{v ∉ S} e_{a v})`: its value at `x` is `f (x|_S)` if `x` agrees with `a`
outside of `S`, and zero otherwise. -/
def pin (S : Finset V) (a : Config X) :
    EuclideanSpace ℂ (RegionConfig X S) →ₗ[ℂ] EuclideanSpace ℂ (Config X) where
  toFun f := WithLp.toLp 2 fun x ↦
    if (cutEquiv X S x).2 = (cutEquiv X S a).2 then f (cutEquiv X S x).1 else 0
  map_add' f g := by ext x; simp; split <;> simp
  map_smul' c f := by ext x; simp

omit [∀ v, Fintype (X v)] in
theorem pin_apply (a : Config X) (f : EuclideanSpace ℂ (RegionConfig X S)) (x : Config X) :
    pin S a f x =
      if (cutEquiv X S x).2 = (cutEquiv X S a).2 then f (cutEquiv X S x).1 else 0 := rfl

omit [∀ v, Fintype (X v)] in
/-- The vector `pin S a f` is only nonzero at configurations that agree with `a` outside of `S`. -/
theorem pin_support {a x : Config X} {f : EuclideanSpace ℂ (RegionConfig X S)}
    (h : pin S a f x ≠ 0) : ∀ v ∈ Sᶜ, x v = a v := by
  have he : (cutEquiv X S x).2 = (cutEquiv X S a).2 := by
    by_contra hn
    exact h (ite_eq_right hn)
  exact fun _ hv ↦ cutEquiv_snd_eq_iff.1 he _ (mem_compl.1 hv)

/-- `‖pin S a f‖ = ‖f‖`. -/
theorem pin_norm (a : Config X) (f : EuclideanSpace ℂ (RegionConfig X S)) :
    ‖pin S a f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (cutEquiv X S).symm.sum_comp, Fintype.sum_prod_type]
  simp [pin_apply, apply_ite (‖·‖), ite_pow]

/-- If `B v = 1` for `v ∈ S`, then the product `⊗_v B v` maps `pin S a f` to the tensor product of
`f` with the columns `a v` of the matrices `B v`, `v ∉ S`. -/
theorem pin_product (a : Config X) (f : EuclideanSpace ℂ (RegionConfig X S))
    (B : (v : V) → Matrix (X v) (X v) ℂ) (hB : ∀ v ∈ S, B v = 1) :
    piKronecker B *ᵥ (pin S a f).ofLp =
      attach S (fun v x ↦ B v x (a v)) f.ofLp := by
  funext x
  let y := (cutEquiv X S).symm ((cutEquiv X S x).1, (cutEquiv X S a).2)
  have hy : cutEquiv X S y = ((cutEquiv X S x).1, (cutEquiv X S a).2) :=
    Equiv.apply_symm_apply _ _
  have hi : ∀ v ∈ S, y v = x v := cutEquiv_fst_eq_iff.1 (by rw [hy])
  have ho : ∀ v ∉ S, y v = a v := cutEquiv_snd_eq_iff.1 (by rw [hy])
  rw [mulVec, dotProduct, sum_eq_single_of_mem y (mem_univ _)]
  · change _ * pin S a f y = _
    rw [piKronecker_apply, ← prod_mul_prod_compl S, pin_apply, hy, attach_apply]
    have hs : ∏ v ∈ S, B v (x v) (y v) = 1 :=
      prod_eq_one fun v hv ↦ by rw [hB v hv, hi v hv, one_apply_eq]
    rw [hs, one_mul, ite_eq_left rfl, mul_comm]
    exact congrArg (f.ofLp (fun v ↦ x v) * ·)
      (prod_congr rfl fun i hi ↦ by rw [ho i (mem_compl.1 hi)])
  · intro z _ hz
    by_cases h : pin S a f z = 0
    · exact mul_eq_zero_of_right _ h
    have hn : ¬∀ v ∈ S, x v = z v := by
      intro he
      exact hz (funext fun v ↦ by
        by_cases hv : v ∈ S
        · exact (he v hv).symm.trans (hi v hv).symm
        · exact (pin_support h v (mem_compl.2 hv)).trans (ho v hv).symm)
    push Not at hn
    obtain ⟨v, hv, hv'⟩ := hn
    rw [piKronecker_apply, prod_eq_zero (mem_univ v), zero_mul]
    rw [hB v hv, Matrix.one_apply, ite_eq_right hv']

end ManyBody.Registers

end
