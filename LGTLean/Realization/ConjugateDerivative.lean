/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ConfigurationValue
import LGTLean.Realization.RepresentativeFunctionsHaar

/-!
# Derivatives of complex conjugates and of polynomials

For a unitary representation and a Hermitian generator `T` the left electric field `E_T` of a link
is `-i` times a real derivation: `E_T (conj f) = -conj (E_T f)`. We record this for the functions of
the configurations of all links (`LGT.RepFunctions.HasLinkDeriv.star`), together with the chain rule
for a polynomial (`LGT.RepFunctions.HasLinkDeriv.polynomial`).

*Source.* The Hermitian operators `L_a` of arXiv:1409.3085v2, lines 111–129.
-/

open Matrix ManyBody
open scoped TensorProduct Polynomial

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {E : Type*} [Fintype E] [DecidableEq E] {e : E} {X : lieAlgebra D}

namespace HasLinkDeriv

/-- **The derivative of the complex conjugate** along a Hermitian generator `T`:
`E_T (conj f) = -conj (E_T f)`. -/
theorem star (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hX : X.val.IsHermitian) {F F' : (E → G) → ℂ}
    (h : HasLinkDeriv e X F F') :
    HasLinkDeriv e X (fun u ↦ Star.star (F u)) fun u ↦ -Star.star (F' u) := by
  have key : ∀ x : ℂ ⊗[ℂ] (⨂[ℂ] _ : E, Space D), HasLinkDeriv e X
      (fun u ↦ Star.star (value u x)) fun u ↦ -Star.star (value u (linkGen ℂ e X x)) := by
    intro x
    induction x with
    | add x y hx hy =>
      exact (hx.add hy).congr (fun u ↦ by rw [map_add, star_add]) fun u ↦ by
        rw [map_add, map_add, star_add, neg_add]
    | tmul m l =>
      induction l using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        refine ⟨(Star.star (r * m)) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun e ↦ conj hU (f e),
          fun u ↦ ?_, fun u ↦ ?_⟩
        · beta_reduce
          rw [TensorProduct.tmul_smul, map_smul, value_tmul_tprod, value_tmul_tprod]
          simp only [conj_apply, smul_eq_mul, star_mul', star_prod]
          ring
        · beta_reduce
          rw [TensorProduct.tmul_smul, map_smul, map_smul, linkGen, LinearMap.lTensor_tmul,
            LinearMap.lTensor_tmul, siteEnd_tprod, siteEnd_tprod, value_tmul_tprod,
            value_tmul_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
            ← Finset.mul_prod_erase Finset.univ (fun c ↦ (Function.update f e _ c).val (u c))
              (Finset.mem_univ e), Function.update_self, Function.update_self,
            leftGen_conj hU hX, neg_apply, conj_apply]
          have h1 : ∏ c ∈ Finset.univ.erase e,
              (Function.update (fun e ↦ conj hU (f e)) e (-conj hU (leftGen D X (f e))) c).val
                (u c) = Star.star (∏ c ∈ Finset.univ.erase e,
                  (Function.update f e (leftGen D X (f e)) c).val (u c)) := by
            rw [star_prod]
            exact Finset.prod_congr rfl fun c hc ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hc),
                Function.update_of_ne (Finset.ne_of_mem_erase hc), conj_apply]
          rw [h1]
          simp only [smul_eq_mul, star_mul']
          ring
      | add x y hx hy =>
        exact (hx.add hy).congr (fun u ↦ by rw [TensorProduct.tmul_add, map_add, star_add])
          fun u ↦ by rw [TensorProduct.tmul_add, map_add, map_add, star_add, neg_add]
  obtain ⟨x, hx, hx'⟩ := h
  exact (key x).congr (fun u ↦ by rw [hx]) fun u ↦ by rw [hx']

/-- The chain rule for a polynomial. -/
theorem polynomial (q : ℂ[X]) {F F' : (E → G) → ℂ} (h : HasLinkDeriv e X F F') :
    HasLinkDeriv e X (fun u ↦ q.eval (F u)) fun u ↦ q.derivative.eval (F u) * F' u := by
  have hpow : ∀ k : ℕ, HasLinkDeriv e X (fun u ↦ F u ^ k)
      fun u ↦ (k : ℂ) * F u ^ (k - 1) * F' u := by
    intro k
    induction k with
    | zero => simpa using const (D := D) e X (1 : ℂ)
    | succ k ih =>
      refine (ih.mul h).congr (fun u ↦ (pow_succ _ _).symm) fun u ↦ ?_
      rcases k with _ | k
      · simp
      · push_cast
        ring
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (fun u ↦ by rw [Polynomial.eval_add]) fun u ↦ by
      rw [Polynomial.derivative_add, Polynomial.eval_add, add_mul]
  | monomial k c =>
    refine ((hpow k).map (LinearMap.mulLeft ℂ c)).congr (fun u ↦ ?_) fun u ↦ ?_
    · rw [Polynomial.eval_monomial, LinearMap.mulLeft_apply]
    · rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, LinearMap.mulLeft_apply]
      ring

end HasLinkDeriv

end RepFunctions

end LGT

end
