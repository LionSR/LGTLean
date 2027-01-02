/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.LoopPolynomial
import LGTLean.Rep.MatrixRepresentation

/-!
# The dual of a vector-valued polynomial in the holonomy of a loop

Setting: a group `G` with a unitary matrix representation `D`, and functions of one group element
`h`, the holonomy of a loop. `loopPolynomials D r` is the space spanned by the products of at most
`r` entries of `D(h)`. Two facts are proved:

* if `f` belongs to this space, so does `h ↦ \overline{f(h⁻¹)}`, because `D(h⁻¹)_{ij}` is the
  conjugate of `D(h)_{ji}`;
* if `f = (f_i)` transforms as a vector, `f(g h g⁻¹) = D(g) f(h)`, then the products
  `f_i(u) \overline{f_j(v)}` for two loops at the ends of a line transform under gauge
  transformations at the two ends like the matrix elements of a Wilson line between them.

So a charge at one end and its dual at the other can be screened by two loops with the same number
of matrix factors. This supplies the two charges for the screening question of
arXiv:1701.06941, §4.2, lines 1757–1768.

## Main results

* `LGT.star_inv_mem_loopPolynomials`, `LGT.loopVector_pair_transform`
-/

open Matrix

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hU

/-- If `f` is a polynomial of degree at most `r` in the entries of `D(h)`, with `D` unitary, then
so is `h ↦ \overline{f(h⁻¹)}`. -/
theorem star_inv_mem_loopPolynomials {r : ℕ} {f : G → ℂ} (hf : f ∈ loopPolynomials D r) :
    (fun g ↦ star (f g⁻¹)) ∈ loopPolynomials D r := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, i, j, rfl⟩ := hf
    exact Submodule.subset_span ⟨k, hk, j, i, funext fun g ↦ by
      simp only [star_prod, map_inv_apply_eq_star D (hU g), star_star]⟩
  | zero =>
    simp only [Pi.zero_apply, star_zero]
    exact Submodule.zero_mem _
  | add f f' _ _ ih ih' =>
    simp only [Pi.add_apply, star_add]
    exact Submodule.add_mem _ ih ih'
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    exact Submodule.smul_mem _ (star c) ih

/-- Let `f(g h g⁻¹) = D(g) f(h)` with `D` unitary. Then `f_i(x⁻¹ u x) \overline{f_j(y⁻¹ v y)} =
∑_{a,b} D(x⁻¹)_{ia} D(y)_{bj} f_a(u) \overline{f_b(v)}`, so the product transforms as a matrix
element of an open Wilson line from the base point of `u` to that of `v`. -/
theorem loopVector_pair_transform {f : n → G → ℂ}
    (hf : ∀ g h : G, (fun i ↦ f i (g * h * g⁻¹)) = D g *ᵥ (fun i ↦ f i h))
    (x y u v : G) (i j : n) :
    f i (x⁻¹ * u * (x⁻¹)⁻¹) * star (f j (y⁻¹ * v * (y⁻¹)⁻¹)) =
      ∑ a, ∑ b, (D x⁻¹ i a * D y b j) * (f a u * star (f b v)) := by
  have h (g t : G) (k : n) : f k (g * t * g⁻¹) = ∑ a, D g k a * f a t :=
    congrFun (hf g t) k
  rw [h, h, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [star_mul', map_inv_apply_eq_star D (hU y), star_star, mul_mul_mul_comm]

end LGT
