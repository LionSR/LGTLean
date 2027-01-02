/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SignedBasis
import LGTLean.Net.InversePositive.Complex

/-!
# Positivity of the eigenvalues of the two matrix factors

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The signed kets are `e_j = (-1) ^ j |x + j, y + n - j; t⟩`.

Let `T_A`, `T_B` be the determinants of the irreducible annihilation operators of the two species.
Let `A = Q.mat false n t` be the matrix of `T_A T_A†` in the signed kets with `t` unpaired
determinants, and `B = Q.mat true n t` that of `T_B T_B†` in those with `t + 1`, multiplied by the
positive integers `Q.scale false n t` and `Q.scale true n t` that clear the denominators. They are
five-diagonal integer matrices of order `n + 1`; `Q.product n t = A * B`, and `Q.totalScale n t` is
the product of the two integers. The matrices are not symmetric, because the kets are not
orthogonal, but `T_s T_s†` is positive in the inner product of the Fock space and `T_s†` is
injective. So every real eigenvalue of `A` and of `B` is positive. The off-diagonal entries of both
matrices are nonpositive.

For such matrices the Perron–Frobenius theorem gives a smallest positive eigenvalue of `A * B`,
which is simple, with an eigenvector with positive entries. Here the theorem is a hypothesis, which
keeps its proof out of the imports of this file: `PerronFor ι` says that every nonnegative real
matrix on the index set `ι` has an eigenvalue `ρ` with a nonzero nonnegative eigenvector, that
`|r| ≤ ρ` for its real eigenvalues `r`, and that the eigenspace at `ρ` is a line if the matrix and
this eigenvector are strictly positive.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.product`, `LGT.SU3Vertex.LoopChart.LoopChain.totalScale`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.positiveRoots`: the real eigenvalues of `A` and `B` are
  positive.
* `LGT.SU3Vertex.LoopChart.LoopChain.bottom`: the lowest positive eigenvalue of `A * B`, given
  `PerronFor`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

/-- If `d T_s T_s† p = r p` with `d > 0` and `r` real, for a nonzero harmonic polynomial `p` of the
form `T_a ^ t * F(N)`, then `r > 0`. -/
theorem block_root_pos (s : Bool) {p : Fock} {t : ℕ} (hp : p ∈ pairFunctions false t)
    (hh : p ∈ harmonic) (hne : p ≠ 0) {d r : ℝ} (hd : 0 < d)
    (he : (d : ℂ) • block s p = (r : ℂ) • p) : 0 < r := by
  have he' := congrArg (fun q ↦ ⟪p, q⟫_ℂ) he
  change ⟪p, (d : ℂ) • block s p⟫_ℂ = ⟪p, (r : ℂ) • p⟫_ℂ at he'
  rw [inner_smul_right, inner_smul_right, block, LinearMap.comp_apply,
    ← inner_tripleCreate s (tripleCreate_mem_harmonic s hh),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he'
  have h : d * ‖tripleCreate s p‖ ^ 2 = r * ‖p‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact he'
  have hn := norm_pos_iff.mpr (create_ne_zero s hp hh hne)
  exact pos_of_mul_pos_left (h ▸ mul_pos hd (pow_pos hn 2)) (sq_nonneg ‖p‖)

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Every real eigenvalue of the matrix of `T_s T_s†` is positive. -/
theorem positiveRoots : PositiveRoots (Q.mat s n t) := by
  intro r v hv he
  have h := complex_eigen he
  rw [Q.map_mat] at h
  have hh := congrArg (Q.synth n (height s t)) h
  rw [Q.synth_action, map_smul, ← Q.map_scale s n t Complex.ofRealHom] at hh
  apply block_root_pos s (Q.synth_pair _ _ _) (Q.synth_harmonic _ _ _) _ (Q.scale_pos s n t) hh
  exact fun hz ↦ complex_ne_zero hv ((Q.synth_injective n (height s t))
    (hz.trans (map_zero _).symm))

/-- The matrix `A * B` of order `n + 1`, with `A`, `B` the matrices of `T_A T_A†` and `T_B T_B†` in
the signed kets, with cleared denominators. Its eigenvalues are `totalScale` times the nonzero
eigenvalues of the seventh Casimir operator in the sector with `n + 1` circuits. -/
def product {R : Type*} [CommRing R] : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Q.mat false n t * Q.mat true n t

/-- The product of the two denominators cleared in `A` and `B`. -/
def totalScale {R : Type*} [CommRing R] : R := Q.scale false n t * Q.scale true n t

/-- The product of the two denominators is positive. -/
theorem totalScale_pos : (0 : ℝ) < Q.totalScale n t :=
  mul_pos (Q.scale_pos false n t) (Q.scale_pos true n t)

/-- Ring homomorphisms map the product matrix over `R` to the product matrix over `S`. -/
theorem map_product {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (Q.product n t).map f = Q.product n t := by
  rw [product, Matrix.map_mul, Q.map_mat, Q.map_mat, product]

theorem map_totalScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (Q.totalScale n t) = Q.totalScale n t := by
  rw [totalScale, map_mul, Q.map_scale, Q.map_scale, totalScale]

/-- **The lowest positive eigenvalue of `A * B`** is simple, with an eigenvector with positive
entries. The Perron–Frobenius theorem for matrices of this order is the hypothesis `pf`. -/
theorem bottom (pf : PerronFor (Fin (n + 1))) : ∃ l v, IsBottom (Q.product n t) l v :=
  (Q.connected false n t).product (Q.connected true n t)
    (Q.positiveRoots false n t) (Q.positiveRoots true n t) pf

end LoopChain

end LGT.SU3Vertex.LoopChart

end
