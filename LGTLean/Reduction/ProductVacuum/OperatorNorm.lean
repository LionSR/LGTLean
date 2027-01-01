/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Symmetry
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Perturbations of a product vacuum that are bounded in operator norm

Let `H = Σ_e ε_e + Σ_p V_p` be as in `LGTLean/Reduction/ProductVacuum/Gap.lean`, with the terms
`V_p` bounded by `v` in the norm of the operators on the Hilbert space of configurations, instead
of a bound of their column sums. A term supported on at most `k` sites changes the set of excited
sites only inside its support, so it couples a set `I` of excited sites to at most `2^k` others, and
the Cauchy–Schwarz inequality bounds it by `2^{k/2} v` in the norm `Σ_I ‖P_I f‖₂`. The theorems of
`Gap.lean` and `Symmetry.lean` for the block norm with `p = 2` then apply: if

`2 e (2^{k/2} v) d (k + 1) ≤ Δ`,

there is a dressed vacuum with gap `Δ - 2 e (2^{k/2} v) d`. Neither the condition nor the gap
depends on the number of sites, on the number of terms, or on the dimensions of the sites. The last
point is what a bound of column sums does not give in general: a term with a bounded operator norm,
such as the character of a plaquette of `SU(N)` in a basis of matrix coefficients, can have column
sums that grow with the dimensions.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.IsWeakPerturbationL2` — weak perturbations with a bound of the operator norms.

## Main results

* `LGT.ProductVacuum.blockNorm_two_mulVec_le` — the norm of a supported matrix on `Σ_I ‖P_I f‖₂`.
* `LGT.ProductVacuum.IsWeakCoupling.isWeakPerturbationIn` — local terms of bounded operator norm for
  an exchange factor, such as the even operators of fermions.
* `LGT.ProductVacuum.IsWeakPerturbationL2.exists_isDressedVacuum` — the gap for operator norms.
* `LGT.ProductVacuum.IsWeakPerturbationL2.exists_isSymmetricDressing` — the same with a dressing
  that commutes with the product symmetries.
-/

open ManyBody
open scoped ENNReal Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X)

/-- The squares of the norms of the blocks add up to the square of the norm. -/
theorem sum_norm_sq_block (g : Config X → ℂ) :
    ∑ I, ‖WithLp.toLp 2 fun x ↦ if excited o x = I then g x else 0‖ ^ 2 =
      ‖WithLp.toLp 2 g‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (excited o x)]
  · simp
  · intro I _ hI
    simp [Ne.symm hI]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- A matrix that changes the set of excited sites only within a set of at most `k` sites maps a
function with one set of excited sites to at most `2^k` blocks, so that the sum of the norms of the
blocks is at most `2^{k/2}` times the norm. -/
theorem blockNorm_two_mulVec_le_norm {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : ∀ x y, A x y ≠ 0 → ∀ e ∉ s, (x e = o e ↔ y e = o e)) {k : ℕ} (hk : s.card ≤ k)
    {I : Finset E} {g : Config X → ℂ} (hg : ∀ x, g x ≠ 0 → excited o x = I) :
    blockNorm 2 o (A *ᵥ g) ≤ √2 ^ k * ‖WithLp.toLp 2 (A *ᵥ g)‖ := by
  set a : Finset E → ℝ := fun J ↦
    ‖WithLp.toLp 2 fun x ↦ if excited o x = J then (A *ᵥ g) x else 0‖ with ha
  set 𝒥 := s.powerset.image fun t ↦ I \ s ∪ t with h𝒥
  have hcard : (𝒥.card : ℝ) ≤ 2 ^ k := by
    have h1 : 𝒥.card ≤ 2 ^ s.card := by
      rw [← Finset.card_powerset]
      exact Finset.card_image_le
    calc (𝒥.card : ℝ) ≤ 2 ^ s.card := by exact_mod_cast h1
      _ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  have hzero : ∀ J ∉ 𝒥, a J = 0 := by
    intro J hJ
    rw [ha, norm_eq_zero]
    ext x
    change (if excited o x = J then (A *ᵥ g) x else 0) = 0
    split_ifs with hx
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_contra h
      have h1 := hg y (right_ne_zero_of_mul h)
      refine hJ (Finset.mem_image.mpr ⟨J ∩ s, Finset.mem_powerset.mpr
        Finset.inter_subset_right, ?_⟩)
      ext e
      by_cases he : e ∈ s
      · simp [he]
      · have h2 := hA x y (left_ne_zero_of_mul h) e he
        simp [he, ← hx, ← h1, h2]
    · rfl
  have h1 : blockNorm 2 o (A *ᵥ g) = ∑ J ∈ 𝒥, a J := by
    rw [blockNorm_eq_sum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun J _ hJ ↦ hzero J hJ).symm
  have h2 : ∑ J ∈ 𝒥, a J ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ g)‖ ^ 2 := by
    rw [← sum_norm_sq_block o]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [h1]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc (∑ J ∈ 𝒥, a J) ^ 2 ≤ 𝒥.card * ∑ J ∈ 𝒥, a J ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 2 ^ k * ‖WithLp.toLp 2 (A *ᵥ g)‖ ^ 2 :=
        mul_le_mul hcard h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow (√2 ^ k), ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt zero_le_two]

/-- **A local matrix in the norm `Σ_I ‖P_I f‖₂`**: a matrix that changes the set of excited sites
only within a set of at most `k` sites, of operator norm at most `v`, has norm at most `2^{k/2} v`,
whatever the dimensions of the sites. It couples a set of excited sites to at most `2^k` others. -/
theorem blockNorm_two_mulVec_le {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : ∀ x y, A x y ≠ 0 → ∀ e ∉ s, (x e = o e ↔ y e = o e)) {k : ℕ} (hk : s.card ≤ k)
    {v : ℝ} (hv : ‖A‖ ≤ v) (f : Config X → ℂ) :
    blockNorm 2 o (A *ᵥ f) ≤ √2 ^ k * v * blockNorm 2 o f := by
  have hv0 : 0 ≤ v := (norm_nonneg A).trans hv
  -- The estimate for one block.
  have key : ∀ (I : Finset E) (g : Config X → ℂ), (∀ x, g x ≠ 0 → excited o x = I) →
      blockNorm 2 o (A *ᵥ g) ≤ √2 ^ k * v * ‖WithLp.toLp 2 g‖ := by
    intro I g hg
    refine (blockNorm_two_mulVec_le_norm o hA hk hg).trans ?_
    rw [mul_assoc]
    gcongr
    exact (A.l2_opNorm_mulVec (WithLp.toLp 2 g)).trans (by gcongr)
  set P : Finset E → Config X → ℂ := fun I x ↦ if excited o x = I then f x else 0 with hP
  have hsum : A *ᵥ f = ∑ I, A *ᵥ P I := by
    rw [← Matrix.mulVec_sum]
    congr 1
    funext x
    simp [hP]
  rw [hsum, blockNorm_eq_sum 2 o f, Finset.mul_sum]
  exact (blockNorm_sum_le 2 o _ _).trans (Finset.sum_le_sum fun I _ ↦
    key I (P I) fun x hx ↦ (ite_ne_right_iff.mp hx).1)

variable {ι : Type*} [Fintype ι] {S : ι → Finset E}

/-- **A weak perturbation of a product vacuum in operator norm**: one-site energies that vanish on
the vacuum state of the site and are at least `Δ > 0` on the others, and an interaction whose terms
are supported on at most `k` sites, at most `d` of them at any site, with operator norms at most
`v`, such that `2 e (2^{k/2} v) d (k + 1) ≤ Δ`. The condition does not involve the number of sites,
the dimensions of the sites, or the number of terms. -/
structure IsWeakPerturbationL2 (ε : ∀ e, X e → ℝ) (Φ : Interaction X S) (Δ v : ℝ) (k d : ℕ) : Prop
    extends IsWeakCoupling o ε S Δ (√2 ^ k * v) k d where
  /-- The operator norm of a term is at most `v`. -/
  norm_le : ∀ i, ‖Φ.term i‖ ≤ v

variable {o} {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}

/-- **Local terms of bounded operator norm** for an exchange factor `σ`, such as the even operators
of fermions, are bounded in the norm `Σ_I ‖P_I f‖₂`, with a factor `2^{k/2}`. -/
theorem IsWeakCoupling.isWeakPerturbationIn {σ : ExchangeFactor o}
    {A : ι → Matrix (Config X) (Config X) ℂ} (h : IsWeakCoupling o ε S Δ (√2 ^ k * v) k d)
    (hA : ∀ i, IsLocal σ (S i) (A i)) (hv : ∀ i, ‖A i‖ ≤ v) :
    IsWeakPerturbationIn σ 2 ε S A Δ (√2 ^ k * v) k d where
  toIsWeakCoupling := h
  isLocal := hA
  term_le i := blockNorm_two_mulVec_le o (hA i).excited_iff (h.card_support_le i) (hv i)

namespace IsWeakPerturbationL2

/-- Operator norms bound the terms in the norm `Σ_I ‖P_I f‖₂`, with a factor `2^{k/2}`. -/
theorem isWeakPerturbationIn (h : IsWeakPerturbationL2 o ε Φ Δ v k d) :
    IsWeakPerturbationIn (.trivial o) 2 ε S Φ.term Δ (√2 ^ k * v) k d :=
  h.toIsWeakCoupling.isWeakPerturbationIn (fun i ↦ isLocal_of_mem_supportedOperators (Φ.mem i))
    h.norm_le

/-- **The dressed vacuum of a product vacuum perturbed by terms of bounded operator norm.** Let
`H = Σ_e ε_e + Σ_p V_p` with `ε_e ≥ Δ` away from the vacuum state of the site, `‖V_p‖ ≤ v` in
operator norm, supports of at most `k` sites and at most `d` terms at a site, and
`2 e (2^{k/2} v) d (k + 1) ≤ Δ`. Let `q` be a charge that is additive over disjoint excitations and
preserved by the terms. Then `H` has a simple eigenvalue `E₀` with a neutral eigenvector of
component one on the vacuum, and every other eigenvalue has real part at least `Re E₀ + δ n`,
`δ = Δ - 2 e (2^{k/2} v) d ≥ Δ k / (k + 1)`, `n` the least number of excited sites of the
configurations, other than the vacuum, of the charge of its eigenvector.

The condition and `δ` depend on `Δ`, `v`, `k` and `d` only: they are uniform in the number of sites,
in the number of terms, and in the dimensions of the sites. -/
theorem exists_isDressedVacuum {Q : Type*} [AddCommGroup Q]
    (h : IsWeakPerturbationL2 o ε Φ Δ v k d) {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hΦ : ∀ p x y, Φ.term p x y ≠ 0 → q x = q y) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) q E₀ ψ :=
  h.isWeakPerturbationIn.exists_isDressedVacuum hq (fun _ _ ↦ ExchangeFactor.isCentral_trivial _)
    hΦ

/-- **The symmetric dressing for terms of bounded operator norm**: under the conditions of
`LGT.ProductVacuum.IsWeakPerturbationL2.exists_isDressedVacuum`, uniform in the number of sites and
in their dimensions, there is a dressing of the vacuum that commutes with every product matrix
`⊗_e w_e` of a set `𝒲` that fixes the vacuum and commutes with the energies and with `Σ_p V_p`. -/
theorem exists_isSymmetricDressing (h : IsWeakPerturbationL2 o ε Φ Δ v k d)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hε : ∀ w ∈ 𝒲, ∀ e a b, w e a b ≠ 0 → ε e a = ε e b)
    (hΦ : ∀ w ∈ 𝒲, Commute (Matrix.piKronecker w) Φ.hamiltonian) :
    ∃ S E₀, IsSymmetricDressing o
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) (Matrix.piKronecker '' 𝒲) S E₀ :=
  h.isWeakPerturbationIn.exists_isSymmetricDressing 𝒲 h𝒲 hε hΦ

end IsWeakPerturbationL2

end ProductVacuum

end LGT

end
