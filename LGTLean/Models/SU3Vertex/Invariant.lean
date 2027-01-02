/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Harmonic

/-!
# Polynomials in the pairings at a trivalent `SU(3)` vertex

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. For a species `s` let `N_IJ = ∑_c X (s, I, c) X (!s, J, c)` be the pairings of
the legs of species `s` with the legs of the other species (`pair s I J`), and let `T_s` be the
determinant of the nine variables of species `s` (`triple s`).

For `k : ℕ` the space `pairFunctions s k` consists of the polynomials `T_s ^ k * F(N)` with `F` a
polynomial in nine variables. These are the `SU(3)`-invariant polynomials that occur in the naive
kets with `k` unpaired determinants. This file proves that the following operators act on them:

* the trace operators `a(I)·b(I)` map `pairFunctions s k` to itself;
* the operators `∑_c X (s, J, c) ∂_{(s, I, c)}` (`replaceLeg s J I`), which replace the leg `I` by
  the leg `J`, do so as well;
* the determinant of the derivatives of the other species (`tripleDeriv (!s)`) maps
  `pairFunctions s k` to `pairFunctions s (k + 1)`.

For the last point, three derivatives in the variables of the other species give a sum of products
of three variables of species `s`, and the antisymmetric sum over the colours turns each product
into a multiple of `T_s`.

## Main definitions

* `LGT.SU3Vertex.replaceLeg`: the derivation that replaces one leg by another.
* `LGT.SU3Vertex.pairFunctions`: the polynomials `T_s ^ k * F(N)`.

## Main results

* `LGT.SU3Vertex.tripleDeriv_mem_pairFunctions`, `LGT.SU3Vertex.trace_mem_pairFunctions`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### Determinants -/

/-- The determinant `T_s` written out as a sum of six monomials. -/
theorem triple_eq (s : Bool) :
    triple s = X (s, 0, 0) * X (s, 1, 1) * X (s, 2, 2) - X (s, 0, 0) * X (s, 1, 2) * X (s, 2, 1)
      - X (s, 0, 1) * X (s, 1, 0) * X (s, 2, 2) + X (s, 0, 1) * X (s, 1, 2) * X (s, 2, 0)
      + X (s, 0, 2) * X (s, 1, 0) * X (s, 2, 1) - X (s, 0, 2) * X (s, 1, 1) * X (s, 2, 0) := by
  have h := Matrix.det_fin_three (Matrix.of fun I c : Fin 3 ↦ (X (s, I, c) : Fock))
  rw [← Matrix.det_transpose, Matrix.det_apply'] at h
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.prod_univ_three] at h
  rw [← h, triple]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [smul_eq_C_mul, map_intCast, mul_assoc (X (s, 0, τ 0))]

/-- The antisymmetrised product `∑_τ sgn τ x_{I τ0} x_{J τ1} x_{K τ2}` of any three rows `I, J, K`
of the matrix of variables of species `s` is a scalar multiple of the determinant `T_s`. -/
theorem exists_sum_sign_eq (s : Bool) (I J K : Fin 3) : ∃ a : ℂ,
    ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
      (X (s, I, τ 0) * (X (s, J, τ 1) * X (s, K, τ 2)) : Fock) = a • triple s := by
  let f : Fin 3 → Fin 3 := ![I, J, K]
  let M : Matrix (Fin 3) (Fin 3) Fock := Matrix.of fun I c ↦ X (s, I, c)
  have h : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
      (X (s, I, τ 0) * (X (s, J, τ 1) * X (s, K, τ 2)) : Fock) = (M.submatrix f id).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fin.prod_univ_three, smul_eq_C_mul, map_intCast, mul_assoc (Matrix.transpose _ _ _)]
    rfl
  have h1 : triple s = M.det := by
    rw [triple_eq, Matrix.det_fin_three]
    rfl
  rw [h, h1]
  by_cases hf : Function.Injective f
  · let e : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    refine ⟨((Equiv.Perm.sign e : ℤ) : ℂ), ?_⟩
    have := Matrix.det_permute e M
    rw [smul_eq_C_mul, map_intCast, ← this]
    rfl
  · rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact Matrix.det_zero_of_row_eq hne (by ext c; simp [hij])

/-! ### Derivatives of the pairings -/

theorem pderiv_not_pair (s : Bool) (I J K c : Fin 3) :
    pderiv (!s, K, c) (pair s I J) = if J = K then X (s, I, c) else 0 := by
  rw [pair, map_sum]
  by_cases h : J = K
  · subst h
    cases s <;> simp [-pderiv_X, pderiv_X_eq, Prod.ext_iff]
  · cases s <;> simp [Prod.ext_iff, h]

theorem pderiv_pair (s : Bool) (I J K c : Fin 3) :
    pderiv (s, K, c) (pair s I J) = if I = K then X (!s, J, c) else 0 := by
  rw [pair_comm, pair, map_sum]
  by_cases h : I = K
  · subst h
    cases s <;> simp [-pderiv_X, pderiv_X_eq, Prod.ext_iff]
  · cases s <;> simp [Prod.ext_iff, h]

/-- The determinant `T_s` does not depend on the variables of the other species. -/
theorem pderiv_not_triple (s : Bool) (K c : Fin 3) : pderiv (!s, K, c) (triple s) = 0 := by
  rw [triple_eq]
  cases s <;> simp [Prod.ext_iff]

/-- The derivation `∑_c x_{Jc} ∂_{Ic}` in the variables `x_{Ic} = X (s, I, c)` of species `s`, which
replaces the leg `I` by the leg `J`. -/
def replaceLeg (s : Bool) (J I : Fin 3) : Derivation ℂ Fock Fock :=
  ∑ c, (X (s, J, c) : Fock) • pderiv (s, I, c)

theorem replaceLeg_apply (s : Bool) (J I : Fin 3) (p : Fock) :
    replaceLeg s J I p = ∑ c, X (s, J, c) * pderiv (s, I, c) p := by
  rw [replaceLeg, Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

/-- Replacing a row of the determinant `T_s` by another row gives zero, and replacing it by itself
gives `T_s`. -/
theorem replaceLeg_triple (s : Bool) (J I : Fin 3) :
    replaceLeg s J I (triple s) = if I = J then triple s else 0 := by
  rw [replaceLeg_apply, triple_eq, Fin.sum_univ_three]
  fin_cases I <;> fin_cases J <;>
    simp [Prod.ext_iff] <;> ring

theorem replaceLeg_pair (s : Bool) (J I K L : Fin 3) :
    replaceLeg s J I (pair s K L) = if K = I then pair s J L else 0 := by
  rw [replaceLeg_apply]
  simp only [pderiv_pair]
  split_ifs
  · rfl
  · simp

/-! ### Functions of the pairings -/

/-- The value `F(N)` of a polynomial `F` in nine variables at the pairings `N_IJ = pair s I J`. -/
def pairEval (s : Bool) : MvPolynomial (Fin 3 × Fin 3) ℂ →ₐ[ℂ] Fock :=
  aeval fun IJ ↦ pair s IJ.1 IJ.2

/-- The chain rule `D (F(N)) = ∑_{I,J} (∂_{IJ} F)(N) * D N_IJ` for a derivation `D` of the Fock
space. -/
theorem derivation_pairEval (s : Bool) (D : Derivation ℂ Fock Fock)
    (F : MvPolynomial (Fin 3 × Fin 3) ℂ) :
    D (pairEval s F) = ∑ I, ∑ J, pairEval s (pderiv (I, J) F) * D (pair s I J) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pairEval]
  | add F G hF hG => simp only [map_add, hF, hG, add_mul, Finset.sum_add_distrib]
  | mul_X F i hF =>
    obtain ⟨K, L⟩ := i
    have hX : pairEval s (X (K, L)) = pair s K L := by simp [pairEval]
    have hd : ∀ I J, pairEval s (pderiv (I, J) (F * X (K, L))) =
        pairEval s F * (if K = I then if L = J then 1 else 0 else 0) +
          pair s K L * pairEval s (pderiv (I, J) F) := fun I J ↦ by
      classical
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, pderiv_X,
        Pi.single_apply]
      by_cases h1 : K = I <;> by_cases h2 : L = J <;> simp [h1, h2]
    rw [map_mul, Derivation.leibniz, hX, hF]
    simp only [hd, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, smul_eq_mul]
    simp

/-- **The polynomials `T_s ^ k * F(N)`**, with `F` a polynomial in the nine pairings `N_IJ`. -/
def pairFunctions (s : Bool) (k : ℕ) : Submodule ℂ Fock :=
  LinearMap.range (LinearMap.mulLeft ℂ (triple s ^ k) ∘ₗ (pairEval s).toLinearMap)

theorem mem_pairFunctions {s : Bool} {k : ℕ} {p : Fock} :
    p ∈ pairFunctions s k ↔ ∃ F, triple s ^ k * pairEval s F = p := by
  simp [pairFunctions]

/-- A derivative of `T_s ^ k * F(N)` in a variable `(J, c)` of the other species is
`∑_I x_{Ic} T_s ^ k * (∂_{IJ} F)(N)`. -/
theorem pderiv_not_pairFunction (s : Bool) (k : ℕ) (J c : Fin 3)
    (F : MvPolynomial (Fin 3 × Fin 3) ℂ) :
    pderiv (!s, J, c) (triple s ^ k * pairEval s F) =
      ∑ I, X (s, I, c) * (triple s ^ k * pairEval s (pderiv (I, J) F)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_not_triple, smul_zero, smul_zero,
    smul_zero, add_zero, derivation_pairEval, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [pderiv_not_pair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem pderiv_not_X (s : Bool) (J c K d : Fin 3) (p : Fock) :
    pderiv (!s, J, c) (X (s, K, d) * p) = X (s, K, d) * pderiv (!s, J, c) p := by
  rw [Derivation.leibniz, pderiv_X_eq]
  cases s <;> simp

theorem pderiv_three_pairFunction (s : Bool) (k : ℕ) (c₀ c₁ c₂ : Fin 3)
    (F : MvPolynomial (Fin 3 × Fin 3) ℂ) :
    pderiv (!s, 0, c₀) (pderiv (!s, 1, c₁) (pderiv (!s, 2, c₂) (triple s ^ k * pairEval s F))) =
      ∑ K, ∑ J, ∑ I, (X (s, I, c₀) * (X (s, J, c₁) * X (s, K, c₂))) *
        (triple s ^ k * pairEval s (pderiv (I, 0) (pderiv (J, 1) (pderiv (K, 2) F)))) := by
  simp only [pderiv_not_pairFunction, map_sum, pderiv_not_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun J _ ↦
    Finset.sum_congr rfl fun I _ ↦ ?_
  generalize triple s ^ k * pairEval s (pderiv (I, 0) (pderiv (J, 1) (pderiv (K, 2) F))) = Y
  ring

/-- The determinant of the derivatives of the other species maps `T_s ^ k * F(N)` to a polynomial of
the form `T_s ^ (k + 1) * G(N)`. -/
theorem tripleDeriv_mem_pairFunctions {s : Bool} {k : ℕ} {p : Fock} (hp : p ∈ pairFunctions s k) :
    tripleDeriv (!s) p ∈ pairFunctions s (k + 1) := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  have h : tripleDeriv (!s) (triple s ^ k * pairEval s F) =
      ∑ K, ∑ J, ∑ I, (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
        (X (s, I, τ 0) * (X (s, J, τ 1) * X (s, K, τ 2)) : Fock)) *
        (triple s ^ k * pairEval s (pderiv (I, 0) (pderiv (J, 1) (pderiv (K, 2) F)))) := by
    simp only [tripleDeriv, pderiv_three_pairFunction]
    generalize hY : (fun I J K ↦
      triple s ^ k * pairEval s (pderiv (I, 0) (pderiv (J, 1) (pderiv (K, 2) F)))) = Y
    simp only [funext_iff] at hY
    simp only [hY, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h]
  refine sum_mem fun K _ ↦ sum_mem fun J _ ↦ sum_mem fun I _ ↦ ?_
  obtain ⟨a, ha⟩ := exists_sum_sign_eq s I J K
  rw [ha, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (mem_pairFunctions.mpr ⟨_, by rw [pow_succ', mul_assoc]⟩)

theorem trace_eq_sum (s : Bool) (I : Fin 3) (p : Fock) :
    trace I p = ∑ c, pderiv (s, I, c) (pderiv (!s, I, c) p) := by
  rw [trace_apply]
  cases s
  · rfl
  · exact Finset.sum_congr rfl fun c _ ↦ pderiv_comm _ _ _

/-- The operators that replace one leg of species `s` by another preserve the space of the
polynomials `T_s ^ k * F(N)`. -/
theorem replaceLeg_mem_pairFunctions {s : Bool} {k : ℕ} (J I : Fin 3) {p : Fock}
    (hp : p ∈ pairFunctions s k) : replaceLeg s J I p ∈ pairFunctions s k := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  rw [Derivation.leibniz, Derivation.leibniz_pow, replaceLeg_triple, derivation_pairEval]
  refine add_mem ?_ ?_
  · refine mem_pairFunctions.mpr ⟨∑ K, ∑ L, pderiv (K, L) F * if K = I then X (J, L) else 0, ?_⟩
    rw [smul_eq_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [replaceLeg_pair, map_mul]
    split_ifs <;> simp [pairEval]
  · by_cases h : I = J
    · refine mem_pairFunctions.mpr ⟨(k : ℂ) • F, ?_⟩
      rw [ite_eq_left h, map_smul]
      rcases k with _ | k
      · simp
      · simp only [smul_eq_mul, nsmul_eq_mul, smul_eq_C_mul, Nat.add_sub_cancel, map_natCast]
        ring
    · rw [ite_eq_right h, smul_zero, smul_zero, smul_zero]
      exact zero_mem _

/-- The trace operators `a(I)·b(I)` preserve the space of the polynomials `T_s ^ k * F(N)`. -/
theorem trace_mem_pairFunctions {s : Bool} {k : ℕ} (I : Fin 3) {p : Fock}
    (hp : p ∈ pairFunctions s k) : trace I p ∈ pairFunctions s k := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  have hm : ∀ G, triple s ^ k * pairEval s G ∈ pairFunctions s k := fun G ↦
    mem_pairFunctions.mpr ⟨G, rfl⟩
  have h : trace I (triple s ^ k * pairEval s F) =
      ∑ J, ((if J = I then (3 : ℂ) else 0) • (triple s ^ k * pairEval s (pderiv (J, I) F)) +
        replaceLeg s J I (triple s ^ k * pairEval s (pderiv (J, I) F))) := by
    rw [trace_eq_sum s]
    simp only [pderiv_not_pairFunction, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    generalize triple s ^ k * pairEval s (pderiv (J, I) F) = Y
    simp only [Derivation.leibniz, pderiv_X_eq, replaceLeg_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    by_cases hJ : J = I
    · subst hJ
      have h3 : (C 3 : Fock) = 3 := map_ofNat C 3
      simp [smul_eq_C_mul, mul_comm, h3]
    · simp [hJ, Ne.symm hJ, Prod.ext_iff]
  rw [h]
  exact sum_mem fun J _ ↦ add_mem (Submodule.smul_mem _ _ (hm _))
    (replaceLeg_mem_pairFunctions J I (hm _))

theorem pair_mul_mem_pairFunctions {s : Bool} {k : ℕ} (I : Fin 3) {p : Fock}
    (hp : p ∈ pairFunctions s k) : pair false I I * p ∈ pairFunctions s k := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  refine mem_pairFunctions.mpr ⟨X (I, I) * F, ?_⟩
  have : pairEval s (X (I, I)) = pair false I I := by
    cases s
    · simp [pairEval]
    · simp [pairEval, pair_comm true]
  rw [map_mul, this]
  ring

end SU3Vertex

end LGT
