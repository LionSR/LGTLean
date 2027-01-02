/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicSpectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Overlaps of the naive kets and the lowest eigenvector of the seventh Casimir operator

The naive ket `ket n s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` is the pairing of the bosons `a` of the leg `I` with
the bosons `b` of the leg `J`, and `T_s` the determinant of the nine bosons of species `s`. It has
`n_IJ` directed links `I → J` and `t` unpaired determinants of species `s`. The sector `sector w` is
the span of the kets with `w (false, I)` bosons `a` and `w (true, I)` bosons `b` on each leg `I`.
The kets of a sector form a chain `chainKet s t a b c d e f i`, `0 ≤ i ≤ min(d, e, f)`, in which one
step replaces a circuit of links `1 → 0 → 2 → 1` by the circuit `0 → 1 → 2 → 0`.

The overlaps of the naive kets are rational. A vector of a sector is annihilated by the seventh
Casimir operator `C_T = (T_A T_B)† T_A T_B` if and only if its overlaps with the kets of the chain
are a multiple of `1, -1, 1, …`. So the lowest eigenvector of `C_T`, which is unique up to a factor,
has rational coefficients in the naive basis, in every sector. Kadam, Naskar, Raychowdhury and
Stryker observe this in their examples (arXiv:2407.19181v2, line 1043).

The symmetry of the cubic operator (`cubicOperator`), which is tridiagonal on the chain, gives a
recurrence for the overlaps, by which those with the first ket of the chain determine all others.

## Main definitions

* `LGT.SU3Vertex.ratPoly`: the polynomials with rational coefficients.

## Main results

* `LGT.SU3Vertex.exists_rat_inner_ket`: the overlaps are rational.
* `LGT.SU3Vertex.seventhCasimir_eq_zero_iff_inner`: the kernel in terms of overlaps.
* `LGT.SU3Vertex.exists_rat_seventhCasimir_eq_zero`: **the lowest eigenvector of `C_T` has rational
  coefficients.**
* `LGT.SU3Vertex.chainUpper_mul_inner_chainKet`: the recurrence for the overlaps.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### Rational polynomials -/

/-- The subring of the polynomials with rational coefficients in the Fock space. -/
def ratPoly : Subring Fock :=
  (MvPolynomial.map (algebraMap ℚ ℂ) : MvPolynomial Mode ℚ →+* Fock).range

theorem X_mem_ratPoly (m : Mode) : (X m : Fock) ∈ ratPoly := ⟨X m, map_X _ _⟩

theorem pderiv_mem_ratPoly (m : Mode) {p : Fock} (hp : p ∈ ratPoly) : pderiv m p ∈ ratPoly := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨pderiv m q, pderiv_map.symm⟩

theorem legScale_mem_ratPoly (I : Fin 3) (n : ℕ) {p : Fock} (hp : p ∈ ratPoly) :
    legScale I n p ∈ ratPoly := by
  obtain ⟨q, rfl⟩ := hp
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | monomial α a =>
    refine ⟨monomial α ((legNumber I α + n : ℚ)⁻¹ * a), ?_⟩
    rw [map_monomial, map_monomial, legScale_monomial, smul_monomial]
    simp

theorem create_mem_ratPoly (s : Bool) (I c : Fin 3) {p : Fock} (hp : p ∈ ratPoly) :
    create s I c p ∈ ratPoly := by
  rw [create_apply]
  refine sub_mem (mul_mem (X_mem_ratPoly _) hp) (legScale_mem_ratPoly _ _ (mul_mem ?_
    (pderiv_mem_ratPoly _ hp)))
  exact sum_mem fun c _ ↦ mul_mem (X_mem_ratPoly _) (X_mem_ratPoly _)

theorem linkCreate_mem_ratPoly (I J : Fin 3) {p : Fock} (hp : p ∈ ratPoly) :
    linkCreate I J p ∈ ratPoly := by
  simp only [linkCreate, LinearMap.sum_apply, LinearMap.comp_apply]
  exact sum_mem fun c _ ↦ create_mem_ratPoly _ _ _ (create_mem_ratPoly _ _ _ hp)

theorem tripleCreate_mem_ratPoly (s : Bool) {p : Fock} (hp : p ∈ ratPoly) :
    tripleCreate s p ∈ ratPoly := by
  simp only [tripleCreate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine sum_mem fun τ _ ↦ ?_
  rw [smul_eq_C_mul, map_intCast]
  exact mul_mem (intCast_mem _ _) (create_mem_ratPoly _ _ _ (create_mem_ratPoly _ _ _
    (create_mem_ratPoly _ _ _ hp)))

theorem pow_apply_mem_ratPoly {T : Module.End ℂ Fock} (hT : ∀ p ∈ ratPoly, T p ∈ ratPoly) (m : ℕ)
    {p : Fock} (hp : p ∈ ratPoly) : (T ^ m) p ∈ ratPoly := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hT _ ih

/-- The naive kets are polynomials with rational coefficients. -/
theorem ket_mem_ratPoly (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) : ket n s t ∈ ratPoly := by
  have h := fun I J m p (hp : p ∈ ratPoly) ↦
    pow_apply_mem_ratPoly (T := linkCreate I J) (fun _ ↦ linkCreate_mem_ratPoly I J) m hp
  simp only [ket, mul_apply_eq_comp]
  exact h _ _ _ _ <| h _ _ _ _ <| h _ _ _ _ <| h _ _ _ _ <| h _ _ _ _ <| h _ _ _ _ <|
    pow_apply_mem_ratPoly (fun _ ↦ tripleCreate_mem_ratPoly s) t (one_mem _)

/-- The overlap of two polynomials with rational coefficients is rational. -/
theorem exists_rat_inner {p q : Fock} (hp : p ∈ ratPoly) (hq : q ∈ ratPoly) :
    ∃ r : ℚ, ⟪p, q⟫_ℂ = r := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  refine ⟨∑ α ∈ (map (algebraMap ℚ ℂ) p).support, p.coeff α *
    ((α.prod fun _ n ↦ (n.factorial : ℚ)) * q.coeff α), ?_⟩
  rw [inner_eq_fockPairing, fockPairing]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_map, coeff_map, fockWeight]
  simp [Finsupp.prod]

/-- **The overlaps of the naive kets are rational.** -/
theorem exists_rat_inner_ket (n n' : Fin 3 → Fin 3 → ℕ) (s s' : Bool) (t t' : ℕ) :
    ∃ r : ℚ, ⟪ket n s t, ket n' s' t'⟫_ℂ = r :=
  exists_rat_inner (ket_mem_ratPoly _ _ _) (ket_mem_ratPoly _ _ _)

/-! ### The kernel of the seventh Casimir operator -/

/-- The overlaps of a vector of the kernel of `C_T` with the kets of the chain alternate. -/
theorem inner_chainKet_of_seventhCasimir_eq_zero {v : Fock} (hv : v ∈ harmonic)
    (h : seventhCasimir v = 0) (s : Bool) (t a b c d e f : ℕ) :
    ∀ i ≤ chainLength d e f, ⟪chainKet s t a b c d e f i, v⟫_ℂ =
      (-1) ^ i * ⟪chainKet s t a b c d e f 0, v⟫_ℂ := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    simp only [chainLength, le_min_iff] at hi
    have h1 := inner_ket_add hv ((seventhCasimir_eq_zero_iff hv).mp h) (a + i) (b + i) (c + i)
      (d - (i + 1)) (e - (i + 1)) (f - (i + 1)) s t
    rw [show d - (i + 1) + 1 = d - i by omega, show e - (i + 1) + 1 = e - i by omega,
      show f - (i + 1) + 1 = f - i by omega] at h1
    have h2 := ih (by simp only [chainLength, le_min_iff]; omega)
    change ⟪chainKet s t a b c d e f (i + 1), v⟫_ℂ + ⟪chainKet s t a b c d e f i, v⟫_ℂ = 0 at h1
    rw [eq_neg_of_add_eq_zero_left h1, h2, pow_succ]
    ring

/-- A vector of a sector that is orthogonal to all kets of the chain vanishes. -/
theorem eq_zero_of_inner_chain {s : Bool} {t a b c d e f : ℕ} (h0 : a * b * c = 0) {v : Fock}
    (hv : v ∈ sector (label (quanta a b c d e f) s t))
    (h : ∀ i ≤ chainLength d e f, ⟪chainKet s t a b c d e f i, v⟫_ℂ = 0) : v = 0 := by
  have hall : ∀ x ∈ sector (label (quanta a b c d e f) s t), ⟪x, v⟫_ℂ = 0 := fun x hx ↦ by
    rw [sector_eq_span_chain s t d e f h0] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i (by omega)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.mp (hall v hv)

/-- **The kernel of `C_T` in terms of overlaps**: a vector of a sector is annihilated by `C_T` if
and only if its overlaps with the kets of the chain alternate. -/
theorem seventhCasimir_eq_zero_iff_inner {s : Bool} {t a b c d e f : ℕ} (h0 : a * b * c = 0)
    {v : Fock} (hv : v ∈ sector (label (quanta a b c d e f) s t)) :
    seventhCasimir v = 0 ↔ ∀ i ≤ chainLength d e f, ⟪chainKet s t a b c d e f i, v⟫_ℂ =
      (-1) ^ i * ⟪chainKet s t a b c d e f 0, v⟫_ℂ := by
  refine ⟨fun h ↦ inner_chainKet_of_seventhCasimir_eq_zero (sector_le_harmonic _ hv) h s t a b c d e
    f, fun h ↦ ?_⟩
  have hw : sector (label (quanta a b c d e f) s t) ≠ ⊥ := fun h' ↦ by
    have h1 := finrank_sector s t d e f h0
    rw [h', finrank_bot] at h1
    omega
  obtain ⟨u, hu, hu0, hCu⟩ := exists_seventhCasimir_eq_zero hw
  have hu' := inner_chainKet_of_seventhCasimir_eq_zero (sector_le_harmonic _ hu) hCu s t a b c d e f
  have hk : ⟪chainKet s t a b c d e f 0, u⟫_ℂ ≠ 0 := fun h' ↦
    hu0 (eq_zero_of_inner_chain h0 hu fun i hi ↦ by rw [hu' i hi, h', mul_zero])
  have hvu : v = (⟪chainKet s t a b c d e f 0, v⟫_ℂ / ⟪chainKet s t a b c d e f 0, u⟫_ℂ) • u := by
    refine sub_eq_zero.mp (eq_zero_of_inner_chain h0
      (sub_mem hv (Submodule.smul_mem _ _ hu)) fun i hi ↦ ?_)
    rw [inner_sub_right, inner_smul_right, h i hi, hu' i hi]
    field_simp
    ring
  rw [hvu, map_smul, hCu, smul_zero]

/-- Linearly independent vectors with rational overlaps have a rational combination with prescribed
rational overlaps. -/
theorem exists_rat_combination {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m : ℕ}
    {g : Fin m → V} (hg : LinearIndependent ℂ g) (hG : ∀ i j, ∃ r : ℚ, ⟪g i, g j⟫_ℂ = r)
    (y : Fin m → ℚ) : ∃ x : Fin m → ℚ, ∀ i, ⟪g i, ∑ j, (x j : ℂ) • g j⟫_ℂ = y i := by
  choose G hG using hG
  have hG' : ∀ (x : Fin m → ℚ) i, ⟪g i, ∑ j, (x j : ℂ) • g j⟫_ℂ =
      (((Matrix.of G).mulVec x i : ℚ) : ℂ) := by
    intro x i
    rw [inner_sum, Matrix.mulVec, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, hG, mul_comm]
    rfl
  have hdet : (Matrix.of G).det ≠ 0 := fun h ↦ by
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have h1 : ∑ j, (x j : ℂ) • g j = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, hG', hx]
      simp
    have h2 := Fintype.linearIndependent_iff.mp hg _ h1
    exact hx0 (funext fun i ↦ by exact_mod_cast h2 i)
  refine ⟨(Matrix.of G)⁻¹.mulVec y, fun i ↦ ?_⟩
  rw [hG', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- **The lowest eigenvector of the seventh Casimir operator has rational coefficients in the naive
basis**, in every sector. Its overlaps with the kets of the chain are `1, -1, 1, …`. -/
theorem exists_rat_seventhCasimir_eq_zero (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) : ∃ x : Fin (chainLength d e f + 1) → ℚ,
      seventhCasimir (∑ i, (x i : ℂ) • chainKet s t a b c d e f i) = 0 ∧
      ∀ i ≤ chainLength d e f, ⟪chainKet s t a b c d e f i,
        ∑ i, (x i : ℂ) • chainKet s t a b c d e f i⟫_ℂ = (-1) ^ i := by
  obtain ⟨x, hx⟩ := exists_rat_combination (linearIndependent_chainKet s t a b c d e f)
    (fun _ _ ↦ exists_rat_inner_ket _ _ _ _ _ _) (fun i ↦ (-1) ^ i.val)
  have hv : ∑ i, (x i : ℂ) • chainKet s t a b c d e f i ∈
      sector (label (quanta a b c d e f) s t) := sum_mem fun i _ ↦ Submodule.smul_mem _ _
    (chainKet_mem_sector s t a b c d e f (Nat.le_of_lt_succ i.isLt))
  have hov : ∀ i ≤ chainLength d e f, ⟪chainKet s t a b c d e f i,
      ∑ j, (x j : ℂ) • chainKet s t a b c d e f j⟫_ℂ = (-1) ^ i :=
    fun i hi ↦ (hx ⟨i, Nat.lt_succ_of_le hi⟩).trans (by push_cast; rfl)
  refine ⟨x, (seventhCasimir_eq_zero_iff_inner h0 hv).mpr fun i hi ↦ ?_, hov⟩
  rw [hov i hi, hov 0 (Nat.zero_le _), pow_zero, mul_one]

/-! ### The recurrence for the overlaps -/

/-- **The recurrence for the overlaps of the kets of a chain.** With `x i j = ⟪ket_i, ket_j⟫` it
expresses `x (i+2) (j+1)` by the overlaps of the kets `i` and `i + 1` with the kets `j`, `j + 1`,
`j + 2`, so the overlaps with the first ket of the chain determine all others. -/
theorem chainUpper_mul_inner_chainKet (s : Bool) (t a b c d e f : ℕ) {i j : ℕ}
    (hi : i + 1 ≤ chainLength d e f) (hj : j + 1 ≤ chainLength d e f) :
    chainUpper d e f (i + 1) *
        ⟪chainKet s t a b c d e f (i + 2), chainKet s t a b c d e f (j + 1)⟫_ℂ =
      chainLower a b c (i + 1) * ⟪chainKet s t a b c d e f i, chainKet s t a b c d e f (j + 1)⟫_ℂ +
      (chainDiagonal t a b c d e f (j + 1) - chainDiagonal t a b c d e f (i + 1)) *
        ⟪chainKet s t a b c d e f (i + 1), chainKet s t a b c d e f (j + 1)⟫_ℂ -
      chainLower a b c (j + 1) * ⟪chainKet s t a b c d e f (i + 1), chainKet s t a b c d e f j⟫_ℂ +
      chainUpper d e f (j + 1) *
        ⟪chainKet s t a b c d e f (i + 1), chainKet s t a b c d e f (j + 2)⟫_ℂ := by
  have h := inner_cubicOperator (chainKet_mem_harmonic s t a b c d e f (i + 1))
    (chainKet_mem_harmonic s t a b c d e f (j + 1))
  rw [cubicOperator_chainKet_succ s t a b c d e f hi,
    cubicOperator_chainKet_succ s t a b c d e f hj] at h
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, inner_smul_left,
    inner_smul_right] at h
  have h1 : (starRingEnd ℂ) (chainUpper d e f (i + 1)) = chainUpper d e f (i + 1) := by
    simp [chainUpper, Complex.conj_ofNat]
  have h2 : (starRingEnd ℂ) (chainLower a b c (i + 1)) = chainLower a b c (i + 1) := by
    simp [chainLower, Complex.conj_ofNat]
  have h3 : (starRingEnd ℂ) (chainDiagonal t a b c d e f (i + 1)) =
      chainDiagonal t a b c d e f (i + 1) := by
    simp [chainDiagonal, diagonalCoefficient, Complex.conj_ofNat]
  rw [h1, h2, h3] at h
  linear_combination h

end SU3Vertex

end LGT
