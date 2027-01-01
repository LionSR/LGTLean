/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionOneBody

/-!
# Closed walks of four hops in a plane

Let `W` be a finite abelian group, `𝒞` a commutative algebra and `c` a finite set of components. A
displacement `v` and matrices `A_x` over `𝒞` give the hop
```
(covShift v A)_{(x, a), (y, b)} = (A_x)_{ab} δ_{y, x + v},
covShift v A · covShift w B = covShift (v + w) (x ↦ A_x B_{x + v}).
```
Take two directions `e`, `e'`, invertible matrices `U_x`, `U'_x` for the hops along them, and
```
K = ε (S + S⁻¹ + S' + S'⁻¹),    S = covShift e U,   S' = covShift e' U'.
```
Let `s` be the set of the points at which two parities have given values, the first changed by `e`
and not by `e'`, the second by `e'` and not by `e`: a quarter of the points. Then, if no nontrivial
combination `m e + n e'` with `|m| + |n| ≤ 4` vanishes, the matrix of the orders two to four has the
trace
```
- (4 ε² / λ - 12 ε⁴ / λ³) |c| |s| - (ε⁴ / λ³) Σ_{x ∈ W} (Tr W_x + Tr W_x⁻¹),
W_x = U_x U'_{x + e} U_{x + e'}⁻¹ U'_x⁻¹
```
(`ManyBody.trace_hopFourth_planeHop`). Every plaquette of the planes spanned by `e` and `e'` occurs
once with each orientation, although the walks start in `s` only: each plaquette has one corner in
`s`. The third order vanishes.

This file mentions no gauge theory and belongs in QICLean. The statement is ours.

## Main definitions

* `ManyBody.covShift v A` — the hop by `v` with the matrices `A_x`.
* `ManyBody.planeHop` — the matrix `K` for `ε = 1`.
* `ManyBody.squareLoop` — the product `W_x` around a plaquette.

## Main results

* `ManyBody.covShift_mul`, `ManyBody.trace_covShift` — products and traces.
* `ManyBody.trace_hopFourth_planeHop` — the trace of the fourth order.
-/

open Finset

namespace ManyBody

/-! ### The words of two hops -/

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The words of `H + H'` between the states of `p`, where `H` exchanges `p` with `p₁` and `p₂` with
`p₃`, and `H'` exchanges `p` with `p₂` and `p₁` with `p₃`. -/
private theorem hopFourth_eq {H H' p p₁ p₂ p₃ : R} (h1 : p * H = H * p₁) (h2 : p₁ * H = H * p)
    (h3 : p₂ * H = H * p₃) (h4 : p₃ * H = H * p₂) (h1' : p * H' = H' * p₂) (h2' : p₂ * H' = H' * p)
    (h3' : p₁ * H' = H' * p₃) (h4' : p₃ * H' = H' * p₁) (hp : p * p = p) (h5 : p₁ * p = 0)
    (h6 : p₂ * p = 0) (h7 : p₃ * p = 0) (lam : ℝ) (ε : ℂ) :
    hopFourth lam p (ε • (H + H')) = -((lam : ℂ)⁻¹ * ε ^ 2) • (H * H * p + H' * H' * p) +
      ((lam : ℂ)⁻¹ ^ 3 * ε ^ 4) • (H * H * H * H * p + H' * H' * H' * H' * p +
        H * H * H' * H' * p + H' * H' * H * H * p - H * H' * H * H' * p - H' * H * H' * H * p -
        H * H' * H' * H * p - H' * H * H * H' * p) := by
  have e1 : ∀ X, X * p * H = X * H * p₁ := fun X ↦ by rw [mul_assoc, h1, mul_assoc]
  have e2 : ∀ X, X * p₁ * H = X * H * p := fun X ↦ by rw [mul_assoc, h2, mul_assoc]
  have e3 : ∀ X, X * p₂ * H = X * H * p₃ := fun X ↦ by rw [mul_assoc, h3, mul_assoc]
  have e4 : ∀ X, X * p₃ * H = X * H * p₂ := fun X ↦ by rw [mul_assoc, h4, mul_assoc]
  have e1' : ∀ X, X * p * H' = X * H' * p₂ := fun X ↦ by rw [mul_assoc, h1', mul_assoc]
  have e2' : ∀ X, X * p₂ * H' = X * H' * p := fun X ↦ by rw [mul_assoc, h2', mul_assoc]
  have e3' : ∀ X, X * p₁ * H' = X * H' * p₃ := fun X ↦ by rw [mul_assoc, h3', mul_assoc]
  have e4' : ∀ X, X * p₃ * H' = X * H' * p₁ := fun X ↦ by rw [mul_assoc, h4', mul_assoc]
  have hp' : ∀ X, X * p * p = X * p := fun X ↦ by rw [mul_assoc, hp]
  have h5' : ∀ X, X * p₁ * p = 0 := fun X ↦ by rw [mul_assoc, h5, mul_zero]
  have h6' : ∀ X, X * p₂ * p = 0 := fun X ↦ by rw [mul_assoc, h6, mul_zero]
  have h7' : ∀ X, X * p₃ * p = 0 := fun X ↦ by rw [mul_assoc, h7, mul_zero]
  simp only [hopFourth, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, h1', e1,
    e2, e3, e4, e1', e2', e3', e4', hp', h5', h6', h7', add_zero, zero_add, smul_smul]
  module

/-- The displacement of a word of hops along two directions and back, in units of the two. -/
private def disp : List (Fin 4) → ℤ × ℤ
  | [] => 0
  | i :: l => (![(1, 0), (-1, 0), (0, 1), (0, -1)] : Fin 4 → ℤ × ℤ) i + disp l

/-- The orders two to four for the hops `ℓ₀`, `ℓ₁ = ℓ₀⁻¹`, `ℓ₂`, `ℓ₃ = ℓ₂⁻¹` under a trace that
vanishes on the words that are not closed. -/
private theorem trace_hopFourth_letters {M : Type*} [AddCommGroup M] [Module ℂ M] (t : R →ₗ[ℂ] M)
    (ht : ∀ x y, t (x * y) = t (y * x)) {ℓ : Fin 4 → R} (h01 : ℓ 0 * ℓ 1 = 1) (h10 : ℓ 1 * ℓ 0 = 1)
    (h23 : ℓ 2 * ℓ 3 = 1) (h32 : ℓ 3 * ℓ 2 = 1) {p p₁ p₂ p₃ : R} (a0 : p * ℓ 0 = ℓ 0 * p₁)
    (a1 : p * ℓ 1 = ℓ 1 * p₁) (b0 : p₁ * ℓ 0 = ℓ 0 * p) (b1 : p₁ * ℓ 1 = ℓ 1 * p)
    (c0 : p₂ * ℓ 0 = ℓ 0 * p₃) (c1 : p₂ * ℓ 1 = ℓ 1 * p₃) (d0 : p₃ * ℓ 0 = ℓ 0 * p₂)
    (d1 : p₃ * ℓ 1 = ℓ 1 * p₂) (a2 : p * ℓ 2 = ℓ 2 * p₂) (a3 : p * ℓ 3 = ℓ 3 * p₂)
    (b2 : p₂ * ℓ 2 = ℓ 2 * p) (b3 : p₂ * ℓ 3 = ℓ 3 * p) (c2 : p₁ * ℓ 2 = ℓ 2 * p₃)
    (c3 : p₁ * ℓ 3 = ℓ 3 * p₃) (d2 : p₃ * ℓ 2 = ℓ 2 * p₁) (d3 : p₃ * ℓ 3 = ℓ 3 * p₁)
    (hpp : p * p = p) (hp1 : p₁ * p = 0) (hp2 : p₂ * p = 0) (hp3 : p₃ * p = 0)
    (hsum : p + p₁ + p₂ + p₃ = 1)
    (w4 : ∀ i j k l, disp [i, j, k, l] ≠ 0 → t (ℓ i * ℓ j * ℓ k * ℓ l * p) = 0)
    (w2 : ∀ i j, disp [i, j] ≠ 0 → t (ℓ i * ℓ j * p) = 0) (lam : ℝ) (ε : ℂ) :
    t (hopFourth lam p (ε • ((ℓ 0 + ℓ 1) + (ℓ 2 + ℓ 3)))) =
      -(4 * (lam : ℂ)⁻¹ * ε ^ 2 - 12 * (lam : ℂ)⁻¹ ^ 3 * ε ^ 4) • t p -
        ((lam : ℂ)⁻¹ ^ 3 * ε ^ 4) • (t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3) + t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1)) := by
  have loops : t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3) + t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1) =
      (t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3 * p) + t (ℓ 0 * ℓ 3 * ℓ 1 * ℓ 2 * p) +
        t (ℓ 1 * ℓ 2 * ℓ 0 * ℓ 3 * p) + t (ℓ 1 * ℓ 3 * ℓ 0 * ℓ 2 * p)) +
      (t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1 * p) + t (ℓ 3 * ℓ 0 * ℓ 2 * ℓ 1 * p) +
        t (ℓ 2 * ℓ 1 * ℓ 3 * ℓ 0 * p) + t (ℓ 3 * ℓ 1 * ℓ 2 * ℓ 0 * p)) := by
    have e1 : t (ℓ 0 * ℓ 3 * ℓ 1 * ℓ 2 * p) = t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1 * p₂) := by
      rw [mul_assoc _ (ℓ 2), ← b2, ← mul_assoc, ht]
      simp only [mul_assoc]
    have e2 : t (ℓ 1 * ℓ 2 * ℓ 0 * ℓ 3 * p) = t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1 * p₁) := by
      rw [mul_assoc (_ * _) (ℓ 1), ← a1, ← mul_assoc, ht (_ * _) (ℓ 1)]
      simp only [mul_assoc]
    have e3 : t (ℓ 1 * ℓ 3 * ℓ 0 * ℓ 2 * p) = t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3 * p₃) := by
      rw [mul_assoc (_ * _) (ℓ 3), ← c3, ← mul_assoc, mul_assoc (_ * _) (ℓ 1), ← a1, ← mul_assoc,
        mul_assoc (_ * _) (ℓ 1), ht (_ * _) (ℓ 1 * _)]
      simp only [mul_assoc]
    have e4 : t (ℓ 3 * ℓ 0 * ℓ 2 * ℓ 1 * p) = t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3 * p₂) := by
      rw [mul_assoc (_ * _) (ℓ 3), ← a3, ← mul_assoc, ht (_ * _) (ℓ 3)]
      simp only [mul_assoc]
    have e5 : t (ℓ 2 * ℓ 1 * ℓ 3 * ℓ 0 * p) = t (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3 * p₁) := by
      rw [mul_assoc _ (ℓ 0), ← b0, ← mul_assoc, ht]
      simp only [mul_assoc]
    have e6 : t (ℓ 3 * ℓ 1 * ℓ 2 * ℓ 0 * p) = t (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1 * p₃) := by
      rw [mul_assoc (_ * _) (ℓ 1), ← c1, ← mul_assoc, mul_assoc (_ * _) (ℓ 3), ← a3, ← mul_assoc,
        mul_assoc (_ * _) (ℓ 3), ht (_ * _) (ℓ 3 * _)]
      simp only [mul_assoc]
    rw [e1, e2, e3, e4, e5, e6]
    conv_lhs => rw [← mul_one (ℓ 0 * ℓ 2 * ℓ 1 * ℓ 3), ← mul_one (ℓ 2 * ℓ 0 * ℓ 3 * ℓ 1), ← hsum]
    simp only [mul_add, map_add]
    abel
  rw [hopFourth_eq (by rw [mul_add, add_mul, a0, a1]) (by rw [mul_add, add_mul, b0, b1])
    (by rw [mul_add, add_mul, c0, c1]) (by rw [mul_add, add_mul, d0, d1])
    (by rw [mul_add, add_mul, a2, a3]) (by rw [mul_add, add_mul, b2, b3])
    (by rw [mul_add, add_mul, c2, c3]) (by rw [mul_add, add_mul, d2, d3]) hpp hp1 hp2 hp3, loops]
  have k01 : ∀ X, X * ℓ 0 * ℓ 1 = X := fun X ↦ by rw [mul_assoc, h01, mul_one]
  have k10 : ∀ X, X * ℓ 1 * ℓ 0 = X := fun X ↦ by rw [mul_assoc, h10, mul_one]
  have k23 : ∀ X, X * ℓ 2 * ℓ 3 = X := fun X ↦ by rw [mul_assoc, h23, mul_one]
  have k32 : ∀ X, X * ℓ 3 * ℓ 2 = X := fun X ↦ by rw [mul_assoc, h32, mul_one]
  simp only [mul_add, add_mul, map_add, map_sub, map_smul]
  simp (disch := decide) only [w4, w2]
  simp only [h01, h10, h23, h32, k01, k10, k23, k32, one_mul]
  module

end Ring

/-! ### Hops by a displacement -/

variable {𝒞 W c : Type*} [CommRing 𝒞] [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype c]
  [DecidableEq c]

omit [Fintype W] [Fintype c] [DecidableEq c] in
/-- **The hop by `v` with the matrices `A_x`**: the entry at `(x, a)`, `(y, b)` is `(A_x)_{ab}` for
`y = x + v` and zero otherwise. -/
def covShift (v : W) (A : W → Matrix c c 𝒞) : Matrix (W × c) (W × c) 𝒞 :=
  Matrix.of fun i j ↦ if j.1 = i.1 + v then A i.1 i.2 j.2 else 0

omit [Fintype W] [Fintype c] [DecidableEq c] in
theorem covShift_apply (v : W) (A : W → Matrix c c 𝒞) (i j : W × c) :
    covShift v A i j = if j.1 = i.1 + v then A i.1 i.2 j.2 else 0 := rfl

omit [DecidableEq c] in
theorem covShift_mul (v w : W) (A B : W → Matrix c c 𝒞) :
    covShift v A * covShift w B = covShift (v + w) fun x ↦ A x * B (x + v) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.mul_apply, covShift_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (x + v) fun z hz ↦ by simp [hz], add_assoc]
  by_cases h : y = x + (v + w) <;> simp [h]

omit [Fintype W] [Fintype c] in
theorem covShift_zero_one : covShift (0 : W) (fun _ ↦ (1 : Matrix c c 𝒞)) = 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [covShift_apply, add_zero, Matrix.one_apply, Prod.mk.injEq, eq_comm (a := y)]
  split_ifs <;> simp_all

omit [DecidableEq c] in
/-- **The trace of a hop** vanishes unless the displacement is zero. -/
theorem trace_covShift (v : W) (A : W → Matrix c c 𝒞) :
    (covShift v A).trace = if v = 0 then ∑ x, (A x).trace else 0 := by
  simp only [Matrix.trace, Matrix.diag, covShift_apply, Fintype.sum_prod_type, left_eq_add]
  split_ifs <;> simp

omit [Fintype W] [Fintype c] in
/-- The projection onto the points of `s` as a hop by zero. -/
theorem setProj_product_eq [Fintype c] (s : Finset W) :
    setProj 𝒞 (s ×ˢ (univ : Finset c)) =
      covShift 0 fun x ↦ (if x ∈ s then 1 else 0 : 𝒞) • (1 : Matrix c c 𝒞) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [setProj, covShift_apply, add_zero, Matrix.diagonal_apply, Prod.mk.injEq, mem_product,
    mem_univ, and_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := y)]
  split_ifs <;> simp_all

omit [DecidableEq c] [Fintype c] in
/-- **A quarter of the points**: if `e` exchanges `E` with its complement and preserves `E'`, and
`e'` exchanges `E'` with its complement, then `4 |E ∩ E'| = |W|`. -/
theorem four_mul_card_inter {e e' : W} {E E' : Finset W} (h1 : ∀ x, x + e ∈ E ↔ x ∉ E)
    (h3 : ∀ x, x + e ∈ E' ↔ x ∈ E') (h4 : ∀ x, x + e' ∈ E' ↔ x ∉ E') :
    4 * #(E ∩ E') = Fintype.card W := by
  have a1 : #(E' ∩ E) = #(E' \ E) := card_bij' (fun x _ ↦ x + e) (fun x _ ↦ x - e)
    (fun x hx ↦ by simp_all) (fun x hx ↦ by
      have h5 := h1 (x - e)
      have h6 := h3 (x - e)
      rw [sub_add_cancel] at h5 h6
      simp only [mem_sdiff, mem_inter] at hx ⊢
      tauto) (by simp) (by simp)
  have a2 : #E' = #E'ᶜ := card_bij' (fun x _ ↦ x + e') (fun x _ ↦ x - e')
    (fun x hx ↦ by simp_all) (fun x hx ↦ by
      have h5 := h4 (x - e')
      rw [sub_add_cancel] at h5
      simp only [mem_compl] at hx
      tauto) (by simp) (by simp)
  have a3 := card_inter_add_card_sdiff E' E
  have a4 := card_add_card_compl E'
  rw [inter_comm]
  omega

/-! ### The words of the hops along two directions -/

variable (e e' : W) (U V U' V' : W → Matrix c c 𝒞)

omit [DecidableEq c] [Fintype W] [Fintype c] in
/-- **The hops along two directions and back**, `S + S⁻¹ + S' + S'⁻¹`, with the matrices `U_x`,
`U'_x` on the links and their inverses `V_x`, `V'_x`. -/
def planeHop : Matrix (W × c) (W × c) 𝒞 :=
  covShift e U + covShift (-e) (fun x ↦ V (x - e)) +
    (covShift e' U' + covShift (-e') fun x ↦ V' (x - e'))

omit [DecidableEq W] [Fintype W] [DecidableEq c] in
/-- **The product around a plaquette**, `U_x U'_{x + e} U_{x + e'}⁻¹ U'_x⁻¹`. -/
def squareLoop (x : W) : Matrix c c 𝒞 := U x * U' (x + e) * V (x + e') * V' x

/-- The four hops: along `e`, back, along `e'`, back. -/
private def letter : Fin 4 → Matrix (W × c) (W × c) 𝒞 :=
  ![covShift e U, covShift (-e) fun x ↦ V (x - e), covShift e' U',
    covShift (-e') fun x ↦ V' (x - e')]

private theorem exists_eq_covShift (l : List (Fin 4)) : ∃ A, (l.map (letter e e' U V U' V')).prod =
    covShift ((disp l).1 • e + (disp l).2 • e') A := by
  induction l with
  | nil => exact ⟨fun _ ↦ 1, by simp [disp, ← covShift_zero_one]⟩
  | cons i l ih =>
    obtain ⟨A, hA⟩ := ih
    rw [List.map_cons, List.prod_cons, hA]
    have h1 : ∃ B, letter e e' U V U' V' i =
        covShift (((![(1, 0), (-1, 0), (0, 1), (0, -1)] : Fin 4 → ℤ × ℤ) i).1 • e +
          ((![(1, 0), (-1, 0), (0, 1), (0, -1)] : Fin 4 → ℤ × ℤ) i).2 • e') B := by
      fin_cases i
      · exact ⟨U, by simp [letter]⟩
      · exact ⟨fun x ↦ V (x - e), by simp [letter]⟩
      · exact ⟨U', by simp [letter]⟩
      · exact ⟨fun x ↦ V' (x - e'), by simp [letter]⟩
    obtain ⟨B, hB⟩ := h1
    rw [hB, covShift_mul]
    refine ⟨_, congrArg (covShift · _) ?_⟩
    simp only [disp, Prod.fst_add, Prod.snd_add, add_smul]
    abel

variable (s : Finset W)

/-- The trace of a word of at most four hops with a nonzero displacement vanishes. -/
private theorem trace_word (hW : ∀ m n : ℤ, m.natAbs + n.natAbs ≤ 4 → m • e + n • e' = 0 →
    m = 0 ∧ n = 0) (l : List (Fin 4))
    (hl : (disp l).1.natAbs + (disp l).2.natAbs ≤ 4 ∧ disp l ≠ 0) :
    ((l.map (letter e e' U V U' V')).prod * setProj 𝒞 (s ×ˢ (univ : Finset c))).trace = 0 := by
  obtain ⟨A, hA⟩ := exists_eq_covShift e e' U V U' V' l
  rw [hA, setProj_product_eq, covShift_mul, trace_covShift, ite_eq_right]
  intro h
  rw [add_zero] at h
  obtain ⟨h1, h2⟩ := hW _ _ hl.1 h
  exact hl.2 (Prod.ext h1 h2)

omit [Fintype c] in
/-- A projection onto a set of points on the two sides of a hop. -/
private theorem setProj_mul_covShift [Fintype c] {s t : Finset W} {v : W}
    (h : ∀ x, x ∈ s ↔ x + v ∈ t) (A : W → Matrix c c 𝒞) :
    setProj 𝒞 (s ×ˢ (univ : Finset c)) * covShift v A =
      covShift v A * setProj 𝒞 (t ×ˢ (univ : Finset c)) := by
  rw [setProj_product_eq, setProj_product_eq, covShift_mul, covShift_mul, zero_add, add_zero]
  congr 1
  funext x
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, h x, add_zero]

omit [AddCommGroup W] in
private theorem setProj_mul_setProj (s t : Finset W) :
    setProj 𝒞 (s ×ˢ (univ : Finset c)) * setProj 𝒞 (t ×ˢ (univ : Finset c)) =
      setProj 𝒞 ((s ∩ t) ×ˢ (univ : Finset c)) := by
  rw [setProj, setProj, setProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [mem_product, mem_univ, and_true, mem_inter]
  split_ifs <;> simp_all

omit [AddCommGroup W] in
private theorem setProj_quarters (E E' : Finset W) :
    setProj 𝒞 ((E ∩ E') ×ˢ (univ : Finset c)) + setProj 𝒞 ((Eᶜ ∩ E') ×ˢ (univ : Finset c)) +
      setProj 𝒞 ((E ∩ E'ᶜ) ×ˢ (univ : Finset c)) +
        setProj 𝒞 ((Eᶜ ∩ E'ᶜ) ×ˢ (univ : Finset c)) = 1 := by
  simp only [setProj, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [mem_product, mem_univ, and_true, mem_inter, mem_compl]
  by_cases hE : i.1 ∈ E <;> by_cases hE' : i.1 ∈ E' <;> simp [hE, hE']

private theorem natAbs_disp_four : ∀ i j k l : Fin 4,
    (disp [i, j, k, l]).1.natAbs + (disp [i, j, k, l]).2.natAbs ≤ 4 := by
  decide

private theorem natAbs_disp_two : ∀ i j : Fin 4,
    (disp [i, j]).1.natAbs + (disp [i, j]).2.natAbs ≤ 4 := by
  decide

omit [DecidableEq c] in
/-- The trace of the product of four hops around the plaquettes. -/
private theorem trace_loop : (covShift e U * covShift e' U' * covShift (-e) (fun x ↦ V (x - e)) *
    covShift (-e') fun x ↦ V' (x - e')).trace = ∑ x, (squareLoop e e' U V U' V' x).trace := by
  rw [covShift_mul, covShift_mul, covShift_mul, trace_covShift, ite_eq_left (by abel)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [squareLoop, show x + (e + e') - e = x + e' by abel, show x + (e + e' + -e) - e' = x by abel]

/-- A projection onto a set of points on the two sides of one of the four hops. -/
private theorem setProj_mul_letter {s t : Finset W} (i : Fin 4)
    (h : ∀ x, x ∈ s ↔ x + (![e, -e, e', -e'] : Fin 4 → W) i ∈ t) :
    setProj 𝒞 (s ×ˢ (univ : Finset c)) * letter e e' U V U' V' i =
      letter e e' U V U' V' i * setProj 𝒞 (t ×ˢ (univ : Finset c)) := by
  match i with
  | 0 => exact setProj_mul_covShift (v := e) h U
  | 1 => exact setProj_mul_covShift (v := -e) h fun x ↦ V (x - e)
  | 2 => exact setProj_mul_covShift (v := e') h U'
  | 3 => exact setProj_mul_covShift (v := -e') h fun x ↦ V' (x - e')

variable {U V U' V'} {e e'}

/-- **The orders two to four of the hops in a plane.** Let `E` and `E'` be sets of points such that
`e` exchanges `E` with its complement and preserves `E'`, and `e'` the other way round, and let
`m e + n e' = 0` with `|m| + |n| ≤ 4` only for `m = n = 0`. For the points of `E ∩ E'` the trace of
the matrix of the orders two to four is
`- (4 ε² / λ - 12 ε⁴ / λ³) |c| |E ∩ E'| - (ε⁴ / λ³) Σ_x (Tr W_x + Tr W_x⁻¹)`, with the products
`W_x = U_x U'_{x + e} U_{x + e'}⁻¹ U'_x⁻¹` around all plaquettes. -/
theorem trace_hopFourth_planeHop [Algebra ℂ 𝒞]
    (hW : ∀ m n : ℤ, m.natAbs + n.natAbs ≤ 4 → m • e + n • e' = 0 → m = 0 ∧ n = 0)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1) (hUV' : ∀ x, U' x * V' x = 1)
    (hVU' : ∀ x, V' x * U' x = 1) {E E' : Finset W} (h1 : ∀ x, x + e ∈ E ↔ x ∉ E)
    (h2 : ∀ x, x + e' ∈ E ↔ x ∈ E) (h3 : ∀ x, x + e ∈ E' ↔ x ∈ E') (h4 : ∀ x, x + e' ∈ E' ↔ x ∉ E')
    (lam : ℝ) (ε : ℂ) :
    (hopFourth lam (setProj 𝒞 ((E ∩ E') ×ˢ (univ : Finset c)))
        (ε • planeHop e e' U V U' V')).trace =
      -(4 * (lam : ℂ)⁻¹ * ε ^ 2 - 12 * (lam : ℂ)⁻¹ ^ 3 * ε ^ 4) •
          ((Fintype.card c * #(E ∩ E') : ℕ) : 𝒞) -
        ((lam : ℂ)⁻¹ ^ 3 * ε ^ 4) • ∑ x, ((squareLoop e e' U V U' V' x).trace +
          (squareLoop e' e U' V' U V x).trace) := by
  have h1' : ∀ x, x + -e ∈ E ↔ x ∉ E := fun x ↦ by
    have := h1 (x + -e)
    rw [neg_add_cancel_right] at this
    tauto
  have h2' : ∀ x, x + -e' ∈ E ↔ x ∈ E := fun x ↦ by simpa using (h2 (x + -e')).symm
  have h3' : ∀ x, x + -e ∈ E' ↔ x ∈ E' := fun x ↦ by simpa using (h3 (x + -e)).symm
  have h4' : ∀ x, x + -e' ∈ E' ↔ x ∉ E' := fun x ↦ by
    have := h4 (x + -e')
    rw [neg_add_cancel_right] at this
    tauto
  have hdis : ∀ s t : Finset W, Disjoint s t → setProj 𝒞 (s ×ˢ (univ : Finset c)) *
      setProj 𝒞 (t ×ˢ (univ : Finset c)) = 0 := fun s t hst ↦ by
    rw [setProj_mul_setProj, disjoint_iff_inter_eq_empty.mp hst, empty_product]
    ext i j
    simp [setProj, Matrix.diagonal_apply]
  have hinv : ∀ (v : W) (A B : W → Matrix c c 𝒞), (∀ x, A x * B x = 1) →
      covShift v A * covShift (-v) (fun x ↦ B (x - v)) = 1 := fun v A B h ↦ by
    rw [covShift_mul, add_neg_cancel, ← covShift_zero_one]
    simp only [add_sub_cancel_right, h]
  have hinv' : ∀ (v : W) (A B : W → Matrix c c 𝒞), (∀ x, B x * A x = 1) →
      covShift (-v) (fun x ↦ B (x - v)) * covShift v A = 1 := fun v A B h ↦ by
    rw [covShift_mul, neg_add_cancel, ← covShift_zero_one]
    simp only [← sub_eq_add_neg, h]
  -- The projections and the four hops.
  set p := setProj 𝒞 ((E ∩ E') ×ˢ (univ : Finset c)) with hp
  set p₁ := setProj 𝒞 ((Eᶜ ∩ E') ×ˢ (univ : Finset c)) with hp₁
  set p₂ := setProj 𝒞 ((E ∩ E'ᶜ) ×ˢ (univ : Finset c)) with hp₂
  set p₃ := setProj 𝒞 ((Eᶜ ∩ E'ᶜ) ×ˢ (univ : Finset c)) with hp₃
  have r00 : p * letter e e' U V U' V' 0 = letter e e' U V U' V' 0 * p₁ :=
    setProj_mul_letter e e' U V U' V' 0 fun x ↦ by simp [h1, h3]
  have r01 : p * letter e e' U V U' V' 1 = letter e e' U V U' V' 1 * p₁ :=
    setProj_mul_letter e e' U V U' V' 1 fun x ↦ by simp [h1', h3']
  have r10 : p₁ * letter e e' U V U' V' 0 = letter e e' U V U' V' 0 * p :=
    setProj_mul_letter e e' U V U' V' 0 fun x ↦ by simp [h1, h3]
  have r11 : p₁ * letter e e' U V U' V' 1 = letter e e' U V U' V' 1 * p :=
    setProj_mul_letter e e' U V U' V' 1 fun x ↦ by simp [h1', h3']
  have r20 : p₂ * letter e e' U V U' V' 0 = letter e e' U V U' V' 0 * p₃ :=
    setProj_mul_letter e e' U V U' V' 0 fun x ↦ by simp [h1, h3]
  have r21 : p₂ * letter e e' U V U' V' 1 = letter e e' U V U' V' 1 * p₃ :=
    setProj_mul_letter e e' U V U' V' 1 fun x ↦ by simp [h1', h3']
  have r30 : p₃ * letter e e' U V U' V' 0 = letter e e' U V U' V' 0 * p₂ :=
    setProj_mul_letter e e' U V U' V' 0 fun x ↦ by simp [h1, h3]
  have r31 : p₃ * letter e e' U V U' V' 1 = letter e e' U V U' V' 1 * p₂ :=
    setProj_mul_letter e e' U V U' V' 1 fun x ↦ by simp [h1', h3']
  have r02 : p * letter e e' U V U' V' 2 = letter e e' U V U' V' 2 * p₂ :=
    setProj_mul_letter e e' U V U' V' 2 fun x ↦ by simp [h2, h4]
  have r03 : p * letter e e' U V U' V' 3 = letter e e' U V U' V' 3 * p₂ :=
    setProj_mul_letter e e' U V U' V' 3 fun x ↦ by simp [h2', h4']
  have r22 : p₂ * letter e e' U V U' V' 2 = letter e e' U V U' V' 2 * p :=
    setProj_mul_letter e e' U V U' V' 2 fun x ↦ by simp [h2, h4]
  have r23 : p₂ * letter e e' U V U' V' 3 = letter e e' U V U' V' 3 * p :=
    setProj_mul_letter e e' U V U' V' 3 fun x ↦ by simp [h2', h4']
  have r12 : p₁ * letter e e' U V U' V' 2 = letter e e' U V U' V' 2 * p₃ :=
    setProj_mul_letter e e' U V U' V' 2 fun x ↦ by simp [h2, h4]
  have r13 : p₁ * letter e e' U V U' V' 3 = letter e e' U V U' V' 3 * p₃ :=
    setProj_mul_letter e e' U V U' V' 3 fun x ↦ by simp [h2', h4']
  have r32 : p₃ * letter e e' U V U' V' 2 = letter e e' U V U' V' 2 * p₁ :=
    setProj_mul_letter e e' U V U' V' 2 fun x ↦ by simp [h2, h4]
  have r33 : p₃ * letter e e' U V U' V' 3 = letter e e' U V U' V' 3 * p₁ :=
    setProj_mul_letter e e' U V U' V' 3 fun x ↦ by simp [h2', h4']
  have l01 : letter e e' U V U' V' 0 * letter e e' U V U' V' 1 = 1 := hinv e U V hUV
  have l10 : letter e e' U V U' V' 1 * letter e e' U V U' V' 0 = 1 := hinv' e U V hVU
  have l23 : letter e e' U V U' V' 2 * letter e e' U V U' V' 3 = 1 := hinv e' U' V' hUV'
  have l32 : letter e e' U V U' V' 3 * letter e e' U V U' V' 2 = 1 := hinv' e' U' V' hVU'
  have hpp : p * p = p := isIdempotentElem_setProj _
  have hp1 : p₁ * p = 0 := hdis _ _ (disjoint_left.mpr fun x ↦ by simp; tauto)
  have hp2 : p₂ * p = 0 := hdis _ _ (disjoint_left.mpr fun x ↦ by simp; tauto)
  have hp3 : p₃ * p = 0 := hdis _ _ (disjoint_left.mpr fun x ↦ by simp; tauto)
  have hsum : p + p₁ + p₂ + p₃ = 1 := setProj_quarters E E'
  have w4 : ∀ i j k l : Fin 4, disp [i, j, k, l] ≠ 0 →
      Matrix.traceLinearMap (W × c) ℂ 𝒞 (letter e e' U V U' V' i * letter e e' U V U' V' j *
        letter e e' U V U' V' k * letter e e' U V U' V' l * p) = 0 := fun i j k l h ↦ by
    have := trace_word e e' U V U' V' (E ∩ E') hW [i, j, k, l] ⟨natAbs_disp_four i j k l, h⟩
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc, Matrix.traceLinearMap_apply] using this
  have w2 : ∀ i j : Fin 4, disp [i, j] ≠ 0 → Matrix.traceLinearMap (W × c) ℂ 𝒞
      (letter e e' U V U' V' i * letter e e' U V U' V' j * p) = 0 := fun i j h ↦ by
    have := trace_word e e' U V U' V' (E ∩ E') hW [i, j] ⟨natAbs_disp_two i j, h⟩
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc, Matrix.traceLinearMap_apply] using this
  have key := trace_hopFourth_letters (Matrix.traceLinearMap (W × c) ℂ 𝒞)
    (fun x y ↦ Matrix.trace_mul_comm x y) l01 l10 l23 l32 r00 r01 r10 r11
    r20 r21 r30 r31 r02 r03 r22 r23 r12 r13 r32 r33 hpp hp1 hp2 hp3 hsum w4 w2 lam ε
  have t1 : p.trace = ((Fintype.card c * #(E ∩ E') : ℕ) : 𝒞) := by
    rw [hp, setProj, Matrix.trace_diagonal, sum_boole, filter_mem_eq_inter, univ_inter,
      card_product, card_univ, mul_comm]
  have t2 : (letter e e' U V U' V' 0 * letter e e' U V U' V' 2 * letter e e' U V U' V' 1 *
      letter e e' U V U' V' 3).trace = ∑ x, (squareLoop e e' U V U' V' x).trace :=
    trace_loop e e' U V U' V'
  have t3 : (letter e e' U V U' V' 2 * letter e e' U V U' V' 0 * letter e e' U V U' V' 3 *
      letter e e' U V U' V' 1).trace = ∑ x, (squareLoop e' e U' V' U V x).trace :=
    trace_loop e' e U' V' U V
  simp only [Matrix.traceLinearMap_apply, t1, t2, t3] at key
  rw [sum_add_distrib, ← key]
  rfl

end ManyBody
