/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectionTransfer
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Two halves joined by cut sites

A finite system consists of a left part with the states `X`, of cut sites with the states `K`, and
of a right part with the states `X`, exchanged with the left one by a reflection. In a lattice gauge
theory the cut sites are the links through the plane of the reflection. The states `X × (K × X)` are
embedded in those of two halves `X × K` (`LGT.gluing`) by

* an isometry `w` from `K` to `K × K`, which splits the cut sites, and
* a unitary `M` on the right part, for the exchange of particles and holes.

A right operator `B'` is the mirror image of the left operator `B` if `M B' = B̄ M`. The operators
`Z α β` of the cut sites are **split by** `z α k` (`LGT.IsSplitBy`) if

`(Σ_k z_{α k} ⊗ z̄_{β k}) w = w Z_{α β}`,

as `U_{a b} = Σ_c (U₁)_{a c} (U₂)_{c b}` for a link that is split at its midpoint.

**The coupling through the cut** (`LGT.IsSplitBy.sum_mul_gluing`). The operator
`Σ_{α β} A_α ⊗ Z_{α β} ⊗ B'_β`, with the mirror images `B'_β` of `B_β`, becomes

`Σ_k (Σ_α A_α ⊗ z_{α k}) ⊗ (Σ_β B_β ⊗ z_{β k})‾`.

For `A = B` this is reflection positive, and for `A_α = ± i B_α F` with odd `B_α` it is a coupling
of the kind allowed for fermions. The hopping through a cut link, with `α` a colour, and a square
through two cut links, with `α` a pair of colours, are both of this form.

The splittings of the single cut sites give that of all of them (`LGT.IsSplitBy.pi`). The file
mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-! ### The gluing isometry -/

variable (X K) in
/-- The states of two halves, with the cut sites in the middle. -/
def halvesEquiv : (X × K) × (X × K) ≃ X × ((K × K) × X) where
  toFun p := (p.1.1, ((p.1.2, p.2.2), p.2.1))
  invFun q := ((q.1, q.2.1.1), (q.2.2, q.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The embedding of the system in two halves** by the splitting `w` of the cut sites and the
unitary `M` of the right part. -/
def gluing (w : Matrix (K × K) K ℂ) (M : Matrix X X ℂ) :
    Matrix ((X × K) × (X × K)) (X × (K × X)) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ (w ⊗ₖ M)).submatrix (halvesEquiv X K) id

variable {w : Matrix (K × K) K ℂ} {M : Matrix X X ℂ}

theorem gluing_conjTranspose_mul_self (hw : wᴴ * w = 1) (hM : Mᴴ * M = 1) :
    (gluing w M)ᴴ * gluing w M = 1 := by
  rw [gluing, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hw, hM, conjTranspose_one,
    one_mul, one_kronecker_one, one_kronecker_one, submatrix_id_id]

omit [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
private theorem kronecker_halves (A B : Matrix X X ℂ) (a b : Matrix K K ℂ) :
    (A ⊗ₖ a) ⊗ₖ conjMatrix (B ⊗ₖ b) =
      (A ⊗ₖ ((a ⊗ₖ conjMatrix b) ⊗ₖ conjMatrix B)).submatrix (halvesEquiv X K)
        (halvesEquiv X K) := by
  ext p q
  simp only [kroneckerMap_apply, conjMatrix_apply, submatrix_apply, halvesEquiv, Equiv.coe_fn_mk,
    star_mul']
  ring

omit [DecidableEq K] in
/-- **The projection onto the states of the system.** -/
theorem gluing_mul_conjTranspose {ν : Type*} [Fintype ν] {q : ν → Matrix K K ℂ}
    (hw : w * wᴴ = ∑ i, q i ⊗ₖ conjMatrix (q i)) (hM : M * Mᴴ = 1) :
    gluing w M * (gluing w M)ᴴ =
      ∑ i, ((1 : Matrix X X ℂ) ⊗ₖ q i) ⊗ₖ conjMatrix ((1 : Matrix X X ℂ) ⊗ₖ q i) := by
  have h : gluing w M * (gluing w M)ᴴ =
      ((1 : Matrix X X ℂ) ⊗ₖ ((w * wᴴ) ⊗ₖ (1 : Matrix X X ℂ))).submatrix
        (halvesEquiv X K) (halvesEquiv X K) := by
    rw [gluing, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hM, conjTranspose_one, one_mul]
  rw [h, hw]
  simp only [kronecker_halves, conjMatrix_one]
  ext p q
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

/-! ### Operators -/

/-- **The operators `Z α β` of the cut sites are split by `z α k`.** -/
def IsSplitBy (w : Matrix (K × K) K ℂ) {ι κ : Type*} [Fintype κ] (Z : ι → ι → Matrix K K ℂ)
    (z : ι → κ → Matrix K K ℂ) : Prop :=
  ∀ α β, (∑ k, z α k ⊗ₖ conjMatrix (z β k)) * w = w * Z α β

omit [DecidableEq K] in
/-- One term `A ⊗ Z ⊗ B'` with the mirror image `B'` of `B`. -/
theorem sum_mul_gluing {κ : Type*} [Fintype κ] {A B B' : Matrix X X ℂ} {a b : κ → Matrix K K ℂ}
    {Z : Matrix K K ℂ} (hZ : (∑ k, a k ⊗ₖ conjMatrix (b k)) * w = w * Z)
    (hB : conjMatrix B * M = M * B') :
    (∑ k, (A ⊗ₖ a k) ⊗ₖ conjMatrix (B ⊗ₖ b k)) * gluing w M =
      gluing w M * (A ⊗ₖ (Z ⊗ₖ B')) := by
  have h : ∑ k, (A ⊗ₖ a k) ⊗ₖ conjMatrix (B ⊗ₖ b k) =
      (A ⊗ₖ ((∑ k, a k ⊗ₖ conjMatrix (b k)) ⊗ₖ conjMatrix B)).submatrix (halvesEquiv X K)
        (halvesEquiv X K) := by
    simp only [kronecker_halves]
    ext p q
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul,
      Finset.mul_sum]
  have h2 : gluing w M * (A ⊗ₖ (Z ⊗ₖ B')) =
      (((1 : Matrix X X ℂ) ⊗ₖ (w ⊗ₖ M)) * (A ⊗ₖ (Z ⊗ₖ B'))).submatrix (halvesEquiv X K) id := rfl
  rw [h, h2, gluing, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hZ, hB, one_mul, mul_one]

omit [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
theorem conjMatrix_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix X X ℂ) :
    conjMatrix (∑ i ∈ s, A i) = ∑ i ∈ s, conjMatrix (A i) := by
  ext i j
  simp [Matrix.sum_apply]

omit [DecidableEq K] in
/-- **The coupling through the cut.** -/
theorem IsSplitBy.sum_mul_gluing {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Z : ι → ι → Matrix K K ℂ} {z : ι → κ → Matrix K K ℂ} (hZ : IsSplitBy w Z z)
    {A B B' : ι → Matrix X X ℂ} (hB : ∀ β, conjMatrix (B β) * M = M * B' β) :
    (∑ k, (∑ α, A α ⊗ₖ z α k) ⊗ₖ conjMatrix (∑ β, B β ⊗ₖ z β k)) * gluing w M =
      gluing w M * ∑ α, ∑ β, A α ⊗ₖ (Z α β ⊗ₖ B' β) := by
  have h : ∑ k, (∑ α, A α ⊗ₖ z α k) ⊗ₖ conjMatrix (∑ β, B β ⊗ₖ z β k) =
      ∑ α, ∑ β, ∑ k, (A α ⊗ₖ z α k) ⊗ₖ conjMatrix (B β ⊗ₖ z β k) := by
    calc _ = ∑ k, ∑ α, ∑ β, (A α ⊗ₖ z α k) ⊗ₖ conjMatrix (B β ⊗ₖ z β k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ext p q
          simp only [conjMatrix_sum, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [h, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ LGT.sum_mul_gluing (hZ α β) (hB β)

/-- **An operator of the left part and the first half of the cut.** -/
theorem kronecker_one_mul_gluing {A : Matrix X X ℂ} {a Z : Matrix K K ℂ}
    (ha : (a ⊗ₖ (1 : Matrix K K ℂ)) * w = w * Z) :
    ((A ⊗ₖ a) ⊗ₖ (1 : Matrix (X × K) (X × K) ℂ)) * gluing w M =
      gluing w M * (A ⊗ₖ (Z ⊗ₖ (1 : Matrix X X ℂ))) := by
  have h := LGT.sum_mul_gluing (κ := Unit) (w := w) (M := M) (A := A) (B := 1) (B' := 1)
    (a := fun _ ↦ a) (b := fun _ ↦ 1) (Z := Z) (by simpa [conjMatrix_one] using ha)
    (by rw [conjMatrix_one, one_mul, mul_one])
  simpa [conjMatrix_one] using h

/-- **An operator of the right part and the second half of the cut**, a mirror image. -/
theorem one_kronecker_mul_gluing {B B' : Matrix X X ℂ} {b Z : Matrix K K ℂ}
    (hb : ((1 : Matrix K K ℂ) ⊗ₖ conjMatrix b) * w = w * Z) (hB : conjMatrix B * M = M * B') :
    ((1 : Matrix (X × K) (X × K) ℂ) ⊗ₖ conjMatrix (B ⊗ₖ b)) * gluing w M =
      gluing w M * ((1 : Matrix X X ℂ) ⊗ₖ (Z ⊗ₖ B')) := by
  have h := LGT.sum_mul_gluing (κ := Unit) (w := w) (M := M) (A := 1) (B := B) (B' := B')
    (a := fun _ ↦ 1) (b := fun _ ↦ b) (Z := Z) (by simpa using hb) hB
  simpa using h

/-! ### Reflection positivity -/

/-- **Reflection positivity of a system with cut sites and fermions.** The exponent consists of

* `L` on the left part and its mirror image `L'` on the right part;
* an operator `e` of the cut sites that acts as `e₁` on the first half and as the mirror image of
  `e₁` on the second;
* couplings `Σ_{α β} B_α ⊗ Z_{α β} ⊗ B'_β` of even operators, with `B'` the mirror image of `B`;
* couplings `s i Σ_{α β} A_α f ⊗ Z_{α β} ⊗ A'_β` of odd operators, with the parity `f` of the left
  part and one common sign `s = ±1`.

The operators `P'` and `O` are restrictions of `Σ_j P_j ⊗ P̄_j` and `C ⊗ C̄` with even `P_j` and
`C`. Then `tr (e^{…} P' O) ≥ 0`. -/
theorem trace_exp_nonneg_of_gluing {T T' ν η : Type*} [Fintype T] [Fintype T'] [Fintype ν]
    [Fintype η] {ι κ : T → Type*} {ι' κ' : T' → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)]
    [∀ t, Fintype (ι' t)] [∀ t, Fintype (κ' t)]
    -- the splitting, the mirror unitary and the parity
    (hw : wᴴ * w = 1) {q : ν → Matrix K K ℂ} (hwq : w * wᴴ = ∑ i, q i ⊗ₖ conjMatrix (q i))
    (hM : Mᴴ * M = 1) {f : Matrix X X ℂ} (hf : f * f = 1) {s : ℝ} (hs : s * s = 1)
    -- the operators of one half
    {L L' : Matrix X X ℂ} (hL : conjMatrix L * M = M * L') (hfL : Commute f L)
    {e e₁ : Matrix K K ℂ} (he : (e₁ ⊗ₖ (1 : Matrix K K ℂ)) * w = w * e)
    (he' : ((1 : Matrix K K ℂ) ⊗ₖ conjMatrix e₁) * w = w * e)
    -- the even couplings
    {Z : ∀ t, ι t → ι t → Matrix K K ℂ} {z : ∀ t, ι t → κ t → Matrix K K ℂ}
    (hZ : ∀ t, IsSplitBy w (Z t) (z t)) {B B' : ∀ t, ι t → Matrix X X ℂ}
    (hB : ∀ t β, conjMatrix (B t β) * M = M * B' t β) (hfB : ∀ t α, Commute f (B t α))
    -- the odd couplings
    {Y : ∀ t, ι' t → ι' t → Matrix K K ℂ} {y : ∀ t, ι' t → κ' t → Matrix K K ℂ}
    (hY : ∀ t, IsSplitBy w (Y t) (y t)) {A A' : ∀ t, ι' t → Matrix X X ℂ}
    (hA : ∀ t β, conjMatrix (A t β) * M = M * A' t β) (hfA : ∀ t α, f * A t α = -(A t α * f))
    -- the projection and the observable
    {P : η → Matrix (X × K) (X × K) ℂ} {C : Matrix (X × K) (X × K) ℂ}
    (hfP : ∀ j, Commute (f ⊗ₖ (1 : Matrix K K ℂ)) (P j))
    (hfC : Commute (f ⊗ₖ (1 : Matrix K K ℂ)) C)
    {P' O : Matrix (X × (K × X)) (X × (K × X)) ℂ}
    (hP : (∑ j, P j ⊗ₖ conjMatrix (P j)) * gluing w M = gluing w M * P')
    (hO : (C ⊗ₖ conjMatrix C) * gluing w M = gluing w M * O) :
    0 ≤ (NormedSpace.exp
      (L ⊗ₖ (1 : Matrix (K × X) (K × X) ℂ) + 1 ⊗ₖ (1 ⊗ₖ L') + 1 ⊗ₖ (e ⊗ₖ 1) +
        (s * Complex.I : ℂ) • (∑ t, ∑ α, ∑ β, (A t α * f) ⊗ₖ (Y t α β ⊗ₖ A' t β)) +
          ∑ t, ∑ α, ∑ β, B t α ⊗ₖ (Z t α β ⊗ₖ B' t β)) * (P' * O)).trace := by
  classical
  have hMM : M * Mᴴ = 1 := mul_eq_one_comm.1 hM
  have hc : ∀ (a b : Matrix X X ℂ) (k : Matrix K K ℂ), Commute a b →
      Commute (a ⊗ₖ (1 : Matrix K K ℂ)) (b ⊗ₖ k) := fun a b k h ↦ by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq, one_mul, mul_one]
  refine trace_exp_nonneg_of_intertwines (F := f ⊗ₖ (1 : Matrix K K ℂ)) (s := s)
    (A₀ := L ⊗ₖ (1 : Matrix K K ℂ) + (1 : Matrix X X ℂ) ⊗ₖ ((1 / 2 : ℂ) • e₁)) (C := C)
    (A := fun x : Σ t, κ' t ↦ ∑ α, A x.1 α ⊗ₖ y x.1 α x.2)
    (B := fun x : Σ t, κ t ↦ ∑ α, B x.1 α ⊗ₖ z x.1 α x.2) (P := P)
    (Q := fun i ↦ (1 : Matrix X X ℂ) ⊗ₖ q i) (W := gluing w M) ?_ hs ?_ ?_ ?_ hfP hfC ?_
    (gluing_conjTranspose_mul_self hw hM) (gluing_mul_conjTranspose hwq hMM) ?_ hP hO
  · rw [← mul_kronecker_mul, hf, one_mul, one_kronecker_one]
  · exact (hc _ _ _ hfL).add_right (hc _ _ _ (Commute.one_right f))
  · intro x
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hfA, one_mul, mul_one]
    ext p q
    simp [kroneckerMap_apply]
  · exact fun x ↦ Commute.sum_right _ _ _ fun α _ ↦ hc _ _ _ (hfB _ α)
  · exact fun i ↦ hc _ _ _ (Commute.one_right f)
  · -- the terms of the exponent one by one
    have h1 := kronecker_one_mul_gluing (w := w) (M := M) (A := L) (a := 1) (Z := 1)
      (by rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    have h2 := one_kronecker_mul_gluing (w := w) (M := M) (B := L) (b := 1) (Z := 1)
      (by rw [conjMatrix_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]) hL
    have h3 := kronecker_one_mul_gluing (w := w) (M := M) (A := 1) he
    have h4 := one_kronecker_mul_gluing (w := w) (M := M) (B := 1) (B' := 1) he'
      (by rw [conjMatrix_one, one_mul, mul_one])
    have h5 : ∀ t, _ := fun t ↦ (hY t).sum_mul_gluing (A := fun α ↦ A t α * f) (hA t)
    have h6 : ∀ t, _ := fun t ↦ (hZ t).sum_mul_gluing (A := B t) (hB t)
    have h7 : IsReflectionPositive.oddCoupling (f ⊗ₖ (1 : Matrix K K ℂ))
        (fun x : Σ t, κ' t ↦ ∑ α, A x.1 α ⊗ₖ y x.1 α x.2) =
        ∑ t, ∑ k, (∑ α, (A t α * f) ⊗ₖ y t α k) ⊗ₖ conjMatrix (∑ β, A t β ⊗ₖ y t β k) := by
      rw [IsReflectionPositive.oddCoupling, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [← mul_kronecker_mul, mul_one]
    have h8 : (L ⊗ₖ (1 : Matrix K K ℂ) + (1 : Matrix X X ℂ) ⊗ₖ ((1 / 2 : ℂ) • e₁)) ⊗ₖ
          (1 : Matrix (X × K) (X × K) ℂ) +
        (1 : Matrix (X × K) (X × K) ℂ) ⊗ₖ
          conjMatrix (L ⊗ₖ (1 : Matrix K K ℂ) + (1 : Matrix X X ℂ) ⊗ₖ ((1 / 2 : ℂ) • e₁)) =
        (L ⊗ₖ (1 : Matrix K K ℂ)) ⊗ₖ (1 : Matrix (X × K) (X × K) ℂ) +
          (1 : Matrix (X × K) (X × K) ℂ) ⊗ₖ conjMatrix (L ⊗ₖ (1 : Matrix K K ℂ)) +
          (1 / 2 : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ e₁) ⊗ₖ (1 : Matrix (X × K) (X × K) ℂ) +
          (1 / 2 : ℂ) • (1 : Matrix (X × K) (X × K) ℂ) ⊗ₖ
            conjMatrix ((1 : Matrix X X ℂ) ⊗ₖ e₁) := by
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, conjMatrix_apply,
        smul_eq_mul, star_add, star_mul']
      have h9 : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [h9]
      ring
    rw [h7, h8, Fintype.sum_sigma]
    have h9 : (∑ t, ∑ k, (∑ α, (A t α * f) ⊗ₖ y t α k) ⊗ₖ
        conjMatrix (∑ β, A t β ⊗ₖ y t β k)) * gluing w M =
        gluing w M * ∑ t, ∑ α, ∑ β, (A t α * f) ⊗ₖ (Y t α β ⊗ₖ A' t β) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ h5 t
    have h10 : (∑ t, ∑ k, (∑ α, B t α ⊗ₖ z t α k) ⊗ₖ
        conjMatrix (∑ β, B t β ⊗ₖ z t β k)) * gluing w M =
        gluing w M * ∑ t, ∑ α, ∑ β, B t α ⊗ₖ (Z t α β ⊗ₖ B' t β) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ h6 t
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, h1, h2, h3, h4, h9, h10, one_kronecker_one,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
    module

/-! ### Several cut sites -/

section Pi

variable {C : Type*} [Fintype C] [DecidableEq C] {S : C → Type*} [∀ c, Fintype (S c)]
  [∀ c, DecidableEq (S c)]

/-- **The splitting of all cut sites.** -/
def piSplit (w : ∀ c, Matrix (S c × S c) (S c) ℂ) :
    Matrix ((∀ c, S c) × (∀ c, S c)) (∀ c, S c) ℂ :=
  (piKronecker w).submatrix (Equiv.arrowProdEquivProdArrow C S S).symm id

omit [DecidableEq C] [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)] in
private theorem piKronecker_kronecker_conj (a b : ∀ c, Matrix (S c) (S c) ℂ) :
    piKronecker a ⊗ₖ conjMatrix (piKronecker b) =
      (piKronecker fun c ↦ a c ⊗ₖ conjMatrix (b c)).submatrix
        (Equiv.arrowProdEquivProdArrow C S S).symm (Equiv.arrowProdEquivProdArrow C S S).symm := by
  ext p q
  simp only [kroneckerMap_apply, conjMatrix_apply, piKronecker_apply, submatrix_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rfl

theorem piSplit_conjTranspose_mul_self {w : ∀ c, Matrix (S c × S c) (S c) ℂ}
    (hw : ∀ c, (w c)ᴴ * w c = 1) : (piSplit w)ᴴ * piSplit w = 1 := by
  rw [piSplit, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_piKronecker,
    piKronecker_mul]
  simp only [hw, piKronecker_one, submatrix_id_id]

omit [∀ c, DecidableEq (S c)] in
/-- **The products of the split operators are split.** -/
theorem IsSplitBy.pi {w : ∀ c, Matrix (S c × S c) (S c) ℂ} {ι κ : C → Type*}
    [∀ c, Fintype (κ c)] {Z : ∀ c, ι c → ι c → Matrix (S c) (S c) ℂ}
    {z : ∀ c, ι c → κ c → Matrix (S c) (S c) ℂ} (h : ∀ c, IsSplitBy (w c) (Z c) (z c)) :
    IsSplitBy (piSplit w) (fun α β : ∀ c, ι c ↦ piKronecker fun c ↦ Z c (α c) (β c))
      fun (α : ∀ c, ι c) (k : ∀ c, κ c) ↦ piKronecker fun c ↦ z c (α c) (k c) := by
  intro α β
  have h1 : ∑ k : ∀ c, κ c, (piKronecker fun c ↦ z c (α c) (k c)) ⊗ₖ
      conjMatrix (piKronecker fun c ↦ z c (β c) (k c)) =
      (piKronecker fun c ↦ ∑ k, z c (α c) k ⊗ₖ conjMatrix (z c (β c) k)).submatrix
        (Equiv.arrowProdEquivProdArrow C S S).symm (Equiv.arrowProdEquivProdArrow C S S).symm := by
    rw [← sum_piKronecker fun c k ↦ z c (α c) k ⊗ₖ conjMatrix (z c (β c) k)]
    simp only [piKronecker_kronecker_conj]
    ext p q
    simp only [Matrix.sum_apply, submatrix_apply]
  have h2 : piSplit w * (piKronecker fun c ↦ Z c (α c) (β c)) =
      (piKronecker w * piKronecker fun c ↦ Z c (α c) (β c)).submatrix
        (Equiv.arrowProdEquivProdArrow C S S).symm id := rfl
  rw [h1, h2, piSplit, submatrix_mul_equiv, piKronecker_mul, piKronecker_mul]
  exact congrArg (fun A ↦ (piKronecker A).submatrix _ _) (funext fun c ↦ h c (α c) (β c))

omit [∀ c, DecidableEq (S c)] in
theorem piSplit_mul_conjTranspose {w : ∀ c, Matrix (S c × S c) (S c) ℂ} {ν : C → Type*}
    [∀ c, Fintype (ν c)] {q : ∀ c, ν c → Matrix (S c) (S c) ℂ}
    (hw : ∀ c, w c * (w c)ᴴ = ∑ i, q c i ⊗ₖ conjMatrix (q c i)) :
    piSplit w * (piSplit w)ᴴ = ∑ i : ∀ c, ν c,
      (piKronecker fun c ↦ q c (i c)) ⊗ₖ conjMatrix (piKronecker fun c ↦ q c (i c)) := by
  rw [piSplit, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_piKronecker, piKronecker_mul]
  simp only [hw, piKronecker_kronecker_conj]
  rw [← sum_piKronecker fun c i ↦ q c i ⊗ₖ conjMatrix (q c i)]
  ext p q
  simp only [Matrix.sum_apply, submatrix_apply]

/-- An operator of one site, as an operator of all sites. -/
def oneSite {C S : Type*} [Fintype C] [DecidableEq C] [DecidableEq S] (c : C) (B : Matrix S S ℂ) :
    Matrix (C → S) (C → S) ℂ :=
  piKronecker fun c' ↦ if c' = c then B else 1

theorem oneSite_mul {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] (c : C)
    (A B : Matrix S S ℂ) : oneSite c (A * B) = oneSite c A * oneSite c B := by
  rw [oneSite, oneSite, oneSite, piKronecker_mul]
  refine congrArg _ (funext fun c' ↦ ?_)
  split_ifs
  · rfl
  · rw [Matrix.one_mul]

/-- **A relation of one cut site holds for all of them together.** -/
theorem sum_oneSite_mul_piSplit {S : Type*} [Fintype S] [DecidableEq S]
    {w : C → Matrix (S × S) S ℂ} {κ : Type*} [Fintype κ] (c : C) {a b : κ → Matrix S S ℂ}
    {Z : Matrix S S ℂ} (h : (∑ k, a k ⊗ₖ conjMatrix (b k)) * w c = w c * Z) :
    (∑ k, oneSite c (a k) ⊗ₖ conjMatrix (oneSite c (b k))) * piSplit w =
      piSplit w * oneSite c Z := by
  have h1 : ∑ k, oneSite c (a k) ⊗ₖ conjMatrix (oneSite c (b k)) =
      (piKronecker fun c' ↦ if c' = c then ∑ k, a k ⊗ₖ conjMatrix (b k) else 1).submatrix
        (Equiv.arrowProdEquivProdArrow C (fun _ ↦ S) fun _ ↦ S).symm
        (Equiv.arrowProdEquivProdArrow C (fun _ ↦ S) fun _ ↦ S).symm := by
    simp only [oneSite, piKronecker_kronecker_conj]
    ext p q
    simp only [Matrix.sum_apply, submatrix_apply, piKronecker_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), ite_eq_left rfl, Matrix.sum_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), ite_eq_left rfl, ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun c' hc' ↦ ?_
    simp only [Finset.ne_of_mem_erase hc', ite_false, conjMatrix_one, one_kronecker_one]
  have h2 : piSplit w * oneSite c Z =
      (piKronecker w * oneSite c Z).submatrix
        (Equiv.arrowProdEquivProdArrow C (fun _ ↦ S) fun _ ↦ S).symm id := rfl
  rw [h1, h2, piSplit, submatrix_mul_equiv, piKronecker_mul, oneSite, piKronecker_mul]
  refine congrArg (fun A ↦ (piKronecker A).submatrix _ _) (funext fun c' ↦ ?_)
  split_ifs with hc
  · rw [hc, h]
  · rw [Matrix.one_mul, Matrix.mul_one]

/-- **The operators of one cut site that are split.** -/
theorem IsSplitBy.oneSite {S : Type*} [Fintype S] [DecidableEq S] {w : C → Matrix (S × S) S ℂ}
    {ι κ : Type*} [Fintype κ] (c : C) {Z : ι → ι → Matrix S S ℂ} {z : ι → κ → Matrix S S ℂ}
    (h : IsSplitBy (w c) Z z) :
    IsSplitBy (piSplit w) (fun α β ↦ LGT.oneSite c (Z α β)) fun α k ↦ LGT.oneSite c (z α k) :=
  fun α β ↦ sum_oneSite_mul_piSplit c (h α β)

end Pi

omit [DecidableEq K] in
/-- **Products of split operators are split**, with pairs of indices. -/
theorem IsSplitBy.mul {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ'] {Z : ι → ι → Matrix K K ℂ}
    {z : ι → κ → Matrix K K ℂ} {Z' : ι' → ι' → Matrix K K ℂ} {z' : ι' → κ' → Matrix K K ℂ}
    (h : IsSplitBy w Z z) (h' : IsSplitBy w Z' z') :
    IsSplitBy w (fun (α β : ι × ι') ↦ Z α.1 β.1 * Z' α.2 β.2)
      fun (α : ι × ι') (k : κ × κ') ↦ z α.1 k.1 * z' α.2 k.2 := fun α β ↦ by
  have h1 : ∑ k : κ × κ', (z α.1 k.1 * z' α.2 k.2) ⊗ₖ conjMatrix (z β.1 k.1 * z' β.2 k.2) =
      (∑ k, z α.1 k ⊗ₖ conjMatrix (z β.1 k)) * ∑ k, z' α.2 k ⊗ₖ conjMatrix (z' β.2 k) := by
    rw [Matrix.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun k' _ ↦ by rw [conjMatrix_mul, mul_kronecker_mul]
  rw [h1, Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

end LGT

end
