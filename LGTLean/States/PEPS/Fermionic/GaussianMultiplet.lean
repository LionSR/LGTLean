/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.Gaussian

/-!
# Gaussian fermionic projected entangled pair states of multiplets

Let `D` be a unitary representation of a group with an invariant bilinear form `J`,
`D(g) J D(g)ᵀ = J`: the matrix `ε` for the doublet of `SU(2)`, the identity for a real
representation. Let the modes at every vertex and at every end of a link be any number of
multiplets transforming under `D`. For arbitrary matrices `τ x` and `β e` between the multiplets,
the Gaussian state with the operators

`A(x) = exp(Σ_{pq} τ_{pq} Σ_{ab} J_{ab} c†_{pa} c†_{qb})`,
`V(e) = exp(Σ_{pq} β_{pq} Σ_{ab} J_{ab} c†_{pa} c†_{qb})`

satisfies the invariance conditions of `LGT.FermionicPEPS.gaussian`
(`LGT.FermionicPEPS.multipletGaussian`). Since the contragredient representation `D(g⁻¹)ᵀ` is
`J⁻¹ D(g) J`, up to a change of modes this includes the assignments of `D` and of its
contragredient to the legs that alternate between the two sublattices.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 113–140; Zohar, Wahl, Burrello and
Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 412–490 (`TSU2`), for `SU(2)`.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionicPEPS

variable {V E : Type*} {κ : V → Type*} {ρ σ : E → Type*} {l : Type*} {G : Type*} [Group G]

/-- The representation `1 ⊗ D` on several multiplets. -/
def multipletRep (k : Type*) [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (D : G →* Matrix l l ℂ) : G →* Matrix (k × l) (k × l) ℂ where
  toFun g := 1 ⊗ₖ D g
  map_one' := by rw [map_one, one_kronecker_one]
  map_mul' g h := by rw [map_mul, ← mul_kronecker_mul, one_mul]

theorem multipletRep_apply (k : Type*) [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (D : G →* Matrix l l ℂ) (g : G) : multipletRep k D g = 1 ⊗ₖ D g :=
  rfl

theorem multipletRep_mem_unitaryGroup (k : Type*) [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] {D : G →* Matrix l l ℂ} {g : G} (h : D g ∈ unitaryGroup l ℂ) :
    multipletRep k D g ∈ unitaryGroup (k × l) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h ⊢
  rw [multipletRep_apply, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul,
    h, one_kronecker_one]

theorem continuous_multipletRep (k : Type*) [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] [TopologicalSpace G] {D : G →* Matrix l l ℂ} (h : Continuous D) :
    Continuous (multipletRep k D) :=
  continuous_matrix fun i j ↦ continuous_const.mul (h.matrix_elem i.2 j.2)

variable (κ ρ σ l) in
/-- A mode is a multiplet and a component. -/
def multipletEquiv : Mode κ ρ σ × l ≃ Mode (fun x ↦ κ x × l) (fun e ↦ ρ e × l)
    fun e ↦ σ e × l where
  toFun
    | (.inl i, a) => .inl ⟨i.1, i.2, a⟩
    | (.inr (.inl i), a) => .inr (.inl ⟨i.1, i.2, a⟩)
    | (.inr (.inr i), a) => .inr (.inr ⟨i.1, i.2, a⟩)
  invFun
    | .inl i => (.inl ⟨i.1, i.2.1⟩, i.2.2)
    | .inr (.inl i) => (.inr (.inl ⟨i.1, i.2.1⟩), i.2.2)
    | .inr (.inr i) => (.inr (.inr ⟨i.1, i.2.1⟩), i.2.2)
  left_inv := by rintro ⟨_ | _ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem modeVertex_multipletEquiv (Λ : Lattice V E) (i : Mode κ ρ σ) (a : l) :
    modeVertex Λ (multipletEquiv κ ρ σ l (i, a)) = modeVertex Λ i := by
  rcases i with _ | _ | _ <;> rfl

variable (κ ρ σ l) in
/-- The modes at a vertex: a multiplet at the vertex and a component. -/
def vertexMultipletEquiv (Λ : Lattice V E) (x : V) :
    VertexMode κ ρ σ Λ x × l ≃
      VertexMode (fun x ↦ κ x × l) (fun e ↦ ρ e × l) (fun e ↦ σ e × l) Λ x where
  toFun i := ⟨multipletEquiv κ ρ σ l (i.1.val, i.2),
    (modeVertex_multipletEquiv Λ i.1.val i.2).trans i.1.property⟩
  invFun j := (⟨((multipletEquiv κ ρ σ l).symm j.val).1, by
    have h := modeVertex_multipletEquiv Λ ((multipletEquiv κ ρ σ l).symm j.val).1
      ((multipletEquiv κ ρ σ l).symm j.val).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
    exact h.symm.trans j.property⟩, ((multipletEquiv κ ρ σ l).symm j.val).2)
  left_inv i := by simp
  right_inv j := by simp

variable (l) in
/-- The modes at the ends of a link: a multiplet and a component. -/
def linkMultipletEquiv (e : E) : (ρ e ⊕ σ e) × l ≃ (ρ e × l) ⊕ (σ e × l) :=
  Equiv.sumProdDistrib _ _ _

variable [Fintype l] [DecidableEq l]

/-- **The matrix of a vertex**: `Σ_{pq} τ_{pq} Σ_{ab} J_{ab} c†_{pa} c†_{qb}` over the multiplets
`p, q` at the vertex. -/
def multipletVertexMatrix (J : Matrix l l ℂ) (Λ : Lattice V E) (x : V)
    (τ : Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ) :
    Matrix (VertexMode (fun x ↦ κ x × l) (fun e ↦ ρ e × l) (fun e ↦ σ e × l) Λ x)
      (VertexMode (fun x ↦ κ x × l) (fun e ↦ ρ e × l) (fun e ↦ σ e × l) Λ x) ℂ :=
  (τ ⊗ₖ J).submatrix (vertexMultipletEquiv κ ρ σ l Λ x).symm
    (vertexMultipletEquiv κ ρ σ l Λ x).symm

/-- **The matrix of a link**: `Σ_{pq} β_{pq} Σ_{ab} J_{ab} c†_{pa} c†_{qb}` over the multiplets
`p, q` at the two ends of the link. -/
def multipletBondMatrix (J : Matrix l l ℂ) (e : E) (β : Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) :
    Matrix ((ρ e × l) ⊕ (σ e × l)) ((ρ e × l) ⊕ (σ e × l)) ℂ :=
  (β ⊗ₖ J).submatrix (linkMultipletEquiv l e).symm (linkMultipletEquiv l e).symm

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)] [∀ e, Fintype (ρ e)] [∀ e, DecidableEq (ρ e)]
  [∀ e, Fintype (σ e)] [∀ e, DecidableEq (σ e)]

omit [Fintype l] [DecidableEq l] in
private theorem one_eq_one {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {i j : ι} {i' j' : ι'}
    (h : i = j ↔ i' = j') : (1 : Matrix ι ι ℂ) i j = (1 : Matrix ι' ι' ℂ) i' j' := by
  by_cases h' : i = j
  · rw [h', h.mp h', one_apply_eq, one_apply_eq]
  · rw [one_apply_ne h', one_apply_ne (h.not.mp h')]

omit [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [∀ e, Fintype (ρ e)] [∀ e, DecidableEq (ρ e)] [∀ e, Fintype (σ e)]
  [∀ e, DecidableEq (σ e)] in
private theorem blockDiagonal'_multipletRep {ι : Type*} [DecidableEq ι] {k : ι → Type*}
    [∀ x, Fintype (k x)] [∀ x, DecidableEq (k x)] (D : G →* Matrix l l ℂ) (g : G)
    (i j : Σ x, k x) (a b : l) :
    blockDiagonal' (fun x ↦ multipletRep (k x) D g) ⟨i.1, i.2, a⟩ ⟨j.1, j.2, b⟩ =
      ((1 : Matrix (Σ x, k x) (Σ x, k x) ℂ) ⊗ₖ D g) (i, a) (j, b) := by
  obtain ⟨x, i⟩ := i
  obtain ⟨y, j⟩ := j
  by_cases h : x = y
  · subst h
    rw [blockDiagonal'_apply_eq]
    exact congrArg (· * D g a b) (one_eq_one (by simp))
  · rw [blockDiagonal'_apply_ne _ _ _ h, kroneckerMap_apply, one_apply_ne (by simp [h]), zero_mul]

omit [Fintype l] [DecidableEq l] in
private theorem zero_kronecker_apply {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j)
    (M : Matrix l l ℂ) (a b : l) : ((1 : Matrix ι ι ℂ) ⊗ₖ M) (i, a) (j, b) = 0 := by
  rw [kroneckerMap_apply, one_apply_ne h, zero_mul]

private theorem vertexRep_multiplet (D : G →* Matrix l l ℂ) (Λ : Lattice V E) (x : V) (g : G) :
    vertexRep Λ (fun x ↦ multipletRep (κ x) D) (fun e ↦ multipletRep (ρ e) D)
        (fun e ↦ multipletRep (σ e) D) x g =
      ((1 : Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ) ⊗ₖ D g).submatrix
        (vertexMultipletEquiv κ ρ σ l Λ x).symm (vertexMultipletEquiv κ ρ σ l Λ x).symm := by
  have h : ∀ i j : Mode κ ρ σ × l, localMatrix (fun x ↦ multipletRep (κ x) D g,
      fun e ↦ multipletRep (ρ e) D g, fun e ↦ multipletRep (σ e) D g)
      (multipletEquiv κ ρ σ l i) (multipletEquiv κ ρ σ l j) =
        ((1 : Matrix (Mode κ ρ σ) (Mode κ ρ σ) ℂ) ⊗ₖ D g) i j := by
    rintro ⟨i | i | i, a⟩ ⟨j | j | j, b⟩
    · refine (blockDiagonal'_multipletRep D g i j a b).trans ?_
      exact congrArg (· * D g a b) (one_eq_one (by simp))
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · refine (blockDiagonal'_multipletRep D g i j a b).trans ?_
      exact congrArg (· * D g a b) (one_eq_one (by simp))
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · exact (zero_kronecker_apply (by simp) _ _ _).symm
    · refine (blockDiagonal'_multipletRep D g i j a b).trans ?_
      exact congrArg (· * D g a b) (one_eq_one (by simp))
  ext i j
  obtain ⟨i, rfl⟩ := (vertexMultipletEquiv κ ρ σ l Λ x).surjective i
  obtain ⟨j, rfl⟩ := (vertexMultipletEquiv κ ρ σ l Λ x).surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine (h (i.1.val, i.2) (j.1.val, j.2)).trans ?_
  exact congrArg (· * D g i.2 j.2) (one_eq_one Subtype.ext_iff.symm)

omit [Fintype E] [DecidableEq E] in
private theorem linkRep_multiplet (D : G →* Matrix l l ℂ) (e : E) (g : G) :
    linkRep (fun e ↦ multipletRep (ρ e) D) (fun e ↦ multipletRep (σ e) D) e g =
      ((1 : Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) ⊗ₖ D g).submatrix
        (linkMultipletEquiv l e).symm (linkMultipletEquiv l e).symm := by
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩)
  · exact congrArg (· * D g a b) (one_eq_one (by simp [linkMultipletEquiv]))
  · exact (zero_kronecker_apply (by simp) _ _ _).symm
  · exact (zero_kronecker_apply (by simp) _ _ _).symm
  · exact congrArg (· * D g a b) (one_eq_one (by simp [linkMultipletEquiv]))

omit [Fintype l] [DecidableEq l] in
private theorem sub_submatrix {ι ι' : Type*} (A B : Matrix ι ι ℂ) (e : ι' → ι) :
    A.submatrix e e - B.submatrix e e = (A - B).submatrix e e :=
  rfl

variable {Λ : Lattice V E} {D : G →* Matrix l l ℂ} {J : Matrix l l ℂ}

/-- An invariant form is invariant under the inverses of the matrices in the form of the condition
at the links. -/
private theorem conjTranspose_mul_mul_map_star {M : Matrix l l ℂ} (hM : M ∈ unitaryGroup l ℂ)
    (h : M * J * Mᵀ = J) : Mᴴ * J * M.map star = J := by
  have h1 : Mᴴ * M = 1 := mem_unitaryGroup_iff'.mp hM
  have h2 : Mᵀ * M.map star = 1 := by
    have := congrArg transpose h1
    rwa [transpose_mul, transpose_one, conjTranspose_transpose] at this
  calc Mᴴ * J * M.map star = Mᴴ * (M * J * Mᵀ) * M.map star := by rw [h]
    _ = (Mᴴ * M) * J * (Mᵀ * M.map star) := by simp only [Matrix.mul_assoc]
    _ = J := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

private theorem transpose_condition (hJ : ∀ g, D g * J * (D g)ᵀ = J) (g : G) :
    D g * Jᵀ * (D g)ᵀ = Jᵀ := by
  have h := congrArg transpose (hJ g)
  rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at h

/-- The matrix of a vertex satisfies the invariance condition of `LGT.FermionicPEPS.gaussian`. -/
theorem vertexRep_multipletVertexMatrix (hJ : ∀ g, D g * J * (D g)ᵀ = J)
    (τ : ∀ x, Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ) (x : V) (g : G) :
    vertexRep Λ (fun x ↦ multipletRep (κ x) D) (fun e ↦ multipletRep (ρ e) D)
        (fun e ↦ multipletRep (σ e) D) x g *
      (multipletVertexMatrix J Λ x (τ x) - (multipletVertexMatrix J Λ x (τ x))ᵀ) *
      (vertexRep Λ (fun x ↦ multipletRep (κ x) D) (fun e ↦ multipletRep (ρ e) D)
        (fun e ↦ multipletRep (σ e) D) x g)ᵀ =
      multipletVertexMatrix J Λ x (τ x) - (multipletVertexMatrix J Λ x (τ x))ᵀ := by
  rw [vertexRep_multiplet, multipletVertexMatrix, transpose_submatrix, sub_submatrix,
    transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, Matrix.mul_sub, Matrix.sub_mul, transpose_one]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hJ, transpose_condition hJ]

omit [DecidableEq E] [Fintype E] in
/-- The matrix of a link satisfies the invariance condition of `LGT.FermionicPEPS.gaussian`. -/
theorem linkRep_multipletBondMatrix (hD : ∀ g, D g ∈ unitaryGroup l ℂ)
    (hJ : ∀ g, D g * J * (D g)ᵀ = J) (β : ∀ e, Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) (e : E) (g : G) :
    (linkRep (fun e ↦ multipletRep (ρ e) D) (fun e ↦ multipletRep (σ e) D) e g)ᴴ *
      (multipletBondMatrix J e (β e) - (multipletBondMatrix J e (β e))ᵀ) *
      (linkRep (fun e ↦ multipletRep (ρ e) D) (fun e ↦ multipletRep (σ e) D) e g).map star =
      multipletBondMatrix J e (β e) - (multipletBondMatrix J e (β e))ᵀ := by
  rw [linkRep_multiplet, multipletBondMatrix, transpose_submatrix, sub_submatrix,
    conjTranspose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv,
    ← kroneckerMap_transpose, conjTranspose_kronecker, conjTranspose_one]
  have hm : ((1 : Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) ⊗ₖ D g).map star =
      1 ⊗ₖ (D g).map star := by
    have h := congrArg transpose (conjTranspose_kronecker
      (1 : Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) (D g))
    rwa [conjTranspose_transpose, conjTranspose_one, ← kroneckerMap_transpose, transpose_one,
      conjTranspose_transpose] at h
  rw [hm, Matrix.mul_sub, Matrix.sub_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_mul_mul_map_star (hD g) (hJ g),
    conjTranspose_mul_mul_map_star (hD g) (transpose_condition hJ g)]

/-- **The Gaussian state of multiplets** of a unitary representation `D` with an invariant form
`J`, for arbitrary matrices between the multiplets of every vertex and of every link. Source:
arXiv:1710.11013, lines 113–140; arXiv:1607.08115, lines 412–490. -/
def multipletGaussian (hD : ∀ g, D g ∈ unitaryGroup l ℂ) (hJ : ∀ g, D g * J * (D g)ᵀ = J)
    (τ : ∀ x, Matrix (VertexMode κ ρ σ Λ x) (VertexMode κ ρ σ Λ x) ℂ)
    (β : ∀ e, Matrix (ρ e ⊕ σ e) (ρ e ⊕ σ e) ℂ) :
    FermionicPEPS Λ (fun x ↦ multipletRep (κ x) D) (fun e ↦ multipletRep (ρ e) D)
      fun e ↦ multipletRep (σ e) D :=
  gaussian (fun x ↦ multipletVertexMatrix J Λ x (τ x)) (fun e ↦ multipletBondMatrix J e (β e))
    (vertexRep_multipletVertexMatrix hJ τ) (linkRep_multipletBondMatrix hD hJ β)

end FermionicPEPS

end LGT

end
