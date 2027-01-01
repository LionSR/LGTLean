/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLegs
import LGTLean.Realization.FermionGaussian.AmplitudeExpansion
import LGTLean.States.PEPS.Fermionic.GaussianProbability

/-!
# The contraction of a Gaussian state on the square torus as a sum over paths

The vacuum amplitude of a Gaussian fermionic projected entangled pair state in a background field
satisfies `a² = det(1 + σ† d)`, with `σ` the antisymmetric matrix of the bonds and `d` that of the
vertices between the virtual modes. On the square torus the virtual modes are the components of the
legs of the vertices. If the bond of the link `e` is `(0, X e; -(X e)ᵀ, 0)` and the vertex `v`
couples the legs `P` and `Q` by `K v P Q`, then `σ† d` is the hopping matrix of
`LGT.SquareTorus.hopMatrix` with

`H x P Q = legBond X x P * K (x + P) P̄ Q`,

where `legBond X x P` is the bond of the link `P` of `x`, seen from `x`, and `P̄` the opposite leg
(`LGT.FermionicPEPS.trace_pow_eq_trace_hopMatrix`). So the expansion of the amplitude in the
coupling of the vertices is a sum over closed paths of the lattice.

Source: arXiv:1607.08115, `SU2PEPS.tex`, lines 1543–1582, and arXiv:2008.00882, `main.tex`, lines
303–432, where such states are defined.

## Main definitions

* `LGT.FermionicPEPS.torusLegMode` — the virtual modes as components of the legs.
* `LGT.FermionicPEPS.legBond` — the bond of a leg.

## Main results

* `LGT.FermionicPEPS.trace_pow_eq_trace_hopMatrix`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

open SquareTorus

/-- The entries of the matrix of all vertices. -/
theorem blockDiagonal'_vertexEquiv {V E : Type*} [DecidableEq V] {n : V → Type*}
    {r s : E → Type*} {Λ : Lattice V E}
    (K : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) (m m' : Mode n r s) :
    ((blockDiagonal' K).submatrix (FermionicPEPS.vertexEquiv n r s Λ).symm
        (FermionicPEPS.vertexEquiv n r s Λ).symm) m m' =
      if h : modeVertex Λ m' = modeVertex Λ m then K (modeVertex Λ m) ⟨m, rfl⟩ ⟨m', h⟩ else 0 := by
  have h1 : ∀ m, (FermionicPEPS.vertexEquiv n r s Λ).symm m = ⟨modeVertex Λ m, ⟨m, rfl⟩⟩ :=
    fun _ ↦ rfl
  rw [submatrix_apply, h1, h1]
  split_ifs with h
  · rw [show (⟨modeVertex Λ m', ⟨m', rfl⟩⟩ : Σ x, VertexMode n r s Λ x) =
      ⟨modeVertex Λ m, ⟨m', h⟩⟩ from Sigma.subtype_ext h rfl, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ fun h' ↦ h h'.symm]

/-- The antisymmetric part of the matrix of all vertices. -/
theorem vertexBlocks_sub_transpose {V E : Type*} [DecidableEq V] {n : V → Type*}
    {r s : E → Type*} {Λ : Lattice V E}
    (T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ) :
    (blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n r s Λ).symm
        (FermionicPEPS.vertexEquiv n r s Λ).symm -
      ((blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n r s Λ).symm
        (FermionicPEPS.vertexEquiv n r s Λ).symm)ᵀ =
      (blockDiagonal' fun x ↦ T x - (T x)ᵀ).submatrix (FermionicPEPS.vertexEquiv n r s Λ).symm
        (FermionicPEPS.vertexEquiv n r s Λ).symm := by
  rw [transpose_submatrix, blockDiagonal'_transpose,
    show (fun x ↦ T x - (T x)ᵀ) = T - fun x ↦ (T x)ᵀ from rfl, blockDiagonal'_sub]
  rfl

variable {L : ℕ} {c : Type*}

variable (L c) in
/-- The virtual modes of the torus, with the components `c` at both ends of every link. -/
abbrev TorusVirtualMode : Type _ :=
  (Σ _ : (ZMod L × ZMod L) × Bool, c) ⊕ Σ _ : (ZMod L × ZMod L) × Bool, c

/-- **The virtual modes are the components of the legs of the vertices.** -/
def torusLegMode : ((ZMod L × ZMod L) × TorusLeg) × c ≃ TorusVirtualMode L c where
  toFun
    | ((x, (a, true)), i) => .inl ⟨(x, a), i⟩
    | ((x, (a, false)), i) => .inr ⟨(x - unitVec a, a), i⟩
  invFun
    | .inl ⟨(x, a), i⟩ => ((x, (a, true)), i)
    | .inr ⟨(x, a), i⟩ => ((x + unitVec a, (a, false)), i)
  left_inv := by rintro ⟨⟨x, a, _ | _⟩, i⟩ <;> simp
  right_inv := by rintro (⟨⟨x, a⟩, i⟩ | ⟨⟨x, a⟩, i⟩) <;> simp

theorem modeVertex_torusLegMode {n : ZMod L × ZMod L → Type*} (y : ZMod L × ZMod L) (Q : TorusLeg)
    (i : c) : modeVertex (n := n) (squareTorus L) (.inr (torusLegMode ((y, Q), i))) = y := by
  obtain ⟨a, _ | _⟩ := Q
  · change (squareTorus L).dst (y - unitVec a, a) = y
    rw [squareTorus_dst, sub_add_cancel]
  · rfl

/-- **The vertices** couple the legs of one vertex. -/
theorem toBlocks₂₂_vertexBlocks {n : ZMod L × ZMod L → Type*}
    {T : ∀ x, Matrix (VertexMode n (fun _ ↦ c) (fun _ ↦ c) (squareTorus L) x)
      (VertexMode n (fun _ ↦ c) (fun _ ↦ c) (squareTorus L) x) ℂ}
    {K : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ}
    (hK : ∀ v Q Q' i j h h', (T v - (T v)ᵀ) ⟨.inr (torusLegMode ((v, Q), i)), h⟩
      ⟨.inr (torusLegMode ((v, Q'), j)), h'⟩ = K v Q Q' i j)
    (y y' : ZMod L × ZMod L) (Q Q' : TorusLeg) (i j : c) :
    ((blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm -
      ((blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm)ᵀ).toBlocks₂₂
        (torusLegMode ((y, Q), i)) (torusLegMode ((y', Q'), j)) =
        if y' = y then K y Q Q' i j else 0 := by
  rw [vertexBlocks_sub_transpose, toBlocks₂₂, of_apply, blockDiagonal'_vertexEquiv]
  simp only [modeVertex_torusLegMode]
  split_ifs with h
  · subst h
    have h1 : ∀ v (hv : modeVertex (n := n) (squareTorus L) (.inr (torusLegMode ((y', Q), i))) = v)
        (h' : modeVertex (n := n) (squareTorus L) (.inr (torusLegMode ((y', Q'), j))) = v),
        (T v - (T v)ᵀ) ⟨.inr (torusLegMode ((y', Q), i)), hv⟩
          ⟨.inr (torusLegMode ((y', Q'), j)), h'⟩ =
          K y' Q Q' i j := by
      intro v hv h'
      obtain rfl : v = y' := hv.symm.trans (modeVertex_torusLegMode _ _ _)
      exact hK _ _ _ _ _ _ _
    exact h1 _ _ _
  · rfl

/-- **The bond of a leg**, from the vertex to its neighbour. -/
def legBond (X : (ZMod L × ZMod L) × Bool → Matrix c c ℂ) (x : ZMod L × ZMod L) (P : TorusLeg) :
    Matrix c c ℂ :=
  if P.2 then (-(X (x, P.1))ᵀ)ᴴ else (X (x - unitVec P.1, P.1))ᴴ

/-- **The bonds** couple a leg with the opposite leg of the neighbour. -/
theorem conjTranspose_bondBlocks
    {B : (ZMod L × ZMod L) × Bool → Matrix (c ⊕ c) (c ⊕ c) ℂ}
    {X : (ZMod L × ZMod L) × Bool → Matrix c c ℂ}
    (hX : ∀ e, B e - (B e)ᵀ = fromBlocks 0 (X e) (-(X e)ᵀ) 0)
    (x y : ZMod L × ZMod L) (P Q : TorusLeg) (i j : c) :
    ((blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm -
      ((blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm)ᵀ)ᴴ
        (torusLegMode ((x, P), i)) (torusLegMode ((y, Q), j)) =
      if y = nbr x P ∧ Q = P.opp then legBond X x P i j else 0 := by
  have h1 : (blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm -
      ((blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm)ᵀ =
      (blockDiagonal' fun e ↦ fromBlocks 0 (X e) (-(X e)ᵀ) 0).submatrix
        (linkEquiv _ _).symm (linkEquiv _ _).symm := by
    rw [transpose_submatrix, blockDiagonal'_transpose, ← funext hX,
      show (fun e ↦ B e - (B e)ᵀ) = B - fun e ↦ (B e)ᵀ from rfl, blockDiagonal'_sub]
    rfl
  have h2 : ∀ e e' (k k' : c ⊕ c),
      (blockDiagonal' fun e ↦ fromBlocks 0 (X e) (-(X e)ᵀ) 0) ⟨e, k⟩ ⟨e', k'⟩ =
        if e = e' then (fromBlocks 0 (X e) (-(X e)ᵀ) 0 : Matrix (c ⊕ c) (c ⊕ c) ℂ) k k'
        else 0 := by
    intro e e' k k'
    split_ifs with h
    · subst h
      rw [blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
  rw [conjTranspose_apply, h1, submatrix_apply]
  obtain ⟨a, _ | _⟩ := P <;> obtain ⟨b, _ | _⟩ := Q
  · refine (congrArg star (h2 (y - unitVec b, b) (x - unitVec a, a) (.inr j) (.inr i))).trans ?_
    simp [TorusLeg.opp]
  · refine (congrArg star (h2 (y, b) (x - unitVec a, a) (.inl j) (.inr i))).trans ?_
    by_cases h : y = x - unitVec a ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [nbr, TorusLeg.opp, legBond]
    · simp [nbr, TorusLeg.opp, h]
  · refine (congrArg star (h2 (y - unitVec b, b) (x, a) (.inr j) (.inl i))).trans ?_
    by_cases h : y = x + unitVec a ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [nbr, TorusLeg.opp, legBond]
    · have h' : ¬(y - unitVec b = x ∧ b = a) := by
        rintro ⟨rfl, rfl⟩
        simp at h
      simp [nbr, TorusLeg.opp, h, h']
  · refine (congrArg star (h2 (y, b) (x, a) (.inl j) (.inl i))).trans ?_
    simp [TorusLeg.opp]

private theorem trace_submatrix_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix n n ℂ) (e : m ≃ n) (k : ℕ) :
    ((M.submatrix e e) ^ k).trace = (M ^ k).trace := by
  have h : ∀ k, (M.submatrix e e) ^ k = (M ^ k).submatrix e e := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]
  rw [h]
  exact e.sum_comp fun i ↦ (M ^ k) i i

variable [NeZero L] [Fintype c] [DecidableEq c]

/-- **The contraction as a hopping matrix**: the traces of the powers of `σ† d` are those of the
hopping matrix that passes over a link and continues around the vertex at its end. -/
theorem trace_pow_eq_trace_hopMatrix {n : ZMod L × ZMod L → Type*}
    {T : ∀ x, Matrix (VertexMode n (fun _ ↦ c) (fun _ ↦ c) (squareTorus L) x)
      (VertexMode n (fun _ ↦ c) (fun _ ↦ c) (squareTorus L) x) ℂ}
    {K : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ}
    (hK : ∀ v Q Q' i j h h', (T v - (T v)ᵀ) ⟨.inr (torusLegMode ((v, Q), i)), h⟩
      ⟨.inr (torusLegMode ((v, Q'), j)), h'⟩ = K v Q Q' i j)
    {B : (ZMod L × ZMod L) × Bool → Matrix (c ⊕ c) (c ⊕ c) ℂ}
    {X : (ZMod L × ZMod L) × Bool → Matrix c c ℂ}
    (hX : ∀ e, B e - (B e)ᵀ = fromBlocks 0 (X e) (-(X e)ᵀ) 0) (k : ℕ) :
    ((((blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm -
      ((blockDiagonal' B).submatrix (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm
        (linkEquiv (fun _ ↦ c) fun _ ↦ c).symm)ᵀ)ᴴ *
      ((blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm -
      ((blockDiagonal' T).submatrix (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm
        (FermionicPEPS.vertexEquiv n _ _ (squareTorus L)).symm)ᵀ).toBlocks₂₂) ^ k).trace =
      (hopMatrix (fun x P Q ↦ legBond X x P * K (nbr x P) P.opp Q) ^ k).trace := by
  rw [← trace_submatrix_pow _ (torusLegMode (L := L) (c := c))]
  congr 2
  rw [← submatrix_mul_equiv _ _ _ torusLegMode]
  ext ⟨⟨x, P⟩, i⟩ ⟨⟨y, Q⟩, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (nbr x P, P.opp)]
  · simp only [submatrix_apply, conjTranspose_bondBlocks hX, toBlocks₂₂_vertexBlocks hK,
      and_self, ite_true, hopMatrix, of_apply, Matrix.mul_apply]
    split_ifs <;> simp
  · rintro ⟨z, R⟩ - hz
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [submatrix_apply, conjTranspose_bondBlocks hX,
      ite_eq_right fun h ↦ hz (Prod.ext h.1 h.2), zero_mul]
  · simp

end FermionicPEPS

end LGT

end
