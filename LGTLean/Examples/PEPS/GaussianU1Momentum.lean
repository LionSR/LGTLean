/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianU1Torus
import LGTLean.Realization.FermionGaussian.MomentumContraction
import LGTLean.States.PEPS.Fermionic.GaussianProbability

/-!
# The staggered `U(1)` state in momentum space

The Gaussian fermionic `U(1)` state of the square lattice (`LGT.FermionicPEPS.StaggeredU1.state`) on
a torus of even length, without gauge field, as a state of BCS type, for every matrix `T`. The
source states this in lines 905–1037 and proves it in its Appendix C.

* `LGT.FermionicPEPS.StaggeredU1.virtualModes` is the relabelling of the virtual modes: on one of
  the two sublattices the modes `a` and `b` are exchanged. In the new coordinates the pairing of the
  vertices (`torusVertexMatrix_submatrix`) and the pairing of the bonds
  (`torusBondMatrix_submatrix`) are invariant under all translations. The only property of the
  staggering signs that is used is that they change along every link.
* `LGT.FermionicPEPS.StaggeredU1.alpha` and `LGT.FermionicPEPS.StaggeredU1.beta` are
  `α(k) = det N(k)` and `β(k) = u adj(N(-k)) uᵀ`, where `N(k) = τᵀ S(k) τ - S(k)` is a `4 × 4`
  matrix, `u` is the row of the matter mode in `T` and `τ` the block of the virtual modes.
* `LGT.FermionicPEPS.StaggeredU1.alphaUnpaired` is the amplitude `α̃(k₀)` of a momentum with
  `-k₀ = k₀`, a Pfaffian of `N(k₀)`, and `α̃(k₀)² = α(k₀)`
  (`LGT.FermionicPEPS.StaggeredU1.alphaUnpaired_sq`), Statement `th:unpaired` of the source.
* `LGT.FermionicPEPS.StaggeredU1.projectedState_eq_bcsState` is the theorem.

**Local fix (sign of `k₂` in the bond matrix):** the printed matrix `S(k₁, k₂)` (lines 2374–2384)
has `-e^{-ik₂}` in the row of `u` and the column of `d`. With the printed vertical bond, which joins
`u` at `x` to `d` at `x + e₂`, this entry is `-e^{ik₂}`; see `bondMomentum` and
`docs/paper-gaps/zbwc15_bcs_vacuum_amplitude.tex`.

The momentum `k` is the character `χ(x) = e^{ik·x}`. `det_four` and `pfaffianFour_sq` mention no
gauge theory and belong in QICLean.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
905–1045 and Appendix C, lines 2325–2667.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

variable {L : ℕ}

/-! ### The relabelling of the virtual modes -/

/-- The sign of the virtual mode on the leg `i`, in the order `l, r, u, d`, among the modes `a` of a
vertex with staggering sign `1`. Source: arXiv:1507.08837, lines 292–296. -/
def legSign : Fin 4 → ℤˣ :=
  ![1, -1, -1, 1]

/-- The virtual mode of sign `σ` at the vertex `x` on the leg `i`, in the order `l, r, u, d`. The
modes `l` and `d` belong to the links that enter `x`. -/
def legMode (x : ZMod L × ZMod L) (i : Fin 4) (σ : ℤˣ) :
    (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) ⊕ (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) :=
  ![.inr ⟨((x.1 - 1, x.2), false), σ⟩, .inl ⟨(x, false), σ⟩, .inl ⟨(x, true), σ⟩,
    .inr ⟨((x.1, x.2 - 1), true), σ⟩] i

/-- A mode on the leg `i` of sign `σ` is of the kind `a` or of the kind `b`. -/
def modeKind (t : ℤˣ) (i : Fin 4) (σ : ℤˣ) : Fin 4 ⊕ Fin 4 :=
  if σ = t * legSign i then .inl i else .inr i

/-- **The relabelling of the virtual modes**: the modes at the vertex `x` are listed as
`a₁, …, a₄, b₁, …, b₄`, with the signs exchanged on one sublattice. In these coordinates the pairing
matrices do not depend on the sublattice. Source: arXiv:1507.08837, lines 615–642 and 2328–2342. -/
def virtualModes (s : ZMod L × ZMod L → ℤˣ) :
    (ZMod L × ZMod L) × (Fin 4 ⊕ Fin 4) ≃
      (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) ⊕ (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) where
  toFun
    | (x, .inl i) => legMode x i (s x * legSign i)
    | (x, .inr i) => legMode x i (-(s x * legSign i))
  invFun
    | .inl ⟨(x, false), σ⟩ => (x, modeKind (s x) 1 σ)
    | .inl ⟨(x, true), σ⟩ => (x, modeKind (s x) 2 σ)
    | .inr ⟨(x, false), σ⟩ => ((x.1 + 1, x.2), modeKind (s (x.1 + 1, x.2)) 0 σ)
    | .inr ⟨(x, true), σ⟩ => ((x.1, x.2 + 1), modeKind (s (x.1, x.2 + 1)) 3 σ)
  left_inv := by
    have h : ∀ t : ℤˣ, -t ≠ t := by decide
    rintro ⟨x, i | i⟩ <;> fin_cases i <;> simp [legMode, modeKind, h]
  right_inv := by
    have h : ∀ (σ t : ℤˣ), σ ≠ t → -t = σ := by decide
    rintro (⟨⟨x, _ | _⟩, σ⟩ | ⟨⟨x, _ | _⟩, σ⟩) <;> simp only [modeKind] <;> split_ifs with h1 <;>
      first | simp [legMode, ← h1] | simp [legMode, h _ _ h1]

/-- The matter modes, one at every vertex. -/
def matterModes (L : ℕ) : (ZMod L × ZMod L) × Unit ≃ Σ _ : ZMod L × ZMod L, Unit :=
  (Equiv.sigmaEquivProd _ _).symm

/-- The label at a vertex of sign `t` of the matter mode and of the relabelled virtual modes. -/
def modeLabel (t : ℤˣ) : Unit ⊕ (Fin 4 ⊕ Fin 4) → U1.Mode (Fin 2) (Fin 2) :=
  Sum.elim (fun _ ↦ U1.sameModes t 0) (Sum.elim (fun i ↦ U1.sameModes t i.succ) (U1.oppModes t))

theorem label_sumModes (s : ZMod L × ZMod L → ℤˣ) (x : ZMod L × ZMod L)
    (j : Unit ⊕ (Fin 4 ⊕ Fin 4)) :
    label (sumModes (matterModes L) (virtualModes s) (x, j) : TorusMode L) = modeLabel (s x) j := by
  rcases j with j | i | i
  · rfl
  · fin_cases i <;> simp [sumModes, virtualModes, legMode, modeLabel, label, U1.sameModes, legSign,
      leg]
  · fin_cases i <;> simp [sumModes, virtualModes, legMode, modeLabel, label, U1.oppModes, legSign,
      leg]

theorem modeVertex_sumModes (s : ZMod L × ZMod L → ℤˣ) (x : ZMod L × ZMod L)
    (j : Unit ⊕ (Fin 4 ⊕ Fin 4)) :
    modeVertex (squareTorus L) (sumModes (matterModes L) (virtualModes s) (x, j) : TorusMode L) =
      x := by
  rcases j with j | i | i
  · rfl
  · fin_cases i <;> simp [sumModes, virtualModes, legMode, modeVertex]
  · fin_cases i <;> simp [sumModes, virtualModes, legMode, modeVertex]

/-! ### The pairing matrix of the vertices -/

/-- The row of the matter mode in `T`. -/
def matterRow (T : Matrix (Fin 5) (Fin 4) ℂ) : Matrix Unit (Fin 4) ℂ :=
  T.submatrix (fun _ ↦ 0) id

/-- The block `τ` of the virtual modes in `T`. Source: arXiv:1507.08837, lines 620–628. -/
def virtualBlock (T : Matrix (Fin 5) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  T.submatrix Fin.succ id

theorem pairMatrix_modeLabel (t : ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (j j' : Unit ⊕ (Fin 4 ⊕ Fin 4)) :
    pairMatrix t T (modeLabel t j) (modeLabel t j') =
      fromBlocks 0 (fromCols 0 (matterRow T)) 0 (fromBlocks 0 (virtualBlock T) 0 0) j j' := by
  have h1 : ∀ (t : ℤˣ) (j : Unit ⊕ (Fin 4 ⊕ Fin 4)) (i : Fin 5),
      modeLabel t j = U1.sameModes t i ↔
        j = (Fin.cons (.inl ()) fun i ↦ .inr (.inl i) : Fin 5 → Unit ⊕ (Fin 4 ⊕ Fin 4)) i := by
    decide
  have h2 : ∀ (t : ℤˣ) (j : Unit ⊕ (Fin 4 ⊕ Fin 4)) (i : Fin 4),
      modeLabel t j = U1.oppModes t i ↔ j = .inr (.inr i) := by
    decide
  simp only [pairMatrix_apply, h1, h2, Fin.sum_univ_succ (n := 4), Fin.cons_zero, Fin.cons_succ]
  rcases j with j | i | i <;> rcases j' with j' | i' | i' <;>
    simp [matterRow, virtualBlock, ite_and, Finset.sum_ite_eq]

variable [NeZero L]

/-- The matrix of the state of the vertices, in all modes. -/
def torusVertexMatrix (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Matrix (TorusMode L) (TorusMode L) ℂ :=
  (blockDiagonal' (vertexMatrix s T)).submatrix
    (vertexEquiv (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L)).symm
    (vertexEquiv (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L)).symm

omit [NeZero L] in
theorem torusVertexMatrix_apply (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (a b : TorusMode L) :
    torusVertexMatrix s T a b = if modeVertex (squareTorus L) a = modeVertex (squareTorus L) b then
      pairMatrix (s (modeVertex (squareTorus L) a)) T (label a) (label b) else 0 := by
  obtain ⟨⟨x, a, rfl⟩, rfl⟩ :=
    (vertexEquiv (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L)).surjective a
  obtain ⟨⟨y, b, hb⟩, rfl⟩ :=
    (vertexEquiv (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L)).surjective b
  rw [torusVertexMatrix, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change _ = if modeVertex (squareTorus L) a = modeVertex (squareTorus L) b then
      pairMatrix (s (modeVertex (squareTorus L) a)) T (label a) (label b) else 0
  split_ifs with h
  · obtain rfl : y = modeVertex (squareTorus L) a := hb.symm.trans h.symm
    rw [blockDiagonal'_apply_eq]
    rfl
  · exact blockDiagonal'_apply_ne _ _ _ fun h' ↦ h (h'.trans hb.symm)

omit [NeZero L] in
/-- **In the relabelled modes the pairing of the vertices is the same at all vertices.** -/
theorem torusVertexMatrix_submatrix (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    (torusVertexMatrix s T - (torusVertexMatrix s T)ᵀ).submatrix
        (sumModes (matterModes L) (virtualModes s)) (sumModes (matterModes L) (virtualModes s)) =
      (1 : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ) ⊗ₖ
        bipartiteSymbol (matterRow T) (virtualBlock T) := by
  have h : ∀ x y j j', torusVertexMatrix s T
      (sumModes (matterModes L) (virtualModes s) (x, j))
      (sumModes (matterModes L) (virtualModes s) (y, j')) = if x = y then
        fromBlocks 0 (fromCols 0 (matterRow T)) 0 (fromBlocks 0 (virtualBlock T) 0 0) j j'
      else 0 := fun x y j j' ↦ by
    rw [torusVertexMatrix_apply, modeVertex_sumModes, modeVertex_sumModes, label_sumModes,
      label_sumModes]
    split_ifs with hxy
    · subst hxy
      exact pairMatrix_modeLabel _ _ _ _
    · rfl
  ext ⟨x, j⟩ ⟨y, j'⟩
  rw [submatrix_apply, Matrix.sub_apply, transpose_apply, h, h, kronecker_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rcases j with j | i | i <;> rcases j' with j' | i' | i' <;> simp [bipartiteSymbol]
  · simp [hxy, Ne.symm hxy]

/-! ### The pairing matrix of the bonds -/

/-- The matrix of the state of the bonds, in all virtual modes. -/
def torusBondMatrix (L : ℕ) [NeZero L] :
    Matrix ((Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) ⊕ (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ))
      ((Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) ⊕ (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ)) ℂ :=
  (blockDiagonal' (bondMatrix (L := L))).submatrix (linkEquiv _ _).symm (linkEquiv _ _).symm

theorem torusBondMatrix_inl_inr (e e' : (ZMod L × ZMod L) × Bool) (σ τ : ℤˣ) :
    torusBondMatrix L (.inl ⟨e, σ⟩) (.inr ⟨e', τ⟩) =
      if e = e' then if σ = τ then (if e.2 then 1 else -1 : ℂ) else 0 else 0 := by
  change blockDiagonal' (bondMatrix (L := L)) ⟨e, .inl σ⟩ ⟨e', .inr τ⟩ = _
  by_cases h : e = e'
  · subst h
    rw [blockDiagonal'_apply_eq, bondMatrix_inl_inr, ite_eq_left rfl]
  · rw [blockDiagonal'_apply_ne _ _ _ h, ite_eq_right h]

theorem torusBondMatrix_inl_inl (i j : Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) :
    torusBondMatrix L (.inl i) (.inl j) = 0 := by
  obtain ⟨e, σ⟩ := i
  obtain ⟨e', τ⟩ := j
  change blockDiagonal' (bondMatrix (L := L)) ⟨e, .inl σ⟩ ⟨e', .inl τ⟩ = _
  by_cases h : e = e'
  · subst h
    rw [blockDiagonal'_apply_eq, bondMatrix_inl_inl]
  · exact blockDiagonal'_apply_ne _ _ _ h

theorem torusBondMatrix_inr (i : Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ)
    (b : (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ) ⊕ (Σ _ : (ZMod L × ZMod L) × Bool, ℤˣ)) :
    torusBondMatrix L (.inr i) b = 0 := by
  obtain ⟨e, σ⟩ := i
  obtain ⟨⟨e', j⟩, rfl⟩ := (linkEquiv _ _).surjective b
  rw [torusBondMatrix, submatrix_apply, Equiv.symm_apply_apply]
  change blockDiagonal' (bondMatrix (L := L)) ⟨e, .inr σ⟩ ⟨e', j⟩ = _
  by_cases h : e = e'
  · subst h
    rw [blockDiagonal'_apply_eq, bondMatrix_inr]
  · exact blockDiagonal'_apply_ne _ _ _ h

/-- The bonds in the relabelled modes: the legs `l` at `x + e₁` and `r` at `x`, and `u` at `x` and
`d` at `x + e₂`, as a function of the difference of the vertices. -/
def bondHop (z : ZMod L × ZMod L) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, if z = (1, 0) then 1 else 0, 0, 0;
     if z = (-1, 0) then -1 else 0, 0, 0, 0;
     0, 0, 0, if z = (0, -1) then 1 else 0;
     0, 0, if z = (0, 1) then -1 else 0, 0]

theorem torusBondMatrix_legMode (x y : ZMod L × ZMod L) (i j : Fin 4) (σ τ : ℤˣ) :
    (torusBondMatrix L - (torusBondMatrix L)ᵀ) (legMode x i σ) (legMode y j τ) =
      if σ = τ then bondHop (x - y) i j else 0 := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  rw [Matrix.sub_apply, transpose_apply]
  have h1 : ∀ a b : ZMod L, a - b = 1 ↔ b = a - 1 := fun a b ↦
    ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩
  have h2 : ∀ a b : ZMod L, a - b = -1 ↔ a = b - 1 := fun a b ↦
    ⟨fun h ↦ by rw [sub_eq_iff_eq_add'.mp h, sub_eq_add_neg], fun h ↦ by
      rw [h, sub_right_comm, sub_self, zero_sub]⟩
  fin_cases i <;> fin_cases j <;>
    simp [legMode, bondHop, torusBondMatrix_inl_inr, torusBondMatrix_inl_inl, torusBondMatrix_inr,
      Prod.ext_iff, h1, h2, sub_eq_zero] <;>
    grind

omit [NeZero L] in
/-- The signs of the two ends of a bond agree in the relabelled modes when the staggering sign
changes along every link. -/
theorem sign_eq_of_bondHop_ne_zero {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) {x y : ZMod L × ZMod L} {i j : Fin 4}
    (h : bondHop (x - y) i j ≠ 0) : s x * legSign i = s y * legSign j := by
  have h3 : ∀ z, y = x + z → y + -z = x := fun z hz ↦ by rw [hz, add_neg_cancel_right]
  obtain ⟨z, rfl⟩ : ∃ z, x = y + z := ⟨x - y, (add_sub_cancel y x).symm⟩
  rw [add_sub_cancel_left] at h
  have h4 : ∀ x, s (x + (-1, 0)) = -s x := fun x ↦ by
    have h5 := h₁ (x + (-1, 0))
    rw [add_assoc, show ((-1, 0) : ZMod L × ZMod L) + (1, 0) = 0 by simp, add_zero] at h5
    rw [h5, neg_neg]
  have h5 : ∀ x, s (x + (0, -1)) = -s x := fun x ↦ by
    have h5 := h₂ (x + (0, -1))
    rw [add_assoc, show ((0, -1) : ZMod L × ZMod L) + (0, 1) = 0 by simp, add_zero] at h5
    rw [h5, neg_neg]
  have h6 : ∀ {p : Prop} [Decidable p] {c : ℂ}, (if p then c else 0) ≠ 0 → p := fun h ↦
    by_contra fun hp ↦ h (ite_eq_right hp)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (obtain rfl := h6 h; simp [legSign, h₁, h₂, h4, h5])

/-- **In the relabelled modes the pairing of the bonds is translation invariant** and pairs the
modes `a` among themselves and the modes `b` among themselves. Source: arXiv:1507.08837, lines
2357–2384. -/
theorem torusBondMatrix_submatrix {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) (x y : ZMod L × ZMod L) (j j' : Fin 4 ⊕ Fin 4) :
    (torusBondMatrix L - (torusBondMatrix L)ᵀ).submatrix (virtualModes s) (virtualModes s)
        (x, j) (y, j') =
      fromBlocks (bondHop (x - y)) 0 0 (bondHop (x - y)) j j' := by
  have h0 : ∀ t : ℤˣ, t ≠ -t := by decide
  have h0' : ∀ t : ℤˣ, -t ≠ t := by decide
  rcases j with i | i <;> rcases j' with i' | i' <;>
    simp only [submatrix_apply, virtualModes, Equiv.coe_fn_mk, torusBondMatrix_legMode,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply] <;>
    by_cases h : bondHop (x - y) i i' = 0 <;>
    first
    | (simp [h]; done)
    | (rw [sign_eq_of_bondHop_ne_zero h₁ h₂ h]; simp [h0, h0'])

theorem isBlockCirculant_torusBondMatrix {s : ZMod L × ZMod L → ℤˣ}
    (h₁ : ∀ x, s (x + (1, 0)) = -s x) (h₂ : ∀ x, s (x + (0, 1)) = -s x) :
    ((torusBondMatrix L - (torusBondMatrix L)ᵀ).submatrix (virtualModes s)
      (virtualModes s)).IsBlockCirculant := fun z x y i j ↦ by
  rw [torusBondMatrix_submatrix h₁ h₂, torusBondMatrix_submatrix h₁ h₂, add_sub_add_left_eq_sub]

/-- **The matrix `S(χ)`** of the bonds at the momentum `χ`, with `χ(e₁) = e^{ik₁}` and
`χ(e₂) = e^{ik₂}`. Source: arXiv:1507.08837, lines 2357–2384. -/
def bondMomentum (χ : AddChar (ZMod L × ZMod L) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -χ (-1, 0), 0, 0;
     χ (1, 0), 0, 0, 0;
     0, 0, 0, -χ (0, 1);
     0, 0, χ (0, -1), 0]

theorem bondSymbol_torusBondMatrix {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    bondSymbol (virtualModes s) (torusBondMatrix L) χ =
      fromBlocks (bondMomentum χ)ᴴ 0 0 (bondMomentum χ)ᴴ := by
  have h : ∀ i i' : Fin 4, ∑ x, χ (-x) * bondHop (x - 0) i i' = (bondMomentum χ)ᴴ i i' := by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [bondHop, bondMomentum, mul_ite, AddChar.star_apply_eq]
  ext j j'
  rw [bondSymbol, symbol_apply]
  simp only [torusBondMatrix_submatrix h₁ h₂]
  rcases j with i | i <;> rcases j' with i' | i' <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, h,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

/-! ### The functions `α` and `β` -/

/-- **The matrix `N(χ) = τᵀ S(χ) τ - S(χ)`** of the virtual modes at the momentum `χ`. -/
def virtualMomentum (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (virtualBlock T)ᵀ * bondMomentum χ * virtualBlock T - bondMomentum χ

/-- **The function `α(k) = det N(k)`** of the staggered state. Source: arXiv:1507.08837,
`BCSnnormd`, lines 962–968, and lines 2572–2594. -/
def alpha (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) : ℂ :=
  (virtualMomentum T χ).det

/-- **The function `β(k) = u adj(N(-k)) uᵀ`** of the staggered state, with `u` the row of the matter
mode in `T`. Source: arXiv:1507.08837, `BCSnnormd`, lines 962–968, and lines 2596–2615. -/
def beta (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) : ℂ :=
  T 0 ⬝ᵥ (virtualMomentum T (-χ)).adjugate *ᵥ T 0

omit [NeZero L] in
theorem apply_mul_apply_neg (χ : AddChar (ZMod L × ZMod L) ℂ) (x : ZMod L × ZMod L) :
    χ x * χ (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

omit [NeZero L] in
theorem bondMomentum_mul_self (χ : AddChar (ZMod L × ZMod L) ℂ) :
    bondMomentum χ * -bondMomentum χ = 1 := by
  have h1 := apply_mul_apply_neg χ (1, 0)
  have h2 := apply_mul_apply_neg χ (0, 1)
  rw [Prod.neg_mk, neg_zero] at h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bondMomentum, Matrix.mul_apply, Fin.sum_univ_four, h1, h2, mul_comm (χ (-1, 0)),
      mul_comm (χ (0, -1))]

/-- The determinant of a `4 × 4` matrix, by its `2 × 2` minors. -/
theorem det_four {R : Type*} [CommRing R] (N : Matrix (Fin 4) (Fin 4) R) :
    N.det = (N 0 0 * N 1 1 - N 0 1 * N 1 0) * (N 2 2 * N 3 3 - N 2 3 * N 3 2) -
      (N 0 0 * N 1 2 - N 0 2 * N 1 0) * (N 2 1 * N 3 3 - N 2 3 * N 3 1) +
      (N 0 0 * N 1 3 - N 0 3 * N 1 0) * (N 2 1 * N 3 2 - N 2 2 * N 3 1) +
      (N 0 1 * N 1 2 - N 0 2 * N 1 1) * (N 2 0 * N 3 3 - N 2 3 * N 3 0) -
      (N 0 1 * N 1 3 - N 0 3 * N 1 1) * (N 2 0 * N 3 2 - N 2 2 * N 3 0) +
      (N 0 2 * N 1 3 - N 0 3 * N 1 2) * (N 2 0 * N 3 1 - N 2 1 * N 3 0) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_succ_row_zero, Fin.succAbove]
  ring

omit [NeZero L] in
theorem det_bondMomentum (χ : AddChar (ZMod L × ZMod L) ℂ) : (bondMomentum χ).det = 1 := by
  have h1 := apply_mul_apply_neg χ (1, 0)
  have h2 := apply_mul_apply_neg χ (0, 1)
  rw [Prod.neg_mk, neg_zero] at h1 h2
  rw [det_four]
  simp only [bondMomentum, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  linear_combination (χ (0, 1) * χ (0, -1)) * h1 + h2

theorem siteSymbol_torusVertexMatrix (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) :
    siteSymbol (matterModes L) (virtualModes s) (torusVertexMatrix s T) χ =
      bipartiteSymbol (matterRow T) (virtualBlock T) := by
  rw [siteSymbol, torusVertexMatrix_submatrix, symbol_one_kronecker]

omit [NeZero L] in
theorem isBlockCirculant_torusVertexMatrix (s : ZMod L × ZMod L → ℤˣ)
    (T : Matrix (Fin 5) (Fin 4) ℂ) :
    ((torusVertexMatrix s T - (torusVertexMatrix s T)ᵀ).submatrix
        (sumModes (matterModes L) (virtualModes s))
        (sumModes (matterModes L) (virtualModes s))).IsBlockCirculant := by
  rw [torusVertexMatrix_submatrix]
  exact IsBlockCirculant.one_kronecker _

section

variable {s : ZMod L × ZMod L → ℤˣ} (h₁ : ∀ x, s (x + (1, 0)) = -s x)
  (h₂ : ∀ x, s (x + (0, 1)) = -s x)

include h₁ h₂

theorem contractAlpha_eq_alpha (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) :
    contractAlpha (matterModes L) (virtualModes s) (torusBondMatrix L) (torusVertexMatrix s T) χ =
      alpha T χ := by
  rw [contractAlpha, bondSymbol_torusBondMatrix h₁ h₂, siteSymbol_torusVertexMatrix,
    bcsAlpha_bipartite (ρ := -bondMomentum χ)
      (by rw [conjTranspose_conjTranspose, bondMomentum_mul_self]),
    conjTranspose_conjTranspose, det_bondMomentum, one_mul, alpha, virtualMomentum, sub_eq_neg_add]

theorem contractBeta_eq_beta (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) :
    contractBeta (matterModes L) (virtualModes s) (torusBondMatrix L) (torusVertexMatrix s T) χ =
      beta T χ := by
  rw [contractBeta, bondSymbol_torusBondMatrix h₁ h₂, siteSymbol_torusVertexMatrix,
    siteSymbol_torusVertexMatrix, bcsBeta_bipartite (ρ := -bondMomentum (-χ))
      (by rw [conjTranspose_conjTranspose, bondMomentum_mul_self]),
    conjTranspose_conjTranspose, det_bondMomentum, one_smul, beta, virtualMomentum, sub_eq_neg_add,
    Matrix.mul_assoc]
  rfl

end

/-! ### The unpaired momenta -/

/-- The Pfaffian of an antisymmetric `4 × 4` matrix. -/
def pfaffianFour (N : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2

theorem pfaffianFour_sq {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : Nᵀ = -N) :
    pfaffianFour N ^ 2 = N.det := by
  have h : ∀ i j, N j i = -N i j := fun i j ↦ congrFun₂ hN i j
  have h0 : ∀ i, N i i = 0 := fun i ↦ self_eq_neg.mp (h i i)
  rw [det_four, pfaffianFour, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3, h0, h0, h0, h0]
  ring

/-- **The function `α̃(k₀)`** of an unpaired momentum, a square root of `α(k₀)`. Source:
arXiv:1507.08837, `BCSnnormd` and Statement `th:unpaired`, lines 962–968 and 1031–1036. -/
def alphaUnpaired (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) : ℂ :=
  χ (1, 0) * χ (0, 1) * pfaffianFour (virtualMomentum T χ)

omit [NeZero L] in
theorem virtualMomentum_transpose_of_neg_eq (T : Matrix (Fin 5) (Fin 4) ℂ)
    {χ : AddChar (ZMod L × ZMod L) ℂ} (hχ : -χ = χ) :
    (virtualMomentum T χ)ᵀ = -virtualMomentum T χ := by
  have h : (bondMomentum χ)ᵀ = -bondMomentum χ := by
    have h1 : χ (-1, 0) = χ (1, 0) := by
      conv_rhs => rw [← hχ, AddChar.neg_apply, Prod.neg_mk, neg_zero]
    have h2 : χ (0, -1) = χ (0, 1) := by
      conv_rhs => rw [← hχ, AddChar.neg_apply, Prod.neg_mk, neg_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bondMomentum, h1, h2]
  rw [virtualMomentum, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, h,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_sub_neg, neg_sub]

omit [NeZero L] in
private theorem sq_apply_of_neg_eq {χ : AddChar (ZMod L × ZMod L) ℂ} (hχ : -χ = χ)
    (x : ZMod L × ZMod L) : χ x ^ 2 = 1 := by
  have h := apply_mul_apply_neg χ x
  rwa [← AddChar.neg_apply, hχ, ← pow_two] at h

omit [NeZero L] in
/-- **`α̃(k₀)² = α(k₀)`.** Source: arXiv:1507.08837, Statement `th:unpaired`, lines 1031–1045. -/
theorem alphaUnpaired_sq (T : Matrix (Fin 5) (Fin 4) ℂ) {χ : AddChar (ZMod L × ZMod L) ℂ}
    (hχ : -χ = χ) : alphaUnpaired T χ ^ 2 = alpha T χ := by
  rw [alphaUnpaired, mul_pow, mul_pow, sq_apply_of_neg_eq hχ, sq_apply_of_neg_eq hχ, one_mul,
    one_mul, pfaffianFour_sq (virtualMomentum_transpose_of_neg_eq T hχ), alpha]

omit [NeZero L] in
private theorem virtualMomentum_smul (a : ℂ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) :
    virtualMomentum (a • T) χ =
      a ^ 2 • ((virtualBlock T)ᵀ * bondMomentum χ * virtualBlock T) - bondMomentum χ := by
  rw [virtualMomentum, show virtualBlock (a • T) = a • virtualBlock T from rfl, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

omit [NeZero L] in
private theorem continuous_alphaUnpaired (T : Matrix (Fin 5) (Fin 4) ℂ)
    (χ : AddChar (ZMod L × ZMod L) ℂ) :
    Continuous fun a : ℂ ↦ alphaUnpaired (a ^ 2 • T) χ := by
  suffices h : ∀ (c : ℂ) (B C : Matrix (Fin 4) (Fin 4) ℂ),
      Continuous fun a : ℂ ↦ c * pfaffianFour ((a ^ 2) ^ 2 • B - C) by
    simp only [alphaUnpaired, virtualMomentum_smul]
    exact h _ _ _
  intro c B C
  have he (i j : Fin 4) : Continuous fun a : ℂ ↦ ((a ^ 2) ^ 2 • B - C) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((continuous_id.pow 2).pow 2).mul continuous_const).sub continuous_const
  exact continuous_const.mul ((((he 0 1).mul (he 2 3)).sub
    ((he 0 2).mul (he 1 3))).add ((he 0 3).mul (he 1 2)))

omit [NeZero L] in
private theorem alphaUnpaired_zero {χ : AddChar (ZMod L × ZMod L) ℂ} (hχ : -χ = χ) :
    alphaUnpaired (0 : Matrix (Fin 5) (Fin 4) ℂ) χ = 1 := by
  have h := virtualMomentum_smul 0 (0 : Matrix (Fin 5) (Fin 4) ℂ) χ
  rw [smul_zero, zero_pow two_ne_zero, zero_smul, zero_sub] at h
  have h1 : χ (-1, 0) = χ (1, 0) := by
    conv_rhs => rw [← hχ, AddChar.neg_apply, Prod.neg_mk, neg_zero]
  have h2 := sq_apply_of_neg_eq hχ (1, 0)
  have h3 := sq_apply_of_neg_eq hχ (0, 1)
  rw [alphaUnpaired, h, pfaffianFour]
  simp only [bondMomentum, Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val, h1]
  linear_combination χ (0, 1) ^ 2 * h2 + h3

/-! ### The state -/

variable {s : ZMod L × ZMod L → ℤˣ}

/-- The state without gauge field, with the virtual modes projected onto their vacuum, is a
contraction of two pairing states. -/
theorem state_projectedState_one (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    (state s T).projectedState 1 =
      prodVec (contract (gaussianState (torusBondMatrix L))
        (gaussianState (torusVertexMatrix s T))) 1 := by
  have h : ∀ e, gaugedBond (fun _ ↦ CircleIrreps.chargeRep fun σ : ℤˣ ↦ (σ : ℤ))
      (bondMatrix (L := L)) 1 e = bondMatrix e := fun e ↦ by
    rw [gaugedBond, Pi.one_apply, inv_one, map_one, conjTranspose_one, fromBlocks_one,
      transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h1 : (state s T).projectedState 1 =
      prodVec (contract (bondState (gaugedBond (fun _ ↦ CircleIrreps.chargeRep fun σ : ℤˣ ↦ (σ : ℤ))
        (bondMatrix (L := L)) 1)) (vertexState (squareTorus L) (vertexMatrix s T))) 1 := by
    delta state GaugedU1.gaussian
    exact gaussian_projectedState 1
  rw [h1, bondState, funext h]
  rfl

/-- **The staggered state is a state of BCS type, for every matrix `T`** (source `BCSnnormd`): on a
torus with staggering signs that change along every link,
`|ψ(T)⟩ = ∏_{-k₀ = k₀} α̃(k₀) ∏_{k ∈ Q} (α(k) + β(k) ψ†_k ψ†_{-k}) |Ω⟩`, where `Q` contains one
momentum of every pair `±k`, `α = det N`, `β(k) = u adj(N(-k)) uᵀ` and `α̃` is the Pfaffian of `N`
up to a sign. The virtual modes are in their vacuum. Nothing is assumed on `α`. Source:
arXiv:1507.08837, lines 905–1037 and 2325–2400. -/
theorem projectedState_eq_bcsState (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) (T : Matrix (Fin 5) (Fin 4) ℂ)
    {Q : Finset (AddChar (ZMod L × ZMod L) ℂ)}
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) :
    (state s T).projectedState 1 =
      prodVec ((∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T χ) •
        bcsState (momentumModes (matterModes L)) (- ·) (alpha T) (beta T) Q 1) 1 := by
  have h3 : ∀ a : ℂ, torusVertexMatrix s (a • T) = a • torusVertexMatrix s T := fun a ↦ by
    ext i j
    rw [Matrix.smul_apply, torusVertexMatrix_apply, torusVertexMatrix_apply]
    simp [pairMatrix, Matrix.smul_mul, Matrix.mul_smul]
  have h4 := contract_eq_prod_smul_bcsState (e := matterModes L) (f := virtualModes s)
    (isBlockCirculant_torusVertexMatrix s T) (isBlockCirculant_torusBondMatrix h₁ h₂) hQ hQ'
    (r := fun χ a ↦ alphaUnpaired (a ^ 2 • T) χ) (fun χ _ ↦ continuous_alphaUnpaired T χ)
    (fun χ hχ ↦ by rw [zero_pow two_ne_zero, zero_smul, alphaUnpaired_zero hχ])
    (fun χ hχ a ↦ by rw [← h3, contractAlpha_eq_alpha h₁ h₂, alphaUnpaired_sq _ hχ])
  rw [state_projectedState_one, h4, funext (contractAlpha_eq_alpha h₁ h₂ T),
    funext (contractBeta_eq_beta h₁ h₂ T)]
  simp only [one_pow, one_smul]

omit [NeZero L] in
theorem stagger_add_e₁ (hL : 2 ∣ L) (x : ZMod L × ZMod L) :
    stagger hL (x + (1, 0)) = -stagger hL x := by
  rw [stagger_add, stagger, add_zero, map_one, ite_eq_right one_ne_zero, neg_one_mul]

omit [NeZero L] in
theorem stagger_add_e₂ (hL : 2 ∣ L) (x : ZMod L × ZMod L) :
    stagger hL (x + (0, 1)) = -stagger hL x := by
  rw [stagger_add, stagger, zero_add, map_one, ite_eq_right one_ne_zero, neg_one_mul]

end StaggeredU1

end FermionicPEPS

end LGT
