/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.PairingTransport
import LGTLean.States.PEPS.Fermionic.GaussianAbelian
import LGTLean.States.PEPS.Fermionic.Symmetry
import QICLean.Algebra.Matrix.MonomialMatrix

/-!
# Symmetries of Gaussian fermionic projected entangled pair states

Let `φ` be an isomorphism of lattices and `W` a unitary change of modes that lies over `φ`: it
maps the modes of a vertex to the modes of its image and those of an end of a link to those of the
corresponding end of its image (`LGT.FermionicPEPS.LiesOver`). Then `(φ, α, W)` is a symmetry of
the Gaussian states with matrices `T`, `B` and `T'`, `B'` as soon as

* `N_x (T(x) - T(x)ᵀ) N_xᵀ = T'(φx) - T'(φx)ᵀ` for the block `N_x` of `W` from the modes at `x` to
  those at `φ x`,
* `N_e (B(e) - B(e)ᵀ) N_eᵀ = B'(φe) - B'(φe)ᵀ` for the block of the link `e`, and
* `W` intertwines the representations of the gauge group on the virtual modes at the sources of
  the links, through `α`

(`LGT.FermionicPEPS.isSymmetry_gaussian`). The scalars of the symmetry are `1`.

If the gauge group acts by phases and `W` permutes the modes with phases,
`Λ(W) a†_i Λ(W)⁻¹ = η_i a†_{πi}`, the conditions are
`T'_{πi,πj} - T'_{πj,πi} = η_i η_j (T_{ij} - T_{ji})`, the same for `B`, and that the mode `πi`
has the phase of `i` (`LGT.FermionicPEPS.isSymmetry_gaussian_monomial`). The
rotations, translations and charge conjugations of arXiv:1507.08837 are of this form.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 184–265 and
460–535.

## Main definitions

* `LGT.FermionicPEPS.modeEnd` — the end of a link at which a virtual mode sits.
* `LGT.FermionicPEPS.LiesOver` — a change of modes over an isomorphism of lattices.
-/

open Matrix

noncomputable section

namespace LGT

namespace Lattice.Iso

variable {V E V' E' : Type*} {Λ : Lattice V E} {Λ' : Lattice V' E'}

/-- The action of an isomorphism of lattices on the ends of the links, `(e, false)` the source and
`(e, true)` the target of `e`: a reversed link has its ends exchanged. -/
def endMap (φ : Λ.Iso Λ') (p : E × Bool) : E' × Bool :=
  (φ.link p.1, xor p.2 (φ.rev p.1))

theorem injective_endMap (φ : Λ.Iso Λ') : Function.Injective φ.endMap := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  obtain rfl : e = e' := φ.link.injective (congrArg Prod.fst h)
  have h2 : xor b (φ.rev e) = xor b' (φ.rev e) := congrArg Prod.snd h
  refine Prod.ext rfl ?_
  cases b <;> cases b' <;> cases h : φ.rev e <;> simp_all

end Lattice.Iso

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} {n : V → Type*} {r s : E → Type*} {Λ Λ' : Lattice V E}

/-- The end of a link at which a virtual mode sits: `(e, false)` for the modes at the source of
`e`, `(e, true)` for those at its target, and none for the physical modes. -/
def modeEnd : Mode n r s → Option (E × Bool)
  | .inl _ => none
  | .inr (.inl i) => some (i.1, false)
  | .inr (.inr i) => some (i.1, true)

theorem modeLink_eq_map_modeEnd (i : Mode n r s) : modeLink i = (modeEnd i).map Prod.fst := by
  rcases i with i | i | i <;> rfl

/-- **A change of modes over an isomorphism of lattices**: it maps the modes of a vertex to those
of its image, physical modes to physical modes, and the virtual modes of an end of a link to those
of the corresponding end of its image. Source: arXiv:1507.08837, lines 201–216 and 460–477. -/
def LiesOver (φ : Λ.Iso Λ') (W : Matrix (Mode n r s) (Mode n r s) ℂ) : Prop :=
  ∀ i j, W i j ≠ 0 →
    modeVertex Λ' i = φ.vertex (modeVertex Λ j) ∧ modeEnd i = (modeEnd j).map φ.endMap

variable {φ : Λ.Iso Λ'} {W : Matrix (Mode n r s) (Mode n r s) ℂ}

theorem LiesOver.mem_vertexModes_iff (hW : LiesOver φ W) {i j : Mode n r s} (h : W i j ≠ 0)
    (x : V) : i ∈ vertexModes Λ' (φ.vertex x) ↔ j ∈ vertexModes Λ x := by
  change modeVertex Λ' i = _ ↔ modeVertex Λ j = x
  rw [(hW i j h).1, φ.vertex.apply_eq_iff_eq]

theorem LiesOver.mem_linkModes_iff (hW : LiesOver φ W) {i j : Mode n r s} (h : W i j ≠ 0)
    (e : E) : i ∈ linkModes (φ.link e) ↔ j ∈ linkModes e := by
  change modeLink i = some _ ↔ modeLink j = some e
  have h1 : modeLink i = (modeLink j).map φ.link := by
    rw [modeLink_eq_map_modeEnd, (hW i j h).2, modeLink_eq_map_modeEnd, Option.map_map,
      Option.map_map]
    rfl
  rw [h1, ← Option.map_some, (Option.map_injective φ.link.injective).eq_iff]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G G' : Type*} [Group G] [Group G']

section General

variable {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ} {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ}
  {Din : ∀ e, G →* Matrix (s e) (s e) ℂ} {Dm' : ∀ x, G' →* Matrix (n x) (n x) ℂ}
  {Dout' : ∀ e, G' →* Matrix (r e) (r e) ℂ} {Din' : ∀ e, G' →* Matrix (s e) (s e) ℂ}
  {α : G →* G'}
  {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
  {T' : ∀ x, Matrix (VertexMode n r s Λ' x) (VertexMode n r s Λ' x) ℂ}
  {B B' : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}

/-- **Symmetries of Gaussian fermionic projected entangled pair states**: a unitary change of
modes over an isomorphism of lattices that carries the antisymmetric parts of the matrices of the
vertices and of the links to each other and intertwines the gauge actions. Source:
arXiv:1507.08837, lines 460–535. -/
theorem isSymmetry_gaussian (hU : Wᴴ * W = 1) (hW : LiesOver φ W)
    (hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ)
    (hT' : ∀ x g, vertexRep Λ' Dm' Dout' Din' x g * (T' x - (T' x)ᵀ) *
      (vertexRep Λ' Dm' Dout' Din' x g)ᵀ = T' x - (T' x)ᵀ)
    (hB' : ∀ e g, (linkRep Dout' Din' e g)ᴴ * (B' e - (B' e)ᵀ) *
      (linkRep Dout' Din' e g).map star = B' e - (B' e)ᵀ)
    (hTT : ∀ x, W.submatrix (Subtype.val : VertexMode n r s Λ' (φ.vertex x) → _)
        (Subtype.val : VertexMode n r s Λ x → _) * (T x - (T x)ᵀ) *
      (W.submatrix Subtype.val Subtype.val)ᵀ = T' (φ.vertex x) - (T' (φ.vertex x))ᵀ)
    (hBB : ∀ e, W.submatrix (linkIncl (φ.link e)) (linkIncl e) * (B e - (B e)ᵀ) *
      (W.submatrix (linkIncl (φ.link e)) (linkIncl e))ᵀ = B' (φ.link e) - (B' (φ.link e))ᵀ)
    (hG : ∀ e h, W * localMatrix (endMatrix n r s Dout Din false e h) =
      localMatrix (endMatrix n r s Dout' Din' (φ.rev e) (φ.link e) (α h)) * W) :
    IsSymmetry φ α (gaussian T B hT hB) (gaussian T' B' hT' hB') W (fun _ ↦ 1) fun _ ↦ 1 where
  vertex x := by
    rw [one_smul]
    refine secondQ_mul_exp_pairingOf Subtype.val_injective (fun i p h ↦ ?_) (hTT x)
    rw [range_val_vertexMode]
    exact (hW.mem_vertexModes_iff h x).mpr p.property
  link e := by
    rw [one_smul]
    have h := secondQ_mul_bond hU (injective_linkIncl (n := n) (φ.link e)) (a := linkIncl e)
      (fun i j h ↦ by
        rw [range_linkIncl, range_linkIncl]
        exact hW.mem_linkModes_iff h e) (hBB e)
    rw [range_linkIncl, range_linkIncl] at h
    exact h
  gauge := hG

end General

/-! ### Permutations of the modes with phases -/

section Monomial

omit [Fintype V] [Fintype E] [∀ x, Fintype (n x)] [∀ e, Fintype (r e)] [∀ e, Fintype (s e)] in
/-- A permutation of the modes with phases lies over an isomorphism of lattices as soon as the
permutation does. -/
theorem liesOver_monomial {π : Equiv.Perm (Mode n r s)} {η : Mode n r s → ℂ}
    (hv : ∀ i, modeVertex Λ' (π i) = φ.vertex (modeVertex Λ i))
    (he : ∀ i, modeEnd (π i) = (modeEnd i).map φ.endMap) : LiesOver φ (monomial π η) := by
  intro i j h
  have hi : i = π j := by
    by_contra hne
    exact h (monomial_apply_of_ne π η hne)
  subst hi
  exact ⟨hv j, he j⟩

/-- The congruence of a matrix by a block of a monomial matrix. -/
private theorem monomial_congr {l ι ι' : Type*} [DecidableEq l] [Fintype ι] {π : Equiv.Perm l}
    {η : l → ℂ} {a : ι → l} {a' : ι' → l} (ha : Function.Injective a)
    (hπ : ∀ i', ∃ i, π (a i) = a' i') {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
    (h : ∀ i j i' j', a' i' = π (a i) → a' j' = π (a j) →
      A' i' j' - A' j' i' = η (a i) * η (a j) * (A i j - A j i)) :
    (monomial π η).submatrix a' a * (A - Aᵀ) * ((monomial π η).submatrix a' a)ᵀ =
      A' - A'ᵀ := by
  classical
  ext i' j'
  obtain ⟨i, hi⟩ := hπ i'
  obtain ⟨j, hj⟩ := hπ j'
  have h1 : ∀ k, (monomial π η).submatrix a' a i' k = if k = i then η (a i) else 0 := fun k ↦ by
    rw [submatrix_apply, ← hi, monomial_apply]
    by_cases hk : k = i
    · simp [hk]
    · rw [ite_eq_right fun h ↦ hk (ha (π.injective h)).symm, ite_eq_right hk]
  have h2 : ∀ k, (monomial π η).submatrix a' a j' k = if k = j then η (a j) else 0 := fun k ↦ by
    rw [submatrix_apply, ← hj, monomial_apply]
    by_cases hk : k = j
    · simp [hk]
    · rw [ite_eq_right fun h ↦ hk (ha (π.injective h)).symm, ite_eq_right hk]
  rw [Matrix.sub_apply, transpose_apply, h i j i' j' hi.symm hj.symm, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, h1, h2, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply]
  ring

variable {p : ∀ x, n x → G →* Circle} {q : ∀ e, r e → G →* Circle} {q' : ∀ e, s e → G →* Circle}
  {p₂ : ∀ x, n x → G' →* Circle} {q₂ : ∀ e, r e → G' →* Circle} {q₂' : ∀ e, s e → G' →* Circle}
  {α : G →* G'}

/-- The gauge action at one end of a link by phases, as a diagonal matrix of all modes. -/
private theorem localMatrix_endMatrix_diagonalRep (b : Bool) (e : E)
    (h : G) :
    localMatrix (endMatrix n r s (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) b e h) =
      diagonal fun i ↦ if modeEnd i = some (e, b) then (modeChar p q q' i h : ℂ) else 1 := by
  have h1 : endMatrix n r s (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) b e h =
      (fun x ↦ diagonal fun _ ↦ 1,
        fun e' ↦ diagonal fun i ↦ if (e', false) = (e, b) then (q e' i h : ℂ) else 1,
        fun e' ↦ diagonal fun i ↦ if (e', true) = (e, b) then (q' e' i h : ℂ) else 1) := by
    cases b
    · refine Prod.ext (funext fun x ↦ diagonal_one.symm)
        (Prod.ext (funext fun e' ↦ ?_) (funext fun e' ↦ ?_))
      · by_cases he : e' = e
        · subst he
          simp [endMatrix, diagonalRep_apply]
        · simp [endMatrix, he]
      · simp [endMatrix]
    · refine Prod.ext (funext fun x ↦ diagonal_one.symm)
        (Prod.ext (funext fun e' ↦ ?_) (funext fun e' ↦ ?_))
      · simp [endMatrix]
      · by_cases he : e' = e
        · subst he
          simp [endMatrix, diagonalRep_apply]
        · simp [endMatrix, he]
  rw [h1]
  simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, blockDiagonal'_diagonal,
    fromBlocks_diagonal]
  congr 1
  funext i
  rcases i with i | i | i
  · simp [modeEnd]
  · simp only [Sum.elim_inr, Sum.elim_inl, modeEnd, Option.some_inj]
    rfl
  · simp only [Sum.elim_inr, modeEnd, Option.some_inj]
    rfl

/-- **Permutations of the modes with phases as symmetries**, for a gauge group that acts by
phases: the vertices and the links have to satisfy
`T'_{πi,πj} - T'_{πj,πi} = η_i η_j (T_{ij} - T_{ji})`, and the images of the virtual modes at the
source of a link have to carry the phase of these modes. Source: arXiv:1507.08837, lines 201–216,
460–535 and 615–642. -/
theorem isSymmetry_gaussian_monomial {π : Equiv.Perm (Mode n r s)} {η : Mode n r s → ℂ}
    (hη : ∀ i, star (η i) * η i = 1)
    (hv : ∀ i, modeVertex Λ' (π i) = φ.vertex (modeVertex Λ i))
    (he : ∀ i, modeEnd (π i) = (modeEnd i).map φ.endMap)
    (hπ : ∀ e i h, modeChar p₂ q₂ q₂' (π (Sum.inr (Sum.inl ⟨e, i⟩))) (α h) = q e i h)
    {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {T' : ∀ x, Matrix (VertexMode n r s Λ' x) (VertexMode n r s Λ' x) ℂ}
    {B B' : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    (hT : ∀ x g, vertexRep Λ (fun x ↦ diagonalRep (p x)) (fun e ↦ diagonalRep (q e))
        (fun e ↦ diagonalRep (q' e)) x g * (T x - (T x)ᵀ) *
      (vertexRep Λ (fun x ↦ diagonalRep (p x)) (fun e ↦ diagonalRep (q e))
        (fun e ↦ diagonalRep (q' e)) x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) e g)ᴴ *
        (B e - (B e)ᵀ) *
      (linkRep (fun e ↦ diagonalRep (q e)) (fun e ↦ diagonalRep (q' e)) e g).map star =
        B e - (B e)ᵀ)
    (hT' : ∀ x g, vertexRep Λ' (fun x ↦ diagonalRep (p₂ x)) (fun e ↦ diagonalRep (q₂ e))
        (fun e ↦ diagonalRep (q₂' e)) x g * (T' x - (T' x)ᵀ) *
      (vertexRep Λ' (fun x ↦ diagonalRep (p₂ x)) (fun e ↦ diagonalRep (q₂ e))
        (fun e ↦ diagonalRep (q₂' e)) x g)ᵀ = T' x - (T' x)ᵀ)
    (hB' : ∀ e g, (linkRep (fun e ↦ diagonalRep (q₂ e)) (fun e ↦ diagonalRep (q₂' e)) e g)ᴴ *
        (B' e - (B' e)ᵀ) *
      (linkRep (fun e ↦ diagonalRep (q₂ e)) (fun e ↦ diagonalRep (q₂' e)) e g).map star =
        B' e - (B' e)ᵀ)
    (hTT : ∀ x (i j : VertexMode n r s Λ x) (i' j' : VertexMode n r s Λ' (φ.vertex x)),
      i'.val = π i.val → j'.val = π j.val →
      T' _ i' j' - T' _ j' i' = η i.val * η j.val * (T x i j - T x j i))
    (hBB : ∀ e i j i' j', linkIncl (φ.link e) i' = π (linkIncl e i) →
      linkIncl (φ.link e) j' = π (linkIncl e j) →
      B' _ i' j' - B' _ j' i' = η (linkIncl e i) * η (linkIncl e j) * (B e i j - B e j i)) :
    IsSymmetry φ α (gaussian T B hT hB) (gaussian T' B' hT' hB') (monomial π η) (fun _ ↦ 1)
      fun _ ↦ 1 := by
  have hW := liesOver_monomial (η := η) hv he
  have hU : (monomial π η)ᴴ * monomial π η = 1 :=
    mem_unitaryGroup_iff'.mp (monomial_mem_unitaryGroup π η fun i ↦ hη i)
  have h0 : ∀ i, η i ≠ 0 := fun i h ↦ by simpa [h] using hη i
  have hne : ∀ i, monomial π η (π i) i ≠ 0 := fun i ↦ by rw [monomial_apply_perm]; exact h0 i
  refine isSymmetry_gaussian hU hW hT hB hT' hB' (fun x ↦ ?_) (fun e ↦ ?_) fun e h ↦ ?_
  · refine monomial_congr Subtype.val_injective (fun i' ↦ ⟨⟨π.symm i'.val, ?_⟩, ?_⟩) (hTT x)
    · refine (hW.mem_vertexModes_iff (hne _) x).mp ?_
      rw [Equiv.apply_symm_apply]
      exact i'.property
    · exact π.apply_symm_apply _
  · refine monomial_congr (injective_linkIncl e) (fun i' ↦ ?_) (hBB e)
    have h1 : π.symm (linkIncl (φ.link e) i') ∈ linkModes e := by
      refine (hW.mem_linkModes_iff (hne _) e).mp ?_
      rw [Equiv.apply_symm_apply]
      exact linkIncl_mem _ i'
    rw [← range_linkIncl] at h1
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩
  · rw [localMatrix_endMatrix_diagonalRep (p := p), localMatrix_endMatrix_diagonalRep (p := p₂)]
    ext i j
    rw [mul_diagonal, diagonal_mul, monomial_apply]
    by_cases hi : i = π j
    · subst hi
      rw [ite_eq_left rfl, mul_comm]
      congr 1
      have h1 : modeEnd (π j) = some (φ.link e, φ.rev e) ↔ modeEnd j = some (e, false) := by
        have h2 : (some (φ.link e, φ.rev e) : Option (E × Bool)) =
            (some (e, false)).map φ.endMap := by
          simp [Lattice.Iso.endMap]
        rw [he, h2, (Option.map_injective φ.injective_endMap).eq_iff]
      by_cases hj : modeEnd j = some (e, false)
      · rw [ite_eq_left hj, ite_eq_left (h1.mpr hj)]
        rcases j with j | ⟨e', j⟩ | ⟨e', j⟩
        · simp [modeEnd] at hj
        · exact congrArg _ (hπ e' j h).symm
        · simp [modeEnd] at hj
      · rw [ite_eq_right hj, ite_eq_right fun h' ↦ hj (h1.mp h')]
    · rw [ite_eq_right hi, zero_mul, mul_zero]

end Monomial

/-! ### The permutation of the modes of an isomorphism of lattices -/

section IsoModes

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {N M : Type*} (φ) (κ : E → Equiv.Perm M)

/-- **The permutation of the modes over an isomorphism of lattices** for the same modes at every
vertex and at every end of every link: the mode `m` at an end of `e` goes to the mode `κ e m` at the
corresponding end of `φ e`. Source: arXiv:1507.08837, `virtrot` (lines 465–477), for the
rotation. -/
def isoModes : Equiv.Perm (Mode (fun _ : V ↦ N) (fun _ : E ↦ M) fun _ : E ↦ M) where
  toFun
    | .inl ⟨x, i⟩ => .inl ⟨φ.vertex x, i⟩
    | .inr (.inl ⟨e, m⟩) =>
      if φ.rev e then .inr (.inr ⟨φ.link e, κ e m⟩) else .inr (.inl ⟨φ.link e, κ e m⟩)
    | .inr (.inr ⟨e, m⟩) =>
      if φ.rev e then .inr (.inl ⟨φ.link e, κ e m⟩) else .inr (.inr ⟨φ.link e, κ e m⟩)
  invFun
    | .inl ⟨x, i⟩ => .inl ⟨φ.vertex.symm x, i⟩
    | .inr (.inl ⟨e, m⟩) =>
      if φ.rev (φ.link.symm e) then .inr (.inr ⟨φ.link.symm e, (κ (φ.link.symm e)).symm m⟩)
      else .inr (.inl ⟨φ.link.symm e, (κ (φ.link.symm e)).symm m⟩)
    | .inr (.inr ⟨e, m⟩) =>
      if φ.rev (φ.link.symm e) then .inr (.inl ⟨φ.link.symm e, (κ (φ.link.symm e)).symm m⟩)
      else .inr (.inr ⟨φ.link.symm e, (κ (φ.link.symm e)).symm m⟩)
  left_inv := by
    rintro (⟨x, i⟩ | ⟨e, m⟩ | ⟨e, m⟩)
    · simp
    · cases h : φ.rev e <;> simp [h]
    · cases h : φ.rev e <;> simp [h]
  right_inv := by
    rintro (⟨x, i⟩ | ⟨e, m⟩ | ⟨e, m⟩)
    · simp
    · cases h : φ.rev (φ.link.symm e) <;> simp [h]
    · cases h : φ.rev (φ.link.symm e) <;> simp [h]

@[simp]
theorem isoModes_inl (x : V) (i : N) :
    isoModes φ κ (.inl ⟨x, i⟩) = .inl ⟨φ.vertex x, i⟩ :=
  rfl

theorem isoModes_out (e : E) (m : M) :
    isoModes (N := N) φ κ (.inr (.inl ⟨e, m⟩)) =
      if φ.rev e then .inr (.inr ⟨φ.link e, κ e m⟩) else .inr (.inl ⟨φ.link e, κ e m⟩) :=
  rfl

theorem isoModes_in (e : E) (m : M) :
    isoModes (N := N) φ κ (.inr (.inr ⟨e, m⟩)) =
      if φ.rev e then .inr (.inl ⟨φ.link e, κ e m⟩) else .inr (.inr ⟨φ.link e, κ e m⟩) :=
  rfl

theorem modeVertex_isoModes (i : Mode (fun _ : V ↦ N) (fun _ : E ↦ M) fun _ : E ↦ M) :
    modeVertex Λ' (isoModes φ κ i) = φ.vertex (modeVertex Λ i) := by
  rcases i with ⟨x, i⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rfl
  · rw [isoModes_out]
    cases h : φ.rev e
    · exact (φ.src_link e).trans (by rw [h]; rfl)
    · exact (φ.dst_link e).trans (by rw [h]; rfl)
  · rw [isoModes_in]
    cases h : φ.rev e
    · exact (φ.dst_link e).trans (by rw [h]; rfl)
    · exact (φ.src_link e).trans (by rw [h]; rfl)

theorem modeEnd_isoModes (i : Mode (fun _ : V ↦ N) (fun _ : E ↦ M) fun _ : E ↦ M) :
    modeEnd (isoModes φ κ i) = (modeEnd i).map φ.endMap := by
  rcases i with ⟨x, i⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · rfl
  · rw [isoModes_out]
    cases h : φ.rev e <;> simp [modeEnd, Lattice.Iso.endMap, h]
  · rw [isoModes_in]
    cases h : φ.rev e <;> simp [modeEnd, Lattice.Iso.endMap, h]

/-- The permutation of the physical modes over an isomorphism of lattices. -/
def isoPhysical (N : Type*) (φ : Λ.Iso Λ') : Equiv.Perm (Σ _ : V, N) where
  toFun i := ⟨φ.vertex i.1, i.2⟩
  invFun i := ⟨φ.vertex.symm i.1, i.2⟩
  left_inv i := by simp
  right_inv i := by simp

/-- The permutation of the modes over an isomorphism of lattices, with phases, does not mix the
physical modes with the virtual ones, and acts on the physical modes by the permutation of the
vertices. -/
theorem monomial_isoModes [DecidableEq V] [DecidableEq E] [DecidableEq N] [DecidableEq M]
    (η : Mode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ : E ↦ M) → ℂ) :
    monomial (isoModes φ κ) η = fromBlocks (monomial (isoPhysical N φ) (η ∘ Sum.inl)) 0 0
      (monomial (isoModes φ κ) η).toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks (monomial (isoModes φ κ) η)]
  congr 1
  · ext i j
    rw [toBlocks₁₁, of_apply, monomial_apply, monomial_apply]
    exact if_congr Sum.inl_injective.eq_iff rfl rfl
  · ext i (⟨e, j⟩ | ⟨e, j⟩)
    · refine monomial_apply_of_ne _ _ ?_
      rw [isoModes_out]
      cases φ.rev e <;> simp
    · refine monomial_apply_of_ne _ _ ?_
      rw [isoModes_in]
      cases φ.rev e <;> simp

end IsoModes

/-- A fourth root of `-1` has norm one. -/
theorem star_mul_self_of_pow_four {η : ℂ} (hη : η ^ 4 = -1) : star η * η = 1 := by
  have h : ‖η‖ = 1 := by
    have h1 : ‖η‖ ^ 4 = 1 := by rw [← norm_pow, hη, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

end FermionicPEPS

end LGT

end
