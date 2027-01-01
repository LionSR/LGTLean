/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.GaussianSymmetry
import LGTLean.States.PEPS.Fermionic.SymmetryCompact

/-!
# Lattice symmetries of Gaussian states with matrices on the modes of a site

Let `φ` be an isomorphism of lattices, which may reverse links, and let the modes at all vertices
and at all ends of links be the same. The isomorphism permutes the modes
(`LGT.FermionicPEPS.isoModes`). Combine this permutation with unitary matrices `K_x`, `K_e^out`,
`K_e^in` on the physical modes of the vertices and on the virtual modes of the two ends of the links
(`LGT.FermionicPEPS.isoMatrix`). This change of modes is a symmetry of Gaussian fermionic projected
entangled pair states as soon as

* `(K (T(x) - T(x)ᵀ) Kᵀ)_{ij} = (T'(φx) - T'(φx)ᵀ)_{φi, φj}` for the modes `i, j` at a vertex,
* the same holds for the matrices of the links, and
* `K_e^out` intertwines the representation of `g` at the source of `e` with that of `α(g)` at the
  corresponding end of `φ e`

(`LGT.FermionicPEPS.isSymmetry_gaussian_isoMatrix`). No commutativity of the gauge group is needed.
For the rotation of an `SU(2)` state the matrix of a reversed link is `ε`, which intertwines the
doublet with its contragredient; for `U(1)` the matrices permute the modes of opposite charges.

Such a change of modes does not mix the physical modes with the virtual ones
(`LGT.FermionicPEPS.isoMatrix_eq_fromBlocks`), so that its physical part acts on the states with the
virtual modes projected out.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `virtrot`, lines
493–502, for the rotation of an `SU(2)` state.

## Main definitions

* `LGT.FermionicPEPS.isoMatrix` — the change of modes.
* `LGT.FermionicPEPS.physicalIsoMatrix` — its part on the physical modes.

## Main results

* `LGT.FermionicPEPS.isSymmetry_gaussian_isoMatrix` — the criterion.
* `LGT.FermionicPEPS.IsSymmetry.secondQ_projectedState_isoMatrix`,
  `LGT.FermionicPEPS.IsSymmetry.latticeOp_projectedState_isoMatrix` — the action on the states with
  the virtual modes projected out, in a background field and for a compact gauge group.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} {Λ Λ' : Lattice V E} {N M : Type*}

/-- The families of matrices of the vertices and of the ends of the links, for the same modes
everywhere. -/
abbrev SiteMatrix (V E N M : Type*) : Type _ :=
  LocalMatrix (fun _ : V ↦ N) (fun _ : E ↦ M) fun _ : E ↦ M

/-- The modes, for the same modes everywhere. -/
abbrev SiteMode (V E N M : Type*) : Type _ :=
  Mode (fun _ : V ↦ N) (fun _ : E ↦ M) fun _ : E ↦ M

variable [DecidableEq V] [DecidableEq E]

section LocalMatrix

variable {n : V → Type*} {r s : E → Type*}
  [Fintype V] [Fintype E]
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]

private theorem eq_of_blockDiagonal'_ne_zero {o : Type*} [DecidableEq o] {m : o → Type*}
    {B : ∀ x, Matrix (m x) (m x) ℂ} {i j : Σ x, m x} (h : blockDiagonal' B i j ≠ 0) :
    i.1 = j.1 := by
  obtain ⟨x, i⟩ := i
  obtain ⟨y, j⟩ := j
  by_contra hne
  exact h (blockDiagonal'_apply_ne _ _ _ hne)

/-- A family of matrices of the sites does not mix the modes of different vertices or of different
ends of links. -/
theorem modeEnd_eq_of_localMatrix_ne_zero {K : LocalMatrix n r s} {i j : Mode n r s}
    (h : localMatrix K i j ≠ 0) (Λ : Lattice V E) :
    modeVertex Λ i = modeVertex Λ j ∧ modeEnd i = modeEnd j := by
  rcases i with i | i | i <;> rcases j with j | j | j
  · exact ⟨eq_of_blockDiagonal'_ne_zero h, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h
  · have h1 : i.1 = j.1 := eq_of_blockDiagonal'_ne_zero h
    exact ⟨congrArg Λ.src h1, congrArg (fun e ↦ some (e, false)) h1⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h
  · have h1 : i.1 = j.1 := eq_of_blockDiagonal'_ne_zero h
    exact ⟨congrArg Λ.dst h1, congrArg (fun e ↦ some (e, true)) h1⟩

end LocalMatrix

variable [Fintype V] [Fintype E] [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-- The permutation of the modes over an isomorphism of lattices, without a permutation of the modes
of a site. -/
abbrev siteModes (N M : Type*) (φ : Λ.Iso Λ') : Equiv.Perm (SiteMode V E N M) :=
  isoModes φ fun _ ↦ 1

/-- **The change of modes over an isomorphism of lattices with matrices on the modes of the
sites**: first the matrices `K`, then the permutation of the modes. -/
def isoMatrix (φ : Λ.Iso Λ') (K : SiteMatrix V E N M) :
    Matrix (SiteMode V E N M) (SiteMode V E N M) ℂ :=
  monomial (siteModes N M φ) (fun _ ↦ 1) * localMatrix K

theorem isoMatrix_apply_siteModes (φ : Λ.Iso Λ') (K : SiteMatrix V E N M)
    (i j : SiteMode V E N M) :
    isoMatrix φ K (siteModes N M φ i) j = localMatrix K i j := by
  rw [isoMatrix, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [monomial_apply_perm, one_mul]
  · intro k _ hk
    rw [monomial_apply_of_ne _ _ fun h ↦ hk ((siteModes N M φ).injective h).symm, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

theorem liesOver_isoMatrix (φ : Λ.Iso Λ') (K : SiteMatrix V E N M) :
    LiesOver φ (isoMatrix φ K) := by
  intro i j h
  obtain ⟨i, rfl⟩ := (siteModes N M φ).surjective i
  rw [isoMatrix_apply_siteModes] at h
  obtain ⟨h1, h2⟩ := modeEnd_eq_of_localMatrix_ne_zero h Λ
  rw [modeVertex_isoModes, modeEnd_isoModes, h1, h2]
  exact ⟨rfl, rfl⟩

theorem conjTranspose_isoMatrix_mul_self (φ : Λ.Iso Λ') {K : SiteMatrix V E N M}
    (hN : ∀ x, (K.1 x)ᴴ * K.1 x = 1) (hout : ∀ e, (K.2.1 e)ᴴ * K.2.1 e = 1)
    (hin : ∀ e, (K.2.2 e)ᴴ * K.2.2 e = 1) : (isoMatrix φ K)ᴴ * isoMatrix φ K = 1 := by
  have h1 : (monomial (siteModes N M φ) fun _ ↦ (1 : ℂ))ᴴ *
      monomial (siteModes N M φ) (fun _ ↦ (1 : ℂ)) = 1 :=
    mem_unitaryGroup_iff'.mp (monomial_mem_unitaryGroup _ _ fun _ ↦ by simp)
  have h2 : (localMatrix K)ᴴ = localMatrix
      (fun x ↦ (K.1 x)ᴴ, fun e ↦ (K.2.1 e)ᴴ, fun e ↦ (K.2.2 e)ᴴ) := by
    simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_conjTranspose,
      blockDiagonal'_conjTranspose, conjTranspose_zero]
  rw [isoMatrix, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (localMatrix K), h1,
    Matrix.one_mul, h2, ← map_mul, ← map_one localMatrix]
  exact congrArg localMatrix
    (Prod.ext (funext hN) (Prod.ext (funext hout) (funext hin)))

/-- **The change of modes does not mix the physical modes with the virtual ones**: on the physical
modes it is the permutation of the vertices, combined with the matrices `K_x`. -/
theorem isoMatrix_eq_fromBlocks (φ : Λ.Iso Λ') (K : SiteMatrix V E N M) :
    isoMatrix φ K =
      fromBlocks (monomial (isoPhysical N φ) (fun _ ↦ 1) * blockDiagonal' K.1) 0 0
        (isoMatrix φ K).toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks (isoMatrix φ K)]
  have h : isoMatrix φ K = fromBlocks
      (monomial (isoPhysical N φ) (fun _ ↦ 1) * blockDiagonal' K.1) 0 0
        ((monomial (siteModes N M φ) fun _ ↦ (1 : ℂ)).toBlocks₂₂ *
          fromBlocks (blockDiagonal' K.2.1) 0 0 (blockDiagonal' K.2.2)) := by
    rw [isoMatrix, monomial_isoModes, localMatrix]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₂]
    rfl
  have h1 := congrArg toBlocks₁₁ h
  have h2 := congrArg toBlocks₁₂ h
  have h3 := congrArg toBlocks₂₁ h
  rw [toBlocks_fromBlocks₁₁] at h1
  rw [toBlocks_fromBlocks₁₂] at h2
  rw [toBlocks_fromBlocks₂₁] at h3
  rw [h1, h2, h3]

/-- **The change of the physical modes** over an isomorphism of lattices, with matrices on the
modes of the vertices; the virtual modes are left alone. -/
def physicalIsoMatrix (φ : Λ.Iso Λ') (K : V → Matrix N N ℂ) :
    Matrix (SiteMode V E N M) (SiteMode V E N M) ℂ :=
  fromBlocks (monomial (isoPhysical N φ) (fun _ ↦ 1) * blockDiagonal' K) 0 0 1

omit [Fintype E] [Fintype M] in
/-- The change of the physical modes over the identity of the lattice, without matrices, is the
identity. -/
theorem physicalIsoMatrix_refl_one :
    physicalIsoMatrix (Lattice.Iso.refl Λ) (1 : V → Matrix N N ℂ) =
      (1 : Matrix (SiteMode V E N M) _ ℂ) := by
  have h : monomial (isoPhysical N (Lattice.Iso.refl Λ)) (fun _ ↦ (1 : ℂ)) = 1 := by
    ext i j
    rw [monomial_apply, Matrix.one_apply]
    rfl
  rw [physicalIsoMatrix, blockDiagonal'_one, Matrix.mul_one, h, fromBlocks_one]

section Action

variable {G G' : Type*} [Group G] [Group G']
  {Dm : ∀ _ : V, G →* Matrix N N ℂ} {Dout Din : ∀ _ : E, G →* Matrix M M ℂ}
  {Dm' : ∀ _ : V, G' →* Matrix N N ℂ} {Dout' Din' : ∀ _ : E, G' →* Matrix M M ℂ}

/-- **The action of a symmetry on the states in a background field with the virtual modes projected
out.** Source: arXiv:1607.08115, lines 512–520. -/
theorem IsSymmetry.secondQ_projectedState_isoMatrix {φ : Λ.Iso Λ'} {α : G →* G'}
    {T : FermionicPEPS Λ Dm Dout Din} {T' : FermionicPEPS Λ' Dm' Dout' Din'}
    {K : SiteMatrix V E N M}
    (h : IsSymmetry φ α T T' (isoMatrix φ K) (fun _ ↦ 1) fun _ ↦ 1) (g : E → G) :
    secondQ (physicalIsoMatrix φ K.1) (T.projectedState g) =
      T'.projectedState (φ.mapConfig α g) := by
  rw [isoMatrix_eq_fromBlocks] at h
  refine (h.secondQ_projectedState g).trans ?_
  rw [Finset.prod_const_one, Finset.prod_const_one, one_mul, one_smul]

/-- **The action of a symmetry on the gauged state** of a compact gauge group, with the virtual
modes projected out. Source: arXiv:1607.08115, lines 976–1026. -/
theorem IsSymmetry.latticeOp_projectedState_isoMatrix [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {φ : Λ.Iso Λ'} {α : G ≃ₜ* G} {Dm' : ∀ _ : V, G →* Matrix N N ℂ}
    {Dout' Din' : ∀ _ : E, G →* Matrix M M ℂ}
    {T : FermionicPEPS Λ Dm Dout Din} {T' : FermionicPEPS Λ' Dm' Dout' Din'}
    {K : SiteMatrix V E N M}
    (h : IsSymmetry φ (α.toMulEquiv : G →* G) T T' (isoMatrix φ K) (fun _ ↦ 1) fun _ ↦ 1)
    (hDout : ∀ e, Continuous (Dout e)) (hDout' : ∀ e, Continuous (Dout' e)) :
    latticeOp μ φ α (physicalIsoMatrix φ K.1)
        ((T.memLp_projectedState μ hDout 2).toLp T.projectedState) =
      (T'.memLp_projectedState μ hDout' 2).toLp T'.projectedState := by
  rw [isoMatrix_eq_fromBlocks] at h
  refine (h.latticeOp_projectedState μ hDout hDout').trans ?_
  rw [Finset.prod_const_one, Finset.prod_const_one, one_mul, one_smul]

end Action

/-! ### The conditions on the matrices of a Gaussian state -/

/-- The mode of the vertex `φ x` that corresponds to a mode of the vertex `x`. -/
def isoVertexMode (φ : Λ.Iso Λ') {x : V}
    (i : VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ x) :
    VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ' (φ.vertex x) :=
  ⟨siteModes N M φ i.val, (modeVertex_isoModes φ _ _).trans (congrArg φ.vertex i.property)⟩

/-- The virtual modes of a link among those of its image, exchanged if the link is reversed. -/
def isoLinkMode (φ : Λ.Iso Λ') (e : E) : M ⊕ M → M ⊕ M :=
  if φ.rev e then Sum.swap else id

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] in
theorem siteModes_linkIncl (φ : Λ.Iso Λ') (e : E) (i : M ⊕ M) :
    siteModes N M φ (linkIncl e i) = linkIncl (φ.link e) (isoLinkMode φ e i) := by
  rw [isoLinkMode]
  rcases i with i | i <;> cases h : φ.rev e <;>
    simp [linkIncl, isoModes_out, isoModes_in, h]

/-- The congruence by a block of the change of modes. -/
private theorem isoMatrix_congr {ι ι' : Type*} [Fintype ι] (φ : Λ.Iso Λ')
    (K : SiteMatrix V E N M) {a : ι → SiteMode V E N M} {a' : ι' → SiteMode V E N M}
    {σ : ι → ι'} (hσ : Function.Surjective σ) (ha : ∀ i, a' (σ i) = siteModes N M φ (a i))
    {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
    (h : (localMatrix K).submatrix a a * A * ((localMatrix K).submatrix a a)ᵀ =
      A'.submatrix σ σ) :
    (isoMatrix φ K).submatrix a' a * A * ((isoMatrix φ K).submatrix a' a)ᵀ = A' := by
  have h1 : ((isoMatrix φ K).submatrix a' a).submatrix σ id = (localMatrix K).submatrix a a := by
    ext i j
    rw [submatrix_apply, submatrix_apply, ha, isoMatrix_apply_siteModes]
    rfl
  ext i' j'
  obtain ⟨i, rfl⟩ := hσ i'
  obtain ⟨j, rfl⟩ := hσ j'
  have h2 := congrFun (congrFun h i) j
  rw [← h1] at h2
  exact h2

variable {G G' : Type*} [Group G] [Group G']

/-- The permutation of the modes carries the matrix `X` at the source of the link `e` to the
corresponding end of `φ e`. -/
private theorem monomial_mul_localMatrix (φ : Λ.Iso Λ') (e : E) (X : Matrix M M ℂ) :
    monomial (siteModes N M φ) (fun _ ↦ 1) *
        localMatrix ((1, Pi.mulSingle e X, 1) : SiteMatrix V E N M) =
      localMatrix (if φ.rev e then (1, 1, Pi.mulSingle (φ.link e) X)
        else (1, Pi.mulSingle (φ.link e) X, 1) : SiteMatrix V E N M) *
          monomial (siteModes N M φ) (fun _ ↦ 1) := by
  have hs : ∀ e' : E, Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) (φ.link e) X (φ.link e') =
      Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) e X e' := fun e' ↦ by
    by_cases h : e' = e
    · subst h
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun h' ↦ h (φ.link.injective h')]
  set K' : SiteMatrix V E N M := if φ.rev e then (1, 1, Pi.mulSingle (φ.link e) X)
    else (1, Pi.mulSingle (φ.link e) X, 1) with hK'
  have h1 : K'.1 = 1 := by rw [hK']; split_ifs <;> rfl
  have hout : ∀ e', K'.2.1 (φ.link e') = if φ.rev e' then 1
      else Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) e X e' := fun e' ↦ by
    by_cases h : e' = e
    · subst h
      rw [hK']
      split_ifs <;> simp
    · rw [Pi.mulSingle_eq_of_ne h, ite_self, hK']
      split_ifs
      · rfl
      · exact (hs e').trans (Pi.mulSingle_eq_of_ne h _)
  have hin : ∀ e', K'.2.2 (φ.link e') = if φ.rev e'
      then Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) e X e' else 1 := fun e' ↦ by
    by_cases h : e' = e
    · subst h
      rw [hK']
      split_ifs <;> simp
    · rw [Pi.mulSingle_eq_of_ne h, ite_self, hK']
      split_ifs
      · exact (hs e').trans (Pi.mulSingle_eq_of_ne h _)
      · rfl
  have hb : ∀ (B B' : E → Matrix M M ℂ) (e' e'' : E) (i j : M), B' (φ.link e') = B e' →
      blockDiagonal' B' ⟨φ.link e', i⟩ ⟨φ.link e'', j⟩ = blockDiagonal' B ⟨e', i⟩ ⟨e'', j⟩ := by
    intro B B' e' e'' i j h
    by_cases h' : e' = e''
    · subst h'
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, h]
    · rw [blockDiagonal'_apply_ne _ _ _ h',
        blockDiagonal'_apply_ne _ _ _ fun h'' ↦ h' (φ.link.injective h'')]
  have hne : ∀ (B B' : E → Matrix M M ℂ) (e' e'' : E) (i j : M), φ.rev e' ≠ φ.rev e'' →
      blockDiagonal' B' ⟨φ.link e', i⟩ ⟨φ.link e'', j⟩ = 0 ∧
        blockDiagonal' B ⟨e', i⟩ ⟨e'', j⟩ = 0 := by
    intro B B' e' e'' i j h
    have h' : e' ≠ e'' := fun h' ↦ h (congrArg φ.rev h')
    exact ⟨blockDiagonal'_apply_ne _ _ _ fun h'' ↦ h' (φ.link.injective h''),
      blockDiagonal'_apply_ne _ _ _ h'⟩
  ext i j
  obtain ⟨i, rfl⟩ := (siteModes N M φ).surjective i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.mul_apply,
    Finset.sum_eq_single (siteModes N M φ j), monomial_apply_perm, monomial_apply_perm, one_mul,
    mul_one]
  · rcases i with ⟨x, i⟩ | ⟨e', i⟩ | ⟨e', i⟩ <;> rcases j with ⟨y, j⟩ | ⟨e'', j⟩ | ⟨e'', j⟩
    · change blockDiagonal' (1 : V → Matrix N N ℂ) ⟨x, i⟩ ⟨y, j⟩ =
        blockDiagonal' K'.1 ⟨φ.vertex x, i⟩ ⟨φ.vertex y, j⟩
      rw [h1, blockDiagonal'_one, Matrix.one_apply, Matrix.one_apply]
      exact if_congr (by simp) rfl rfl
    · rw [isoModes_out]
      split_ifs <;> rfl
    · rw [isoModes_in]
      split_ifs <;> rfl
    · rw [isoModes_out]
      split_ifs <;> rfl
    · rw [isoModes_out, isoModes_out]
      by_cases h : φ.rev e' = φ.rev e''
      · cases h' : φ.rev e' <;> rw [← h, h']
        · exact (hb _ K'.2.1 e' e'' i j (by rw [hout, h']; rfl)).symm
        · exact (hb _ K'.2.2 e' e'' i j (by rw [hin, h']; rfl)).symm
      · refine (hne _ 1 e' e'' i j h).2.trans ?_
        cases h' : φ.rev e' <;> cases h'' : φ.rev e'' <;> first | rfl | simp_all
    · rw [isoModes_out, isoModes_in]
      cases h' : φ.rev e' <;> cases h'' : φ.rev e''
      · rfl
      · exact (hne 1 K'.2.1 e' e'' i j (by simp [h', h''])).1.symm
      · exact (hne 1 K'.2.2 e' e'' i j (by simp [h', h''])).1.symm
      · rfl
    · rw [isoModes_in]
      split_ifs <;> rfl
    · rw [isoModes_out, isoModes_in]
      cases h' : φ.rev e' <;> cases h'' : φ.rev e''
      · rfl
      · exact (hne 1 K'.2.2 e' e'' i j (by simp [h', h''])).1.symm
      · exact (hne 1 K'.2.1 e' e'' i j (by simp [h', h''])).1.symm
      · rfl
    · rw [isoModes_in, isoModes_in]
      by_cases h : φ.rev e' = φ.rev e''
      · cases h' : φ.rev e' <;> rw [← h, h']
        · exact (hb _ K'.2.2 e' e'' i j (by rw [hin, h']; rfl)).symm
        · exact (hb _ K'.2.1 e' e'' i j (by rw [hout, h']; rfl)).symm
      · refine (hne _ 1 e' e'' i j h).2.trans ?_
        cases h' : φ.rev e' <;> cases h'' : φ.rev e'' <;> first | rfl | simp_all
  · intro k _ hk
    rw [monomial_apply_of_ne _ _ hk, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro k _ hk
    rw [monomial_apply_of_ne _ _ fun h ↦ hk ((siteModes N M φ).injective h).symm, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable {Dm : ∀ _ : V, G →* Matrix N N ℂ} {Dout Din : ∀ _ : E, G →* Matrix M M ℂ}
  {Dm' : ∀ _ : V, G' →* Matrix N N ℂ} {Dout' Din' : ∀ _ : E, G' →* Matrix M M ℂ} {α : G →* G'}
  {T : ∀ x, Matrix (VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ x)
    (VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ x) ℂ}
  {T' : ∀ x, Matrix (VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ' x)
    (VertexMode (fun _ : V ↦ N) (fun _ : E ↦ M) (fun _ ↦ M) Λ' x) ℂ}
  {B B' : E → Matrix (M ⊕ M) (M ⊕ M) ℂ}

/-- **Lattice symmetries of Gaussian states with unitary matrices on the modes of the sites**, for
any gauge group. Source: arXiv:1607.08115, lines 493–536, for the rotation of the `SU(2)` state. -/
theorem isSymmetry_gaussian_isoMatrix (φ : Λ.Iso Λ') {K : SiteMatrix V E N M}
    (hKN : ∀ x, (K.1 x)ᴴ * K.1 x = 1) (hKout : ∀ e, (K.2.1 e)ᴴ * K.2.1 e = 1)
    (hKin : ∀ e, (K.2.2 e)ᴴ * K.2.2 e = 1)
    (hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ)
    (hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ)
    (hT' : ∀ x g, vertexRep Λ' Dm' Dout' Din' x g * (T' x - (T' x)ᵀ) *
      (vertexRep Λ' Dm' Dout' Din' x g)ᵀ = T' x - (T' x)ᵀ)
    (hB' : ∀ e g, (linkRep Dout' Din' e g)ᴴ * (B' e - (B' e)ᵀ) *
      (linkRep Dout' Din' e g).map star = B' e - (B' e)ᵀ)
    (hTT : ∀ x, (localMatrix K).submatrix Subtype.val Subtype.val * (T x - (T x)ᵀ) *
        ((localMatrix K).submatrix Subtype.val Subtype.val)ᵀ =
      (T' (φ.vertex x) - (T' (φ.vertex x))ᵀ).submatrix (isoVertexMode φ) (isoVertexMode φ))
    (hBB : ∀ e, fromBlocks (K.2.1 e) 0 0 (K.2.2 e) * (B e - (B e)ᵀ) *
        (fromBlocks (K.2.1 e) 0 0 (K.2.2 e))ᵀ =
      (B' (φ.link e) - (B' (φ.link e))ᵀ).submatrix (isoLinkMode φ e) (isoLinkMode φ e))
    (hG : ∀ e h, K.2.1 e * Dout e h =
      (if φ.rev e then Din' (φ.link e) (α h) else Dout' (φ.link e) (α h)) * K.2.1 e) :
    IsSymmetry φ α (gaussian T B hT hB) (gaussian T' B' hT' hB') (isoMatrix φ K) (fun _ ↦ 1)
      fun _ ↦ 1 := by
  refine isSymmetry_gaussian (conjTranspose_isoMatrix_mul_self φ hKN hKout hKin)
    (liesOver_isoMatrix φ K) hT hB hT' hB' (fun x ↦ ?_) (fun e ↦ ?_) fun e h ↦ ?_
  · refine isoMatrix_congr φ K (σ := isoVertexMode φ) (fun i ↦ ?_) (fun _ ↦ rfl) (hTT x)
    refine ⟨⟨(siteModes N M φ).symm i.val, φ.vertex.injective ?_⟩, Subtype.ext ?_⟩
    · rw [← modeVertex_isoModes φ (fun _ ↦ 1), Equiv.apply_symm_apply]
      exact i.property
    · exact Equiv.apply_symm_apply _ _
  · refine isoMatrix_congr φ K (σ := isoLinkMode φ e) (fun i ↦ ?_)
      (fun i ↦ (siteModes_linkIncl φ e i).symm) (Eq.trans ?_ (hBB e))
    · rw [isoLinkMode]
      split_ifs
      · exact Sum.swap_surjective i
      · exact ⟨i, rfl⟩
    · have h1 : (localMatrix K).submatrix (linkIncl e) (linkIncl e) =
          fromBlocks (K.2.1 e) 0 0 (K.2.2 e) := by
        ext (i | i) (j | j)
        · exact blockDiagonal'_apply_eq K.2.1 e i j
        · rfl
        · rfl
        · exact blockDiagonal'_apply_eq K.2.2 e i j
      rw [h1]
  · have h1 : localMatrix K * localMatrix ((1, Pi.mulSingle e (Dout e h), 1) :
        SiteMatrix V E N M) = localMatrix ((1, Pi.mulSingle e (if φ.rev e
          then Din' (φ.link e) (α h) else Dout' (φ.link e) (α h)), 1) : SiteMatrix V E N M) *
            localMatrix K := by
      rw [← map_mul, ← map_mul]
      refine congrArg localMatrix (Prod.ext ((mul_one _).trans (one_mul _).symm)
        (Prod.ext (funext fun e' ↦ ?_) ((mul_one _).trans (one_mul _).symm)))
      change K.2.1 e' * Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) e _ e' =
        Pi.mulSingle (M := fun _ : E ↦ Matrix M M ℂ) e _ e' * K.2.1 e'
      by_cases he : e' = e
      · subst he
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        exact hG e' h
      · rw [Pi.mulSingle_eq_of_ne he, Pi.mulSingle_eq_of_ne he, mul_one, one_mul]
    rw [isoMatrix, Matrix.mul_assoc]
    refine (congrArg _ h1).trans ?_
    rw [← Matrix.mul_assoc, monomial_mul_localMatrix, Matrix.mul_assoc]
    congr 2
    cases h' : φ.rev e <;> simp [endMatrix]

end FermionicPEPS

end LGT

end
