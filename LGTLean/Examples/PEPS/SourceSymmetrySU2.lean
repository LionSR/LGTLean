/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SourceStateSU2
import LGTLean.States.PEPS.Fermionic.SymmetryCompact

/-!
# Symmetries of the `SU(2)` state with one matrix in the legs

Let `T` be a matrix in the list of legs `ψ, l, d, r, u` with the blocks that the Gauss law requires,
and consider the state with this matrix at every vertex of a bipartite graph whose links are
horizontal or vertical (`LGT.FermionicPEPS.SU2.legState`). An isomorphism of such graphs, together
with matrices on the legs, is a symmetry if the matrices carry the couplings of the legs to each
other, preserve the singlets of the links and intertwine the two representations
(`LGT.FermionicPEPS.SU2.isSymmetry_legState`). This gives, on every such graph:

* **Translations and charge conjugation**, for every `T`: an isomorphism that preserves directions
  and orientations is a symmetry, together with the complex conjugation of `SU(2)` if it exchanges
  the even and the odd vertices (`LGT.FermionicPEPS.SU2.isSymmetry_legState_of_rev_eq_false`).
* **Rotations**, for `T(t, x, z)` with arbitrary complex `t, x, z`
  (`LGT.FermionicPEPS.SU2.isSymmetry_sourceState_rotation`). The matrix `ε` acts on the links whose
  orientation is reversed.
* **Phases of the virtual modes** that cancel on every link do not change the state
  (`LGT.FermionicPEPS.SU2.projectedState_legState_eq`). So the phases `η_u, η_r` of the rotation of
  the virtual modes are redundant (`LGT.FermionicPEPS.SU2.projectedState_phaseMatrix`), and for
  `t = 0` the signs of `x` and `z` do not matter (`LGT.FermionicPEPS.SU2.projectedState_neg`).

**Local fix (signs of `x` and `z`):** the source derives the statement on the signs from phases
that are the same at every vertex. These change the sign of `z`, but not that of `x` alone; for `x`
the phases here depend on the sublattice. Nor can the phase of `z` be removed. See
`docs/paper-gaps/zwbc16_redundant_phases.tex`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 126–157, 490–560,
976–1026, 1184 and 1958–2034.

## Main definitions

* `LGT.FermionicPEPS.SU2.legSiteMatrix` — matrices on the legs as a family on the sites.
* `LGT.FermionicPEPS.SU2.chargeConj` — the charge conjugation `g ↦ ḡ` of `SU(2)`.
* `LGT.FermionicPEPS.SU2.phaseMatrix` — the matrix `T` with the phases `η_u, η_r`.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ Λ' : Lattice V E} {dir dir' : E → Bool}

/-! ### Matrices on the legs -/

/-- The label of the outgoing leg of a link. -/
def outLabel (b : Bool) : Fin 5 :=
  if b then 4 else 3

/-- The label of the incoming leg of a link. -/
def inLabel (b : Bool) : Fin 5 :=
  if b then 2 else 1

variable (Λ dir) in
/-- The matrices `k x p` on the doublet of the leg `p ∈ {ψ, l, d, r, u}` of the vertex `x`, as a
family of matrices of the vertices and of the ends of the links. -/
def legSiteMatrix (k : V → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) : SiteMatrix V E (Fin 2) (Fin 2) :=
  (fun x ↦ k x 0, fun e ↦ k (Λ.src e) (outLabel (dir e)), fun e ↦ k (Λ.dst e) (inLabel (dir e)))

/-- A mode of a vertex with another component of the doublet. -/
def setComponent {x : V}
    (i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x)
    (b : Fin 2) : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x :=
  match i with
  | ⟨.inl i, h⟩ => ⟨.inl ⟨i.1, b⟩, h⟩
  | ⟨.inr (.inl i), h⟩ => ⟨.inr (.inl ⟨i.1, b⟩), h⟩
  | ⟨.inr (.inr i), h⟩ => ⟨.inr (.inr ⟨i.1, b⟩), h⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp]
theorem component_setComponent {x : V}
    (i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x) (b : Fin 2) :
    component (setComponent i b).val = b := by
  obtain ⟨i | i | i, h⟩ := i <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp]
theorem label_setComponent {x : V}
    (i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x) (b : Fin 2) :
    label dir (setComponent i b).val = label dir i.val := by
  obtain ⟨i | i | i, h⟩ := i <;> rfl

/-- The matrices on the legs act on the component of a mode. -/
theorem sum_localMatrix_legSiteMatrix_mul (k : V → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) {x : V}
    (i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x)
    (f : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x → ℂ) :
    ∑ j, localMatrix (legSiteMatrix Λ dir k) i.val j.val * f j =
      ∑ b, k x (label dir i.val) (component i.val) b * f (setComponent i b) := by
  symm
  refine Finset.sum_of_injOn (setComponent i) (fun a _ b _ h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ hj' ↦ ?_) fun b _ ↦ ?_
  · rw [← component_setComponent i a, h, component_setComponent]
  · rw [mul_eq_zero]
    refine Or.inl ?_
    by_contra h
    refine hj' ⟨component j.val, Finset.mem_univ _, ?_⟩
    have h1 := (modeEnd_eq_of_localMatrix_ne_zero h Λ).2
    obtain ⟨⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hi⟩ := i <;> obtain ⟨⟨z, j⟩ | ⟨e', j⟩ | ⟨e', j⟩, hj⟩ := j
    · obtain rfl : y = x := hi
      obtain rfl : z = y := hj
      rfl
    · exact absurd h1 (by simp [modeEnd])
    · exact absurd h1 (by simp [modeEnd])
    · exact absurd h1 (by simp [modeEnd])
    · obtain rfl : e = e' := congrArg Prod.fst (Option.some.inj h1)
      rfl
    · exact absurd h1 (by simp [modeEnd])
    · exact absurd h1 (by simp [modeEnd])
    · exact absurd h1 (by simp [modeEnd])
    · obtain rfl : e = e' := congrArg Prod.fst (Option.some.inj h1)
      rfl
  · congr 1
    obtain ⟨⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hi⟩ := i
    · obtain rfl : y = x := hi
      exact (blockDiagonal'_apply_eq (legSiteMatrix Λ dir k).1 y i b).symm
    · obtain rfl : Λ.src e = x := hi
      exact (blockDiagonal'_apply_eq (legSiteMatrix Λ dir k).2.1 e i b).symm
    · obtain rfl : Λ.dst e = x := hi
      exact (blockDiagonal'_apply_eq (legSiteMatrix Λ dir k).2.2 e i b).symm

/-- The congruence of a matrix that depends only on the legs and the components of the modes by the
matrices on the legs. -/
theorem legSiteMatrix_mul_mul_transpose_apply (k : V → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) {x : V}
    {A : Matrix (VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x)
      (VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x) ℂ}
    {C : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i j, A i j =
      C (label dir i.val) (label dir j.val) (component i.val) (component j.val))
    (i j : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x) :
    ((localMatrix (legSiteMatrix Λ dir k)).submatrix
          (Subtype.val : {i // modeVertex Λ i = x} → _)
          (Subtype.val : {i // modeVertex Λ i = x} → _) *
        A * ((localMatrix (legSiteMatrix Λ dir k)).submatrix
          (Subtype.val : {i // modeVertex Λ i = x} → _)
          (Subtype.val : {i // modeVertex Λ i = x} → _))ᵀ : Matrix _ _ ℂ) i j =
      (k x (label dir i.val) * C (label dir i.val) (label dir j.val) *
        (k x (label dir j.val))ᵀ) (component i.val) (component j.val) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun b _ ↦ mul_comm _ _).trans
    ((sum_localMatrix_legSiteMatrix_mul k j _).trans (Finset.sum_congr rfl fun b _ ↦ ?_))
  rw [mul_comm, transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine congrArg (· * _) ((sum_localMatrix_legSiteMatrix_mul k i _).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_))
  rw [hA, component_setComponent, component_setComponent, label_setComponent, label_setComponent]

/-! ### The general criterion -/

variable {even even' : V → Prop} [DecidablePred even] [DecidablePred even']
  {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}
  {hbip' : ∀ e, even' (Λ'.dst e) ↔ ¬even' (Λ'.src e)}

/-- **Symmetries of the state with one matrix `T` in the legs.** The isomorphism `φ` permutes the
legs by `π`, and `k x p` is the matrix on the leg `p` of the vertex `x`. Source: arXiv:1607.08115,
lines 490–536, for the rotation. -/
theorem isSymmetry_legState (φ : Λ.Iso Λ') {α : SU2 →* SU2} {π : Fin 5 → Fin 5}
    {k : V → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ} (hk : ∀ x p, (k x p)ᴴ * k x p = 1)
    (hπ : ∀ i, label dir' (siteModes (Fin 2) (Fin 2) φ i) = π (label dir i))
    {T T' : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) (hT' : IsLegForm T')
    (hTT : ∀ x p q, k x p * legBlock T p q * (k x q)ᵀ = legBlock T' (π p) (π q))
    (hBB : ∀ e, k (Λ.src e) (outLabel (dir e)) * ε * (k (Λ.dst e) (inLabel (dir e)))ᵀ = ε)
    (hG : ∀ e h, k (Λ.src e) (outLabel (dir e)) * stagger (¬even (Λ.src e)) doublet h =
      (if φ.rev e then stagger (even' (φ.vertex (Λ.src e))) doublet (α h)
        else stagger (¬even' (φ.vertex (Λ.src e))) doublet (α h)) *
          k (Λ.src e) (outLabel (dir e))) :
    IsSymmetry φ α (legState dir hbip hT) (legState dir' hbip' hT')
      (isoMatrix φ (legSiteMatrix Λ dir k)) (fun _ ↦ 1) fun _ ↦ 1 := by
  unfold legState staggeredState staggeredGaussian
  refine isSymmetry_gaussian_isoMatrix (K := legSiteMatrix Λ dir k) φ (fun x ↦ hk x 0)
    (fun e ↦ hk (Λ.src e) (outLabel (dir e))) (fun e ↦ hk (Λ.dst e) (inLabel (dir e)))
    _ _ _ _ (fun x ↦ ?_) (fun e ↦ ?_) fun e h ↦ ?_
  · ext i j
    have h1 : ∀ i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ x,
        component (isoVertexMode φ i).val = component i.val := by
      rintro ⟨i | i | i, h⟩
      · rfl
      · change component (siteModes (Fin 2) (Fin 2) φ (.inr (.inl i))) = _
        rw [isoModes_out]
        split_ifs <;> rfl
      · change component (siteModes (Fin 2) (Fin 2) φ (.inr (.inr i))) = _
        rw [isoModes_in]
        split_ifs <;> rfl
    rw [legSiteMatrix_mul_mul_transpose_apply k (vertexMatrix_leg_apply dir hT x), hTT,
      submatrix_apply, vertexMatrix_leg_apply dir' hT', h1, h1]
    change _ = legBlock T' (label dir' (siteModes (Fin 2) (Fin 2) φ i.val))
      (label dir' (siteModes (Fin 2) (Fin 2) φ j.val)) _ _
    rw [hπ, hπ]
  · have h1 := hBB e
    have h2 : k (Λ.dst e) (inLabel (dir e)) * ε * (k (Λ.src e) (outLabel (dir e)))ᵀ = ε := by
      have hε : εᵀ = -ε := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ε]
      have h2 := congrArg Matrix.transpose h1
      rwa [transpose_mul, transpose_mul, transpose_transpose, hε, Matrix.neg_mul, Matrix.mul_neg,
        neg_inj, ← Matrix.mul_assoc] at h2
    rw [singletBond_sub_transpose, one_smul, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero]
    change fromBlocks 0 (k (Λ.src e) (outLabel (dir e)) * ε * (k (Λ.dst e) (inLabel (dir e)))ᵀ)
      (k (Λ.dst e) (inLabel (dir e)) * ε * (k (Λ.src e) (outLabel (dir e)))ᵀ) 0 = _
    rw [h1, h2, isoLinkMode]
    split_ifs
    · ext (i | i) (j | j) <;> rfl
    · rfl
  · refine (hG e h).trans (congrArg (· * _) ?_)
    split_ifs with hr
    · have : Λ'.dst (φ.link e) = φ.vertex (Λ.src e) := by rw [φ.dst_link, hr]; rfl
      simp only [this]
    · have : Λ'.src (φ.link e) = φ.vertex (Λ.src e) := by
        rw [φ.src_link, Bool.eq_false_of_not_eq_true hr]; rfl
      simp only [this]

/-! ### Translations and charge conjugation -/

/-- **The charge conjugation of `SU(2)`**, `g ↦ ḡ`. -/
def chargeConj : SU2 ≃ₜ* SU2 where
  toFun g := (transpose g)⁻¹
  invFun g := (transpose g)⁻¹
  left_inv g := Subtype.ext (by
    change (((g.val)ᵀᴴ)ᵀ)ᴴ = g.val
    ext i j
    simp)
  right_inv g := Subtype.ext (by
    change (((g.val)ᵀᴴ)ᵀ)ᴴ = g.val
    ext i j
    simp)
  map_mul' g h := by
    rw [← _root_.mul_inv_rev]
    exact congrArg _ (Subtype.ext (transpose_mul g.val h.val))
  continuous_toFun := continuous_inv.comp
    (Continuous.subtype_mk continuous_subtypeVal.matrix_transpose _)
  continuous_invFun := continuous_inv.comp
    (Continuous.subtype_mk continuous_subtypeVal.matrix_transpose _)

theorem doublet_chargeConj (g : SU2) : doublet (chargeConj g) = dualHom doublet g := by
  change ((g.val)ᵀ)ᴴ = ((g.val)ᴴ)ᵀ
  rfl

theorem dualHom_doublet_chargeConj (g : SU2) : dualHom doublet (chargeConj g) = doublet g := by
  rw [← doublet_chargeConj]
  exact congrArg doublet (chargeConj.left_inv g)

/-- The identity of `SU(2)` for `b = true`, the charge conjugation for `b = false`. -/
def sublatticeAut (b : Bool) : SU2 ≃ₜ* SU2 :=
  if b then ContinuousMulEquiv.refl SU2 else chargeConj

/-- **Translations and charge conjugation are symmetries for every matrix `T`**: an
isomorphism that preserves the directions and orientations of the links and either preserves the two
sublattices, or exchanges them and is combined with the complex conjugation of `SU(2)`. Source:
arXiv:1607.08115, lines 129–141 and 976–982. -/
theorem isSymmetry_legState_of_rev_eq_false {φ : Λ.Iso Λ'} (hrev : ∀ e, φ.rev e = false)
    (hdir : ∀ e, dir' (φ.link e) = dir e) {b : Bool}
    (hb : ∀ x, (even' (φ.vertex x) ↔ even x) ↔ b = true) {T : Matrix (Fin 5) (Fin 5) ℂ}
    (hT : IsLegForm T) :
    IsSymmetry φ ((sublatticeAut b).toMulEquiv : SU2 →* SU2) (legState dir hbip hT)
      (legState dir' hbip' hT) (isoMatrix φ 1) (fun _ ↦ 1) fun _ ↦ 1 := by
  refine isSymmetry_legState (k := fun _ _ ↦ 1) (π := id) φ (fun _ _ ↦ by simp) ?_ hT hT
    (fun _ p q ↦ by simp) (fun _ ↦ by simp) fun e h ↦ ?_
  · rintro (i | i | i)
    · rfl
    · rw [isoModes_out, hrev]
      exact congrArg outLabel (hdir i.1)
    · rw [isoModes_in, hrev]
      exact congrArg inLabel (hdir i.1)
  · rw [Matrix.one_mul, Matrix.mul_one, ite_eq_right (by simp [hrev])]
    have h1 := hb (Λ.src e)
    cases b
    · by_cases h2 : even (Λ.src e)
      · rw [stagger_of_neg (not_not.mpr h2), stagger_of_pos (by simpa [h2] using h1)]
        exact (doublet_chargeConj h).symm
      · rw [stagger_of_pos h2, stagger_of_neg (by simpa [h2] using h1)]
        exact (dualHom_doublet_chargeConj h).symm
    · by_cases h2 : even (Λ.src e)
      · rw [stagger_of_neg (not_not.mpr h2), stagger_of_neg (by simpa [h2] using h1)]
        rfl
      · rw [stagger_of_pos h2, stagger_of_pos (by simpa [h2] using h1)]
        rfl

/-! ### Rotations -/

/-- The rotation of the legs, `l ↦ u`, `d ↦ l`, `r ↦ d`, `u ↦ r`, the inverse of that of
arXiv:1607.08115, `virtrot`, lines 493–502. -/
def rotLabel : Fin 5 → Fin 5 :=
  ![0, 4, 1, 2, 3]

/-- The matrices of the rotation on the legs. -/
def rotLeg (η : ℂ) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![η • 1, ε, 1, ε, 1]

/-- **The couplings of the legs are invariant under the rotation.** Source: arXiv:1607.08115, lines
522–560. -/
theorem rotLeg_mul_legBlock {η : ℂ} (hη : η ^ 4 = -1) (t x z : ℂ) (p q : Fin 5) :
    rotLeg η p * legBlock (sourceMatrix η t x z) p q * (rotLeg η q)ᵀ =
      legBlock (sourceMatrix η t x z) (rotLabel p) (rotLabel q) := by
  have hη0 : η ≠ 0 := by
    rintro rfl
    norm_num at hη
  have h1 : η * t = -((η ^ 3)⁻¹ * t) := by
    field_simp
    linear_combination t * hη
  have h1' : t * η = -((η ^ 3)⁻¹ * t) := (mul_comm _ _).trans h1
  have h2 : (η ^ 2)⁻¹ * t * η = η⁻¹ * t := by field_simp
  have h3 : (η ^ 3)⁻¹ * t * η = (η ^ 2)⁻¹ * t := by field_simp
  have h4 : η⁻¹ * t * η = t := by field_simp
  unfold sourceMatrix
  generalize z / √2 = w
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotLeg, rotLabel, legBlock, ε, Matrix.mul_apply, Fin.sum_univ_two, h1, h1', h2, h3,
      h4, hη0]

private theorem ε_mul_conjTranspose_self : εᴴ * ε = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]

private theorem ε_mul_ε_mul_transpose : ε * ε * εᵀ = ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The matrix `ε` intertwines the doublet and its contragredient**, in both directions. -/
theorem ε_mul_stagger (p : Prop) [Decidable p] (g : SU2) :
    ε * stagger (¬p) doublet g = stagger p doublet g * ε := by
  have h1 : doublet g * ε * (doublet g)ᵀ = ε := by
    rw [mul_ε_mul_transpose, show (doublet g).det = 1 from g.property.2, one_smul]
  have h2 : (doublet g)ᵀ * dualHom doublet g = 1 := by
    change (doublet g)ᵀ * (doublet g⁻¹)ᵀ = 1
    rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
  have h3 : ε * dualHom doublet g = doublet g * ε := by
    conv_lhs => rw [← h1]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have h4 : ε * ε = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hp : p
  · rw [stagger_of_neg (not_not.mpr hp), stagger_of_pos hp, h3]
  · rw [stagger_of_pos hp, stagger_of_neg hp]
    have h5 := congrArg (fun M ↦ ε * M * ε) h3
    simp only [Matrix.mul_assoc, h4, Matrix.mul_neg, Matrix.mul_one] at h5
    rw [← Matrix.mul_assoc, h4, Matrix.neg_mul, Matrix.one_mul, neg_inj] at h5
    exact h5.symm

private theorem star_mul_self_of_pow_four {η : ℂ} (hη : η ^ 4 = -1) : star η * η = 1 := by
  have h : ‖η‖ = 1 := by
    have h1 : ‖η‖ ^ 4 = 1 := by rw [← norm_pow, hη, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- **The rotation is a symmetry of the state with the matrix `T(t, x, z)`**, for
all complex `t, x, z`. The matter gets the phase `η` with `η⁴ = -1`, and `ε` acts on both ends of
the links whose orientation is reversed. Source: arXiv:1607.08115, lines 490–560. -/
theorem isSymmetry_sourceState_rotation {φ : Λ.Iso Λ'} (hrev : ∀ e, φ.rev e = !dir e)
    (hdir : ∀ e, dir' (φ.link e) = !dir e) (heven : ∀ x, even' (φ.vertex x) ↔ even x) {η : ℂ}
    (hη : η ^ 4 = -1) (t x z : ℂ) :
    IsSymmetry φ (MonoidHom.id SU2) (sourceState dir hbip η t x z)
      (sourceState dir' hbip' η t x z) (isoMatrix φ (legSiteMatrix Λ dir fun _ ↦ rotLeg η))
      (fun _ ↦ 1) fun _ ↦ 1 := by
  refine isSymmetry_legState (k := fun _ ↦ rotLeg η) (π := rotLabel) φ (fun _ p ↦ ?_) ?_ _ _
    (fun _ ↦ rotLeg_mul_legBlock hη t x z) (fun e ↦ ?_) fun e h ↦ ?_
  · fin_cases p
    · change (η • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (η • 1) = 1
      rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul,
        star_mul_self_of_pow_four hη, one_smul]
    · exact ε_mul_conjTranspose_self
    · simp [rotLeg]
    · exact ε_mul_conjTranspose_self
    · simp [rotLeg]
  · rintro (i | i | i)
    · rfl
    · rw [isoModes_out, hrev]
      cases h : dir i.1 <;> simp [label, hdir, h, rotLabel]
    · rw [isoModes_in, hrev]
      cases h : dir i.1 <;> simp [label, hdir, h, rotLabel]
  · cases h : dir e
    · exact ε_mul_ε_mul_transpose
    · simp [rotLeg, outLabel, inLabel]
  · rw [hrev]
    cases h' : dir e
    · refine (ε_mul_stagger _ h).trans ?_
      simp [rotLeg, outLabel, heven]
    · simp [rotLeg, outLabel, heven]

/-! ### Phases of the virtual modes -/

/-- **Phases of the virtual modes that cancel on every link do not change the state**: if
`s_p T_{pq} s_q = T'_{pq}` at every vertex, the states of `T` and `T'` are the same. Source:
arXiv:1607.08115, lines 1982–2003, for phases that do not depend on the vertex. -/
theorem projectedState_legState_eq {s : V → Fin 5 → ℂ} (hs : ∀ x p, star (s x p) * s x p = 1)
    (hs0 : ∀ x, s x 0 = 1)
    (hlink : ∀ e, s (Λ.src e) (outLabel (dir e)) * s (Λ.dst e) (inLabel (dir e)) = 1)
    {T T' : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) (hT' : IsLegForm T')
    (hTT : ∀ x p q, s x p * T p q * s x q = T' p q) (g : E → SU2) :
    (legState dir hbip hT).projectedState g = (legState dir hbip hT').projectedState g := by
  have h : IsSymmetry (Lattice.Iso.refl Λ) (MonoidHom.id SU2) (legState dir hbip hT)
      (legState dir hbip hT') (isoMatrix (Lattice.Iso.refl Λ)
        (legSiteMatrix Λ dir fun x p ↦ s x p • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      (fun _ ↦ 1) fun _ ↦ 1 := by
    refine isSymmetry_legState (k := fun x p ↦ s x p • 1) (π := id) (Lattice.Iso.refl Λ)
      (fun x p ↦ ?_) ?_ hT hT' (fun x p q ↦ ?_) (fun e ↦ ?_) fun e h ↦ ?_
    · rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, hs, one_smul]
    · rintro (i | i | i) <;> rfl
    · rw [id, id, legBlock, legBlock, ← hTT x]
      split_ifs <;>
        simp only [Matrix.smul_mul, Matrix.one_mul, transpose_smul, transpose_one, Matrix.mul_smul,
          Matrix.mul_one, smul_smul] <;> congr 1 <;> ring
    · rw [Matrix.smul_mul, Matrix.one_mul, transpose_smul, transpose_one, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, mul_comm, hlink, one_smul]
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      rfl
  have h1 := h.secondQ_projectedState_isoMatrix g
  have h2 : physicalIsoMatrix (Lattice.Iso.refl Λ) (legSiteMatrix Λ dir fun x p ↦
      s x p • (1 : Matrix (Fin 2) (Fin 2) ℂ)).1 =
        (1 : Matrix (SiteMode V E (Fin 2) (Fin 2)) _ ℂ) := by
    have h3 : (legSiteMatrix Λ dir fun x p ↦ s x p • (1 : Matrix (Fin 2) (Fin 2) ℂ)).1 = 1 :=
      funext fun x ↦ by
        change s x 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
        rw [hs0, one_smul]
    rw [h3, physicalIsoMatrix_refl_one]
  rw [h2, secondQ_one] at h1
  exact h1

/-- **The matrix `T` with the redundant phases** `η_u, η_r` of the rotation of the virtual modes.
Source: arXiv:1607.08115, `Tmatrix0`, lines 538–547. -/
def phaseMatrix (η ηu ηr t x z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, t, ηu⁻¹ * η⁻¹ * t, -(η⁻¹ ^ 2 * ηr * ηu⁻¹ * t), -(η⁻¹ ^ 3 * ηr * t);
    t, x, z / √2, 0, ηr * ηu * z / √2;
    ηu⁻¹ * η⁻¹ * t, z / √2, ηu⁻¹ ^ 2 * x, -(ηu⁻¹ * ηr * z / √2), 0;
    η⁻¹ ^ 2 * ηr * ηu⁻¹ * t, 0, ηr * ηu⁻¹ * z / √2, -(ηr ^ 2 * ηu⁻¹ ^ 2 * x),
      -(ηr ^ 2 * z / √2);
    η⁻¹ ^ 3 * ηr * t, -(ηr * ηu * z / √2), 0, -(ηr ^ 2 * z / √2), -(ηr ^ 2 * x)]

theorem isLegForm_phaseMatrix (η ηu ηr t x z : ℂ) : IsLegForm (phaseMatrix η ηu ηr t x z) := by
  constructor <;> intro p q <;> fin_cases p <;> fin_cases q <;> simp [phaseMatrix, mul_comm]

/-- **The phases `η_u, η_r` are redundant**: the matrix with these phases and the parameters
`t, x, z` gives the same state as the matrix without them and the parameters `ωt, ω²x, η_r z`, where
`ω² = η_r / η_u`. Source: arXiv:1607.08115, appendix `app:phases`, lines 1958–2003. -/
theorem projectedState_phaseMatrix (η : ℂ) {ηu ηr ω : ℂ} (hu : star ηu * ηu = 1)
    (hω : star ω * ω = 1) (h : ω ^ 2 * ηu = ηr) (t x z : ℂ) (g : E → SU2) :
    (legState dir hbip (isLegForm_phaseMatrix η ηu ηr t x z)).projectedState g =
      (sourceState dir hbip η (ω * t) (ω ^ 2 * x) (ηr * z)).projectedState g := by
  have hu0 : ηu ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hω0 : ω ≠ 0 := right_ne_zero_of_mul_eq_one hω
  have hinv : ∀ {c : ℂ}, star c * c = 1 → star c⁻¹ * c⁻¹ = 1 := fun hc ↦ by
    rw [star_inv₀, ← mul_inv, hc, inv_one]
  have hmul : ∀ {c d : ℂ}, star c * c = 1 → star d * d = 1 → star (c * d) * (c * d) = 1 :=
    fun {c d} hc hd ↦ by rw [star_mul', mul_mul_mul_comm, hc, hd, one_mul]
  refine projectedState_legState_eq (s := fun _ ↦ ![1, ω, ω * ηu, ω⁻¹, ω⁻¹ * ηu⁻¹])
    (fun _ p ↦ ?_) (fun _ ↦ rfl) (fun e ↦ ?_) _ _ (fun _ p q ↦ ?_) g
  · fin_cases p
    · simp
    · exact hω
    · exact hmul hω hu
    · exact hinv hω
    · exact hmul (hinv hω) (hinv hu)
  · cases dir e
    · exact inv_mul_cancel₀ hω0
    · change ω⁻¹ * ηu⁻¹ * (ω * ηu) = 1
      field_simp
  · subst h
    fin_cases p <;> fin_cases q <;> simp [phaseMatrix, sourceMatrix] <;> field_simp

/-- **For `t = 0` the signs of `x` and `z` do not matter.** The sign of `z` is absorbed by the sign
of the modes of the vertical links; that of `x` by the phases `±i`, opposite for horizontal and
vertical links and for the two sublattices. Source: arXiv:1607.08115, line 1184 and lines
2027–2034. -/
theorem projectedState_neg (η x z : ℂ) (g : E → SU2) :
    (sourceState dir hbip η 0 (-x) z).projectedState g =
        (sourceState dir hbip η 0 x z).projectedState g ∧
      (sourceState dir hbip η 0 x (-z)).projectedState g =
        (sourceState dir hbip η 0 x z).projectedState g := by
  constructor
  · refine projectedState_legState_eq (s := fun v ↦ if even v
      then ![1, Complex.I, -Complex.I, Complex.I, -Complex.I]
      else ![1, -Complex.I, Complex.I, -Complex.I, Complex.I])
      (fun v p ↦ ?_) (fun v ↦ ?_) (fun e ↦ ?_) _ _ (fun v p q ↦ ?_) g
    · split_ifs <;> fin_cases p <;> simp
    · split_ifs <;> rfl
    · have h := hbip e
      cases dir e <;> by_cases h1 : even (Λ.src e) <;> simp [h, h1, outLabel, inLabel]
    · split_ifs <;> fin_cases p <;> fin_cases q <;>
        simp [sourceMatrix, mul_comm _ Complex.I, ← mul_assoc Complex.I Complex.I]
  · refine projectedState_legState_eq (s := fun _ ↦ ![1, 1, -1, 1, -1])
      (fun v p ↦ ?_) (fun v ↦ rfl) (fun e ↦ ?_) _ _ (fun v p q ↦ ?_) g
    · fin_cases p <;> simp
    · cases dir e <;> simp [outLabel, inLabel]
    · fin_cases p <;> fin_cases q <;> simp [sourceMatrix, neg_div]

end SU2

end FermionicPEPS

end LGT

end
