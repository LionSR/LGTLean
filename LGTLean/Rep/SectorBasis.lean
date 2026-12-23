/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.PiKroneckerRepresentation


/-!
# Operators preserving the sectors of a graded basis

Let `b` be a basis of a vector space `W` indexed by pairs `⟨j, a⟩`, a **sector** label `j` and a
finite set `α j` of states in the sector, as the states `|j, a⟩` of a lattice gauge theory in the
representation basis are indexed by a labelling `j` of the links by representations and by
indices `a` of these representations. An operator `θ` **acts on the sectors by** a family of
matrices `S j` (`LGT.SectorBasis.IsSectorAction`) if `θ |j, a⟩ = Σ_{a'} (S j)_{a' a} |j, a'⟩`:
it preserves every sector and acts on its coefficient arrays by `S j`. A gauge transformation in
the representation basis does so, with or without matter. This file proves, for such operators
and for families of them indexed by a group:

* a vector is the finite sum of its sectors (`LGT.SectorBasis.eq_sum_sectorEmb`), and is fixed by
  every `θ_g` exactly when its coefficient array in every sector is invariant under `S j`
  (`LGT.SectorBasis.forall_apply_eq_self_iff`); the fixed vectors are spanned by the sector
  states of any spanning families of the invariants (`LGT.SectorBasis.eq_span_sectorEmb`), and
  those in a sector have the dimension of its invariants (`LGT.SectorBasis.finrank_inf_sector`);
* a linear operator `O` has a block `⟨j, a| O |j', a'⟩` for every pair of sectors
  (`LGT.SectorBasis.block`), and commutes with `θ` exactly when every block intertwines,
  `S j M_{j j'} = M_{j j'} S j'` (`LGT.SectorBasis.commute_iff_block`); this holds for every
  linear operator, finite in its blocks or not;
* the operators with finitely many nonzero blocks (`LGT.SectorBasis.finiteBlockOperators`) are
  the finite sums of the operators of their blocks (`LGT.SectorBasis.eq_sum_sectorOp`), and
  those commuting with every `θ_g` are spanned by the operators of spanning families of the
  intertwining blocks (`LGT.SectorBasis.invariantOperators_eq_span`).

The statements mention no gauge theory; the sector actions are arbitrary matrices, and no
averaging over the group is used.

## Main definitions

* `LGT.SectorBasis.coeff`, `LGT.SectorBasis.sectorEmb` — the coefficient arrays of a sector and
  back; `LGT.SectorBasis.sector` the span of the states of a sector.
* `LGT.SectorBasis.IsSectorAction` — an operator acting on every sector by a matrix.
* `LGT.SectorBasis.block`, `LGT.SectorBasis.sectorOp` — the blocks of an operator and the
  operator of a block.
* `LGT.SectorBasis.finiteBlockOperators`, `LGT.SectorBasis.invariantOperators` — the operators
  with finitely many nonzero blocks, and those commuting with a family of operators.
* `Matrix.repIntertwiners` — the matrices intertwining two matrix representations.
-/

open Matrix

noncomputable section

namespace Matrix

variable {H : Type*} [Group H] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- **The intertwiners of two matrix representations** `S` and `S'` of a group: the matrices `M`
with `S(h) M = M S'(h)` for every `h`. -/
def repIntertwiners (S : H →* Matrix ι ι ℂ) (S' : H →* Matrix ι' ι' ℂ) :
    Submodule ℂ (Matrix ι ι' ℂ) where
  carrier := {M | ∀ h, S h * M = M * S' h}
  add_mem' {M M'} hM hM' h := by rw [Matrix.mul_add, Matrix.add_mul, hM h, hM' h]
  zero_mem' h := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' c M hM h := by rw [Matrix.mul_smul, Matrix.smul_mul, hM h]

theorem mem_repIntertwiners {S : H →* Matrix ι ι ℂ} {S' : H →* Matrix ι' ι' ℂ}
    (M : Matrix ι ι' ℂ) : M ∈ repIntertwiners S S' ↔ ∀ h, S h * M = M * S' h :=
  Iff.rfl

end Matrix

namespace LGT

namespace SectorBasis

variable {J : Type*} {α : J → Type*} [∀ j, Fintype (α j)] {W : Type*} [AddCommGroup W]
  [Module ℂ W] (b : Module.Basis (Σ j, α j) ℂ W)

/-! ### Sectors -/

/-- **The coefficient array of a vector in the sector `j`**: `a ↦ ⟨j, a|Ψ⟩`. -/
def coeff (j : J) : W →ₗ[ℂ] α j → ℂ :=
  LinearMap.pi fun a ↦ b.coord ⟨j, a⟩

omit [∀ j, Fintype (α j)] in
theorem coeff_apply (j : J) (Ψ : W) (a : α j) : coeff b j Ψ a = b.repr Ψ ⟨j, a⟩ :=
  rfl

/-- **The vector of a coefficient array in the sector `j`**: `c ↦ Σ_a c(a) |j, a⟩`. -/
def sectorEmb (j : J) : (α j → ℂ) →ₗ[ℂ] W :=
  Fintype.linearCombination ℂ fun a ↦ b ⟨j, a⟩

theorem sectorEmb_apply (j : J) (c : α j → ℂ) : sectorEmb b j c = ∑ a, c a • b ⟨j, a⟩ :=
  Fintype.linearCombination_apply _ _ _

theorem basis_eq_sectorEmb [∀ j, DecidableEq (α j)] (j : J) (a : α j) :
    b ⟨j, a⟩ = sectorEmb b j (Pi.single a 1) := by
  rw [sectorEmb, Fintype.linearCombination_apply_single, one_smul]

omit [∀ j, Fintype (α j)] in
theorem coeff_basis [∀ j, DecidableEq (α j)] (j : J) (a : α j) :
    coeff b j (b ⟨j, a⟩) = Pi.single a 1 := by
  classical
  funext a'
  simp [coeff_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

omit [∀ j, Fintype (α j)] in
theorem coeff_basis_of_ne {j j' : J} (h : j ≠ j') (a : α j) : coeff b j' (b ⟨j, a⟩) = 0 := by
  classical
  funext a'
  simp [coeff_apply, h]

/-- The coefficients of a vector of the sector `j` in the sector `j` are its array. -/
theorem coeff_sectorEmb (j : J) (c : α j → ℂ) : coeff b j (sectorEmb b j c) = c := by
  classical
  rw [sectorEmb_apply, map_sum]
  simp only [map_smul, coeff_basis]
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

/-- **Different sectors do not mix**: a vector of the sector `j` has no coefficients in a sector
`j' ≠ j`. -/
theorem coeff_sectorEmb_of_ne {j j' : J} (h : j ≠ j') (c : α j → ℂ) :
    coeff b j' (sectorEmb b j c) = 0 := by
  rw [sectorEmb_apply, map_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [map_smul, coeff_basis_of_ne b h, smul_zero]

theorem sectorEmb_injective (j : J) : Function.Injective (sectorEmb b j) :=
  Function.LeftInverse.injective (coeff_sectorEmb b j)

omit [∀ j, Fintype (α j)] in
/-- A vector is determined by its coefficient arrays in all sectors. -/
theorem ext_coeff {Ψ Φ : W} (h : ∀ j, coeff b j Ψ = coeff b j Φ) : Ψ = Φ :=
  b.ext_elem fun p ↦ congrFun (h p.1) p.2

/-- **Every vector is the finite sum of its sectors**: `Ψ = Σ_j Ψ_j`, the sum running over the
finitely many sectors in which `Ψ` has a nonzero coefficient. -/
theorem eq_sum_sectorEmb [DecidableEq J] (Ψ : W) :
    Ψ = ∑ j ∈ (b.repr Ψ).support.image Sigma.fst, sectorEmb b j (coeff b j Ψ) := by
  refine ext_coeff b fun j' ↦ ?_
  rw [map_sum]
  by_cases hj : j' ∈ (b.repr Ψ).support.image Sigma.fst
  · rw [Finset.sum_eq_single_of_mem j' hj fun j _ hj' ↦ coeff_sectorEmb_of_ne b hj' _,
      coeff_sectorEmb]
  · rw [Finset.sum_eq_zero fun j hj'' ↦
      coeff_sectorEmb_of_ne b (fun h : j = j' ↦ hj (h ▸ hj'')) _]
    funext a
    rw [coeff_apply, Pi.zero_apply, ← Finsupp.notMem_support_iff]
    exact fun ha ↦ hj (Finset.mem_image_of_mem Sigma.fst ha)

/-- **The sector `j`**: the span of the states `|j, a⟩`. -/
def sector (j : J) : Submodule ℂ W :=
  LinearMap.range (sectorEmb b j)

/-! ### Operators acting on the sectors -/

/-- **An operator acting on every sector by a matrix**: `θ |j, a⟩ = Σ_{a'} (S j)_{a' a} |j, a'⟩`
for every sector `j` and state `a`. -/
def IsSectorAction (θ : Module.End ℂ W) (S : ∀ j, Matrix (α j) (α j) ℂ) : Prop :=
  ∀ j a, θ (b ⟨j, a⟩) = ∑ a', S j a' a • b ⟨j, a'⟩

variable {b} {θ : Module.End ℂ W} {S : ∀ j, Matrix (α j) (α j) ℂ}

/-- **An operator acting on the sectors preserves every sector** and acts on its coefficient
arrays by `S j`. -/
theorem IsSectorAction.apply_sectorEmb (hθ : IsSectorAction b θ S) (j : J) (c : α j → ℂ) :
    θ (sectorEmb b j c) = sectorEmb b j (S j *ᵥ c) := by
  simp only [sectorEmb_apply, map_sum, map_smul, hθ j, Finset.smul_sum, smul_smul, mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- **The coefficients of a transformed vector**: in every sector, `θ` acts on the coefficient
array by `S j`. -/
theorem IsSectorAction.coeff_apply (hθ : IsSectorAction b θ S) (j : J) (Ψ : W) :
    coeff b j (θ Ψ) = S j *ᵥ coeff b j Ψ := by
  classical
  have h : coeff b j ∘ₗ θ = (S j).mulVecLin ∘ₗ coeff b j := by
    refine b.ext fun p ↦ ?_
    obtain ⟨j', a⟩ := p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_eq_sectorEmb, hθ.apply_sectorEmb,
      mulVecLin_apply]
    by_cases hj : j' = j
    · subst hj
      rw [coeff_sectorEmb, coeff_sectorEmb]
    · rw [coeff_sectorEmb_of_ne b hj, coeff_sectorEmb_of_ne b hj, mulVec_zero]
  exact LinearMap.congr_fun h Ψ

theorem IsSectorAction.mem_sector (hθ : IsSectorAction b θ S) {j : J} {Ψ : W}
    (hΨ : Ψ ∈ sector b j) : θ Ψ ∈ sector b j := by
  obtain ⟨c, rfl⟩ := hΨ
  rw [hθ.apply_sectorEmb]
  exact LinearMap.mem_range_self _ _

/-! ### Fixed vectors of a family -/

section Fixed

variable {H : Type*} [Group H] [∀ j, DecidableEq (α j)] {θ : H → Module.End ℂ W}
  {S : ∀ j, H →* Matrix (α j) (α j) ℂ}

/-- **A vector is fixed by every `θ_h` exactly when its coefficient array in every sector is
invariant** under the matrices `S j`. -/
theorem forall_apply_eq_self_iff (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h) (Ψ : W) :
    (∀ h, θ h Ψ = Ψ) ↔ ∀ j, coeff b j Ψ ∈ (mulVecRepresentation (S j)).invariants := by
  constructor
  · intro hΨ j h
    rw [mulVecRepresentation_apply, ← (hθ h).coeff_apply, hΨ h]
  · intro hΨ h
    refine ext_coeff b fun j ↦ ?_
    rw [(hθ h).coeff_apply]
    exact hΨ j h

/-- The vector of an invariant coefficient array of a sector is fixed by every `θ_h`. -/
theorem apply_sectorEmb_eq_self (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h) {j : J}
    {c : α j → ℂ} (hc : c ∈ (mulVecRepresentation (S j)).invariants) (h : H) :
    θ h (sectorEmb b j c) = sectorEmb b j c := by
  rw [(hθ h).apply_sectorEmb, ← mulVecRepresentation_apply, hc h]

/-- **The fixed vectors are the finite sums over sectors of invariant coefficient arrays.** -/
theorem forall_apply_eq_self_iff_exists_sum (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    (Ψ : W) :
    (∀ h, θ h Ψ = Ψ) ↔ ∃ (s : Finset J) (c : ∀ j, α j → ℂ),
      (∀ j, c j ∈ (mulVecRepresentation (S j)).invariants) ∧ Ψ = ∑ j ∈ s, sectorEmb b j (c j) := by
  classical
  constructor
  · intro hΨ
    exact ⟨_, fun j ↦ coeff b j Ψ, (forall_apply_eq_self_iff hθ Ψ).mp hΨ, eq_sum_sectorEmb b Ψ⟩
  · rintro ⟨s, c, hc, rfl⟩ h
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ apply_sectorEmb_eq_self hθ (hc j) h

variable {P : Submodule ℂ W}

/-- **The fixed vectors are spanned by the vectors of spanning families of the invariants of
the sectors**: if `P` is the subspace of vectors fixed by every `θ_h` and the invariants of `S j`
are spanned by `F j`, then `P` is spanned by the vectors `sectorEmb j c`, `c ∈ F j`. -/
theorem eq_span_sectorEmb (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    (hP : ∀ Ψ, Ψ ∈ P ↔ ∀ h, θ h Ψ = Ψ) {F : ∀ j, Set (α j → ℂ)}
    (hF : ∀ j, (mulVecRepresentation (S j)).invariants = Submodule.span ℂ (F j)) :
    P = Submodule.span ℂ {Ψ | ∃ j, ∃ c ∈ F j, Ψ = sectorEmb b j c} := by
  classical
  refine le_antisymm (fun Ψ hΨ ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_sectorEmb b Ψ]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hj := (forall_apply_eq_self_iff hθ Ψ).mp ((hP Ψ).mp hΨ) j
    rw [hF j] at hj
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (sectorEmb b j) hj)
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨j, c, hc, rfl⟩
  · rintro _ ⟨j, c, hc, rfl⟩
    refine (hP _).mpr (apply_sectorEmb_eq_self hθ ?_)
    rw [hF j]
    exact Submodule.subset_span hc

/-- **The fixed vectors of a sector** are the vectors of its invariant coefficient arrays. -/
theorem inf_sector_eq_map (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    (hP : ∀ Ψ, Ψ ∈ P ↔ ∀ h, θ h Ψ = Ψ) (j : J) :
    P ⊓ sector b j = (mulVecRepresentation (S j)).invariants.map (sectorEmb b j) := by
  ext Ψ
  constructor
  · rintro ⟨hΨ, c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    have h := (forall_apply_eq_self_iff hθ _).mp ((hP _).mp hΨ) j
    rwa [coeff_sectorEmb] at h
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(hP _).mpr (apply_sectorEmb_eq_self hθ hc), LinearMap.mem_range_self _ _⟩

/-- **The dimension of the fixed vectors of a sector** is that of the invariants of `S j`. -/
theorem finrank_inf_sector (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    (hP : ∀ Ψ, Ψ ∈ P ↔ ∀ h, θ h Ψ = Ψ) (j : J) :
    Module.finrank ℂ (P ⊓ sector b j : Submodule ℂ W) =
      Module.finrank ℂ (mulVecRepresentation (S j)).invariants := by
  rw [inf_sector_eq_map hθ hP, ← (Submodule.equivMapOfInjective _ (sectorEmb_injective b j)
    _).finrank_eq]

end Fixed

/-! ### Blocks of an operator -/

variable (b)

/-- **The block `(j, j')` of an operator**: the matrix `⟨j, a| O |j', a'⟩` from the sector `j'`
to the sector `j`. -/
def block (j j' : J) : Module.End ℂ W →ₗ[ℂ] Matrix (α j) (α j') ℂ where
  toFun O := Matrix.of fun a a' ↦ coeff b j (O (b ⟨j', a'⟩)) a
  map_add' O O' := by
    ext a a'
    simp
  map_smul' c O := by
    ext a a'
    simp

omit [∀ j, Fintype (α j)] in
theorem block_apply (j j' : J) (O : Module.End ℂ W) (a : α j) (a' : α j') :
    block b j j' O a a' = coeff b j (O (b ⟨j', a'⟩)) a :=
  rfl

/-- **An operator on a vector of a sector, read in another sector, is its block**:
`coeff j (O (sectorEmb j' c)) = M_{j j'} c`. -/
theorem coeff_apply_sectorEmb (j j' : J) (O : Module.End ℂ W) (c : α j' → ℂ) :
    coeff b j (O (sectorEmb b j' c)) = block b j j' O *ᵥ c := by
  rw [sectorEmb_apply, map_sum, map_sum]
  funext a
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    block_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [∀ j, Fintype (α j)] in
/-- **An operator is determined by its blocks.** -/
theorem ext_block {O O' : Module.End ℂ W} (h : ∀ j j', block b j j' O = block b j j' O') :
    O = O' := by
  refine b.ext fun p ↦ ext_coeff b fun j ↦ ?_
  funext a
  exact congrFun₂ (h j p.1) a p.2

variable {b}

/-- **An operator commutes with an operator acting on the sectors exactly when its blocks
intertwine the sector actions**: `θ O = O θ` if and only if `S j M_{j j'} = M_{j j'} S j'` for
every pair of sectors. This holds for every linear operator. -/
theorem IsSectorAction.commute_iff_block (hθ : IsSectorAction b θ S) (O : Module.End ℂ W) :
    Commute θ O ↔ ∀ j j', S j * block b j j' O = block b j j' O * S j' := by
  classical
  have hl : ∀ j j' (c : α j' → ℂ),
      coeff b j ((θ * O) (sectorEmb b j' c)) = (S j * block b j j' O) *ᵥ c := fun j j' c ↦ by
    rw [Module.End.mul_apply, hθ.coeff_apply, coeff_apply_sectorEmb, mulVec_mulVec]
  have hr : ∀ j j' (c : α j' → ℂ),
      coeff b j ((O * θ) (sectorEmb b j' c)) = (block b j j' O * S j') *ᵥ c := fun j j' c ↦ by
    rw [Module.End.mul_apply, hθ.apply_sectorEmb, coeff_apply_sectorEmb, mulVec_mulVec]
  constructor
  · intro h j j'
    refine mulVec_injective (funext fun c ↦ ?_)
    rw [← hl, ← hr, h.eq]
  · intro h
    refine b.ext fun p ↦ ext_coeff b fun j ↦ ?_
    rw [basis_eq_sectorEmb, hl, hr, h]

/-- **An operator commutes with every `θ_h` exactly when every block intertwines the sector
actions** (`Matrix.repIntertwiners`). -/
theorem commute_iff_mem_repIntertwiners {H : Type*} [Group H] [∀ j, DecidableEq (α j)]
    {θ : H → Module.End ℂ W} {S : ∀ j, H →* Matrix (α j) (α j) ℂ}
    (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h) (O : Module.End ℂ W) :
    (∀ h, Commute (θ h) O) ↔ ∀ j j', block b j j' O ∈ repIntertwiners (S j) (S j') := by
  simp only [(hθ _).commute_iff_block, mem_repIntertwiners]
  exact ⟨fun h j j' g ↦ h g j j', fun h g j j' ↦ h j j' g⟩

/-! ### Operators with finitely many nonzero blocks -/

variable (b)

/-- **The operator of a block**: `Σ_{a, a'} M(a, a') |j, a⟩⟨j', a'|`, the block `M` from the
sector `j'` to the sector `j`, zero on the other sectors. -/
def sectorOp (j j' : J) (M : Matrix (α j) (α j') ℂ) : Module.End ℂ W :=
  sectorEmb b j ∘ₗ M.mulVecLin ∘ₗ coeff b j'

/-- The operator of a block, as a linear map of the block. -/
def sectorOpLinear (j j' : J) : Matrix (α j) (α j') ℂ →ₗ[ℂ] Module.End ℂ W where
  toFun := sectorOp b j j'
  map_add' M M' := LinearMap.ext fun Ψ ↦ by simp [sectorOp]
  map_smul' c M := LinearMap.ext fun Ψ ↦ by simp [sectorOp]

theorem sectorOpLinear_apply (j j' : J) (M : Matrix (α j) (α j') ℂ) :
    sectorOpLinear b j j' M = sectorOp b j j' M :=
  rfl

theorem sectorOp_apply (j j' : J) (M : Matrix (α j) (α j') ℂ) (Ψ : W) :
    sectorOp b j j' M Ψ = ∑ a, ∑ a', (M a a' * coeff b j' Ψ a') • b ⟨j, a⟩ := by
  simp only [sectorOp, LinearMap.comp_apply, mulVecLin_apply, sectorEmb_apply, mulVec,
    dotProduct, Finset.sum_smul]

/-- The block `(j, j')` of the operator of a block `M` is `M`. -/
@[simp]
theorem block_sectorOp (j j' : J) (M : Matrix (α j) (α j') ℂ) :
    block b j j' (sectorOp b j j' M) = M := by
  classical
  ext a a'
  rw [block_apply, sectorOp, LinearMap.comp_apply, LinearMap.comp_apply, coeff_basis,
    coeff_sectorEmb, mulVecLin_apply, mulVec_single_one]
  rfl

/-- The operator of a block `(j, j')` has no other nonzero block. -/
theorem block_sectorOp_of_ne {j j' i i' : J} (h : j ≠ i ∨ j' ≠ i') (M : Matrix (α j) (α j') ℂ) :
    block b i i' (sectorOp b j j' M) = 0 := by
  ext a a'
  rw [block_apply, sectorOp, LinearMap.comp_apply, LinearMap.comp_apply]
  rcases h with h | h
  · rw [coeff_sectorEmb_of_ne b h]
    rfl
  · simp [coeff_basis_of_ne b (Ne.symm h)]

/-- **The operators with finitely many nonzero blocks**: the finite combinations of the operators
`|j, a⟩⟨j', a'|` (`LGT.SectorBasis.eq_sum_sectorOp`). -/
def finiteBlockOperators : Submodule ℂ (Module.End ℂ W) where
  carrier := {O | {p : J × J | block b p.1 p.2 O ≠ 0}.Finite}
  add_mem' {O O'} hO hO' := (hO.union hO').subset fun p hp ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [map_add, h.1, h.2, add_zero])
  zero_mem' := by simp
  smul_mem' c O hO := hO.subset fun p hp h ↦ hp (by rw [map_smul, h, smul_zero])

/-- The operator of a block has finitely many nonzero blocks. -/
theorem sectorOp_mem_finiteBlockOperators (j j' : J) (M : Matrix (α j) (α j') ℂ) :
    sectorOp b j j' M ∈ finiteBlockOperators b := by
  refine (Set.finite_singleton (j, j')).subset fun p hp ↦ ?_
  by_contra h
  refine hp (block_sectorOp_of_ne b ?_ M)
  by_contra h'
  simp only [not_or, not_not] at h'
  exact h (Prod.ext h'.1.symm h'.2.symm)

/-- **An operator with finitely many nonzero blocks is the sum of the operators of its blocks**:
`O = Σ_{(j, j')} Σ_{a, a'} ⟨j, a| O |j', a'⟩ |j, a⟩⟨j', a'|`, the sum running over the pairs of
sectors with a nonzero block. -/
theorem eq_sum_sectorOp {O : Module.End ℂ W} (hO : O ∈ finiteBlockOperators b) :
    O = ∑ p ∈ Set.Finite.toFinset hO, sectorOp b p.1 p.2 (block b p.1 p.2 O) := by
  refine ext_block b fun i i' ↦ ?_
  rw [map_sum]
  have hne : ∀ p : J × J, p ≠ (i, i') →
      block b i i' (sectorOp b p.1 p.2 (block b p.1 p.2 O)) = 0 := fun p hp ↦
    block_sectorOp_of_ne b (by
      by_contra h
      simp only [not_or, not_not] at h
      exact hp (Prod.ext h.1 h.2)) _
  by_cases hi : (i, i') ∈ Set.Finite.toFinset hO
  · rw [Finset.sum_eq_single_of_mem _ hi fun p _ hp ↦ hne p hp, block_sectorOp]
  · rw [Finset.sum_eq_zero fun p hp ↦ hne p fun h ↦ hi (h ▸ hp)]
    by_contra h
    exact hi ((Set.Finite.mem_toFinset hO).mpr h)

/-! ### Invariant operators -/

section Invariant

variable {H : Type*} [Group H] [∀ j, DecidableEq (α j)] (θ : H → Module.End ℂ W)
  {S : ∀ j, H →* Matrix (α j) (α j) ℂ}

/-- **The invariant operators with finitely many nonzero blocks**: the operators with finitely
many nonzero blocks commuting with every `θ_h`. -/
def invariantOperators : Submodule ℂ (Module.End ℂ W) where
  carrier := {O | O ∈ finiteBlockOperators b ∧ ∀ h, Commute (θ h) O}
  add_mem' hO hO' := ⟨add_mem hO.1 hO'.1, fun h ↦ (hO.2 h).add_right (hO'.2 h)⟩
  zero_mem' := ⟨zero_mem _, fun _ ↦ Commute.zero_right _⟩
  smul_mem' c _ hO := ⟨Submodule.smul_mem _ c hO.1, fun h ↦ (hO.2 h).smul_right c⟩

omit [Group H] [∀ j, DecidableEq (α j)] in
theorem mem_invariantOperators (O : Module.End ℂ W) :
    O ∈ invariantOperators b θ ↔ O ∈ finiteBlockOperators b ∧ ∀ h, Commute (θ h) O :=
  Iff.rfl

variable {b θ}

/-- **The operator of an intertwining block commutes with every `θ_h`.** -/
theorem sectorOp_mem_invariantOperators (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    {j j' : J} {M : Matrix (α j) (α j') ℂ} (hM : M ∈ repIntertwiners (S j) (S j')) :
    sectorOp b j j' M ∈ invariantOperators b θ := by
  classical
  refine ⟨sectorOp_mem_finiteBlockOperators b j j' M,
    (commute_iff_mem_repIntertwiners hθ _).mpr fun i i' ↦ ?_⟩
  by_cases h : j = i ∧ j' = i'
  · obtain ⟨rfl, rfl⟩ := h
    rwa [block_sectorOp]
  · rw [not_and_or] at h
    rw [block_sectorOp_of_ne b h]
    exact zero_mem _

/-- **The invariant operators with finitely many nonzero blocks are spanned by the operators of
spanning families of the intertwining blocks**: if the intertwiners from `S j'` to `S j` are
spanned by `F j j'`, the invariant operators are spanned by the operators `sectorOp j j' M`,
`M ∈ F j j'`. -/
theorem invariantOperators_eq_span (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    {F : ∀ j j', Set (Matrix (α j) (α j') ℂ)}
    (hF : ∀ j j', repIntertwiners (S j) (S j') = Submodule.span ℂ (F j j')) :
    invariantOperators b θ =
      Submodule.span ℂ {O | ∃ j j', ∃ M ∈ F j j', O = sectorOp b j j' M} := by
  refine le_antisymm (fun O hO ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_sectorOp b hO.1]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hp := (commute_iff_mem_repIntertwiners hθ O).mp hO.2 p.1 p.2
    rw [hF] at hp
    refine Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span (sectorOpLinear b p.1 p.2) hp)
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨p.1, p.2, M, hM, rfl⟩
  · rintro _ ⟨j, j', M, hM, rfl⟩
    refine sectorOp_mem_invariantOperators hθ ?_
    rw [hF]
    exact Submodule.subset_span hM

/-- **Every invariant operator is, block by block, a combination of the operators of a spanning
family of the intertwining blocks**: a linear operator, finite in its blocks or not, commutes
with every `θ_h` exactly when, for every pair of sectors, the operator of its block is a finite
combination of the operators `sectorOp j j' M`, `M ∈ F j j'`. -/
theorem commute_iff_sectorOp_mem_span (hθ : ∀ h, IsSectorAction b (θ h) fun j ↦ S j h)
    {F : ∀ j j', Set (Matrix (α j) (α j') ℂ)}
    (hF : ∀ j j', repIntertwiners (S j) (S j') = Submodule.span ℂ (F j j'))
    (O : Module.End ℂ W) :
    (∀ h, Commute (θ h) O) ↔
      ∀ j j', sectorOp b j j' (block b j j' O) ∈
        Submodule.span ℂ (sectorOp b j j' '' F j j') := by
  rw [commute_iff_mem_repIntertwiners hθ]
  refine forall₂_congr fun j j' ↦ ?_
  rw [hF]
  constructor
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (sectorOpLinear b j j') h
    rwa [sectorOpLinear_apply] at h'
  · intro h
    have h' := Submodule.apply_mem_span_image_of_mem_span (block b j j') h
    rw [block_sectorOp] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    rwa [block_sectorOp]

end Invariant

end SectorBasis

end LGT
