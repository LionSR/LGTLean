/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorToolkit

/-!
# Non-anomalous matrix product operator symmetries

Garre-Rubio and Kull gauge a finite group `G` acting on a chain through matrix product operators
`U_g = O_{T_g}` (arXiv:2209.07355v2, section `sec:MPOsymMPS`, lines 447–576, and
section `sec:Gaugnonano`, lines 586–679). This file states their hypotheses on TNLean's
objects; nothing here redefines a matrix product operator representation or fusion tensors.

| Source | TNLean |
|--------|--------|
| the tensors `T_g`, bond dimension `χ_g` (lines 450–452) | `MPOTensor.GroupFamily G α` |
| `U_g U_h = U_{gh}` (line 465) | `GroupFamily.IsNormalRepresentation` |
| `T_g` injective (line 452) | `Kraus.IsInjective (F.tensor g)` |
| `W_{g,h}`, `W⁻¹_{g,h}`, `W⁻¹ W = 1` (`orthoMPOG`, lines 465–503) | `GroupFamily.FusionData` |
| the trees of `eq:3cocycle` (lines 504–517) | `FusionData.leftV`, `FusionData.rightV` |
| `ω(g,h,k)` (`eq:3cocycle`) | `FusionData.omega` |

The source's `W⁻¹_{g,h}` is `FusionData.V g h` and its `W_{g,h}` is `FusionData.W g h`.

The letter `(i, j)` of a TNLean tensor is the source's `T^{i,j}`, with `i` the output (ket) and
`j` the input (bra) index. The source's fusion tensors are related to the matrix product operators
by an exact identity of letters (`eq:fusiontensors`),
`T_g^{ij} ⊗ T_h^{jk}` summed over `j` equal to `W_{g,h} T_{gh}^{ik} W⁻¹_{g,h}`; TNLean's
`FusionData` asks only for a reduction, `V (T_g T_h)^w W = T_{gh}^w` on all words. The exact
identity is `LGT.MPOGauging.IsExactFusion`.

The source's further hypotheses are:

* **non-anomaly** (`3cocytriv`, lines 650–666): after a rescaling `W_{g,h} ↦ β_{g,h} W_{g,h}`
  (which TNLean's `MPTensor.IsReduction.reciprocal_smul` performs), the two fusion trees of three
  elements coincide exactly. This is `LGT.MPOGauging.IsTrivialAssociator`; it gives
  `ω = 1` (`LGT.MPOGauging.omega_eq_one`);
* the vector `|v⟩ ∈ ℂ^{χ_e}` of `eq:vectore` (lines 590–611):
  `LGT.MPOGauging.IsUnitVector`;
* the matrices `Z_g` of `eq:Zmatrix` (lines 612–631), bending the leg `g` of `W_{g, g⁻¹h}` into
  the leg `g⁻¹` of `W⁻¹_{g⁻¹,h}`: `LGT.MPOGauging.IsZMatrix`.

From the exact fusion identity, the trivial associator and injectivity of the tensors, the fusion
trees of the tensors `W` coincide as well (`LGT.MPOGauging.leftW_eq_rightW`): the source uses
this for the group law of the local operators (lines 709–773) without stating it.

The remaining results give the trees entrywise, with the products of group elements as
variables, so that the identifications of the bond spaces of equal products are absorbed into the
equations between the variables (`LGT.MPOGauging.sum_V_mul_V`, `sum_W_mul_W`,
`W_apply_eq_sum_Z_mul_V`).

## Conventions

The fused leg of `V g h` is its row and the fused leg of `W g h` is its column; the first factor
of the product bond space `Fin (χ_g * χ_h)` is the leg `g`, drawn above the leg `h` in the source.
In `eq:vectore` the source writes `⟨v|` on the leg of `W_{g,e}` that points to the left and `|v⟩`
on the leg of `W⁻¹_{g,e}` that points to the right; both are read here as the contraction with
the components `v_l`, which is how the vector `|v⟩` of the gauge field enters the gauging map
(lines 850–852).

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 447–679.

## Main definitions

* `LGT.MPOGauging.IsExactFusion` — `eq:fusiontensors`.
* `LGT.MPOGauging.IsTrivialAssociator` — `3cocytriv`.
* `LGT.MPOGauging.IsUnitVector` — `eq:vectore`.
* `LGT.MPOGauging.IsZMatrix` — `eq:Zmatrix`.

## Main results

* `LGT.MPOGauging.omega_eq_one` — the source's non-anomaly gives TNLean's `ω = 1`.
* `LGT.MPOGauging.leftW_eq_rightW` — the trees of the tensors `W` coincide.
* `LGT.MPOGauging.sum_V_mul_V`, `LGT.MPOGauging.sum_W_mul_W` — the trees entrywise.
* `LGT.MPOGauging.W_apply_eq_sum_Z_mul_V` — `eq:Zmatrix` with variables.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] {α : Type*} [Fintype α] {F : GroupFamily G α}

/-! ### The hypotheses of the source -/

/-- **Exact fusion tensors** (arXiv:2209.07355, `eq:fusiontensors`, lines 477–494): every letter
of the stacked product of `T_g` and `T_h` is `W_{g,h} T_{gh} W⁻¹_{g,h}`, with `W⁻¹_{g,h} = V g h`.
-/
def IsExactFusion (fd : F.FusionData) : Prop :=
  ∀ g h p, mulTensor (F.tensor g) (F.tensor h) p = fd.W g h * F.tensor (g * h) p * fd.V g h

/-- **The trivial associator** (arXiv:2209.07355, `3cocytriv`, lines 650–666): the two fusion
trees `W⁻¹_{gh,k} (W⁻¹_{g,h} ⊗ 1)` and `W⁻¹_{g,hk} (1 ⊗ W⁻¹_{h,k})` of three elements coincide.
The source reaches this form from a trivial class of `ω` by rescaling the fusion tensors. -/
def IsTrivialAssociator (fd : F.FusionData) : Prop :=
  ∀ g h k, fd.leftV g h k = fd.rightV g h k

/-- **The vector `|v⟩` of the unit block** (arXiv:2209.07355, `eq:vectore`, lines 590–611):
contracting a leg `e` of `W_{g,e}`, `W⁻¹_{g,e}`, `W_{e,g}` or `W⁻¹_{e,g}` with `v` gives the
identity of the block `g`, after identifying the blocks `g e`, `e g` and `g`. -/
def IsUnitVector (fd : F.FusionData) (v : Fin (F.bondDim 1) → ℂ) : Prop :=
  ∀ g (b : Fin (F.bondDim g)) (d : Fin (F.bondDim (g * 1))) (d' : Fin (F.bondDim (1 * g))),
    (∑ l, v l * fd.W g 1 (finProdFinEquiv (b, l)) d =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (mul_one g)) d) b) ∧
    (∑ l, fd.V g 1 d (finProdFinEquiv (b, l)) * v l =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (mul_one g)) d) b) ∧
    (∑ l, v l * fd.W 1 g (finProdFinEquiv (l, b)) d' =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (one_mul g)) d') b) ∧
    (∑ l, fd.V 1 g d' (finProdFinEquiv (l, b)) * v l =
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)
        (Fin.cast (congrArg F.bondDim (one_mul g)) d') b)

/-- **The matrices `Z_g`** (arXiv:2209.07355, `eq:Zmatrix`, lines 612–631): `Z_g` maps the block
`g` to the block `g⁻¹`, and bending the leg `g⁻¹` of `W⁻¹_{g⁻¹,h}` through `Z_g` gives `W_{g,g⁻¹h}`:
`W_{g,g⁻¹h}((b, c), d) = Σ_f Z_g(f, b) W⁻¹_{g⁻¹,h}(c, (f, d))`. -/
def IsZMatrix (fd : F.FusionData)
    (Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ) : Prop :=
  ∀ g h (b : Fin (F.bondDim g)) (c : Fin (F.bondDim (g⁻¹ * h)))
    (d : Fin (F.bondDim (g * (g⁻¹ * h)))),
    fd.W g (g⁻¹ * h) (finProdFinEquiv (b, c)) d =
      ∑ f, Z g f b *
        fd.V g⁻¹ h c
          (finProdFinEquiv (f, Fin.cast (congrArg F.bondDim (mul_inv_cancel_left g h)) d))

/-! ### The trivial associator is a trivial three-cocycle -/

/-- **The source's non-anomaly gives a trivial three-cocycle**: if the fusion trees coincide
(`3cocytriv`, lines 650–666), the anomaly three-cochain `ω` of `eq:3cocycle` (lines 504–517),
TNLean's `FusionData.omega`, is one. -/
theorem omega_eq_one (hF : F.IsNormalRepresentation) {fd : F.FusionData}
    (htriv : IsTrivialAssociator fd) : fd.omega = 1 :=
  funext fun ⟨g, h, k⟩ ↦ FusionData.omega_eq_one_of_leftV_eq_rightV hF (htriv g h k)

/-! ### Entries of the trees -/

section Entries

variable {m n p q : ℕ}

/-- The entries of `X ⊗ 1`. -/
theorem kronId_apply (X : Matrix (Fin m) (Fin n) ℂ) (D : ℕ) (i : Fin m) (l' : Fin D) (j : Fin n)
    (l : Fin D) :
    kronId X D (finProdFinEquiv (i, l')) (finProdFinEquiv (j, l)) =
      X i j * (1 : Matrix (Fin D) (Fin D) ℂ) l' l := by
  simp [kronId, Matrix.kroneckerMap_apply]

/-- The entries of `1 ⊗ X`. -/
theorem idKron_apply (D : ℕ) (X : Matrix (Fin m) (Fin n) ℂ) (i' : Fin D) (j : Fin m) (i : Fin D)
    (l : Fin n) :
    idKron D X (finProdFinEquiv (i', j)) (finProdFinEquiv (i, l)) =
      (1 : Matrix (Fin D) (Fin D) ℂ) i' i * X j l := by
  simp [idKron, Matrix.kroneckerMap_apply]

/-- A factor `X ⊗ 1` on the right, entrywise. -/
theorem mul_kronId_apply {r : Type*} (Y : Matrix r (Fin (m * D)) ℂ) (X : Matrix (Fin m) (Fin n) ℂ)
    (a : r) (j : Fin n) (l : Fin D) :
    (Y * kronId X D) a (finProdFinEquiv (j, l)) = ∑ i, Y a (finProdFinEquiv (i, l)) * X i j := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [kronId_apply, Matrix.one_apply, mul_comm]

/-- A factor `1 ⊗ X` on the right, entrywise. -/
theorem mul_idKron_apply {r : Type*} (Y : Matrix r (Fin (D * m)) ℂ) (X : Matrix (Fin m) (Fin n) ℂ)
    (a : r) (i : Fin D) (l : Fin n) :
    (Y * idKron D X) a (finProdFinEquiv (i, l)) = ∑ j, Y a (finProdFinEquiv (i, j)) * X j l := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp [idKron_apply]
  · intro i' _ hi
    simp [idKron_apply, hi]
  · simp

/-- A factor `X ⊗ 1` on the left, entrywise. -/
theorem kronId_mul_apply {r : Type*} (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin (n * D)) r ℂ)
    (i : Fin m) (l : Fin D) (a : r) :
    (kronId X D * Y) (finProdFinEquiv (i, l)) a = ∑ j, X i j * Y (finProdFinEquiv (j, l)) a := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [kronId_apply, Matrix.one_apply]

/-- A factor `1 ⊗ X` on the left, entrywise. -/
theorem idKron_mul_apply {r : Type*} (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin (D * n)) r ℂ)
    (i : Fin D) (j : Fin m) (a : r) :
    (idKron D X * Y) (finProdFinEquiv (i, j)) a = ∑ l, X j l * Y (finProdFinEquiv (i, l)) a := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp [idKron_apply]
  · intro i' _ hi
    simp [idKron_apply, Ne.symm hi]
  · simp

/-- The bond associator on product indices. -/
theorem mulTensorAssocEquiv_apply (i : Fin m) (j : Fin n) (l : Fin p) :
    mulTensorAssocEquiv m n p (finProdFinEquiv (finProdFinEquiv (i, j), l)) =
      finProdFinEquiv (i, finProdFinEquiv (j, l)) := by
  simp [mulTensorAssocEquiv]

end Entries

section Trees

variable (fd : F.FusionData)

/-- The tree `W⁻¹_{gh,k} (W⁻¹_{g,h} ⊗ 1)`, entrywise. -/
theorem leftV_apply (g h k : G) (a : Fin (F.bondDim (g * h * k))) (i : Fin (F.bondDim g))
    (j : Fin (F.bondDim h)) (l : Fin (F.bondDim k)) :
    fd.leftV g h k a (finProdFinEquiv (finProdFinEquiv (i, j), l)) =
      ∑ e, fd.V (g * h) k a (finProdFinEquiv (e, l)) * fd.V g h e (finProdFinEquiv (i, j)) := by
  rw [FusionData.leftV, mul_kronId_apply]

/-- The tree `W⁻¹_{g,hk} (1 ⊗ W⁻¹_{h,k})`, entrywise. -/
theorem rightV_apply (g h k : G) (a : Fin (F.bondDim (g * h * k))) (i : Fin (F.bondDim g))
    (j : Fin (F.bondDim h)) (l : Fin (F.bondDim k)) :
    fd.rightV g h k a (finProdFinEquiv (finProdFinEquiv (i, j), l)) =
      ∑ e, fd.V g (h * k) (Fin.cast (congrArg F.bondDim (mul_assoc g h k)) a)
          (finProdFinEquiv (i, e)) * fd.V h k e (finProdFinEquiv (j, l)) := by
  rw [FusionData.rightV, castMat_eq_finCongr, PEquiv.toMatrix_toPEquiv_mul,
    mulTensorAssocInvMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, mulTensorAssocEquiv_apply]
  rw [mul_idKron_apply]
  rfl

/-- The tree `(W_{g,h} ⊗ 1) W_{gh,k}`, entrywise. -/
theorem leftW_apply (g h k : G) (i : Fin (F.bondDim g)) (j : Fin (F.bondDim h))
    (l : Fin (F.bondDim k)) (a : Fin (F.bondDim (g * h * k))) :
    fd.leftW g h k (finProdFinEquiv (finProdFinEquiv (i, j), l)) a =
      ∑ e, fd.W g h (finProdFinEquiv (i, j)) e * fd.W (g * h) k (finProdFinEquiv (e, l)) a := by
  rw [FusionData.leftW, kronId_mul_apply]

/-- The tree `(1 ⊗ W_{h,k}) W_{g,hk}`, entrywise. -/
theorem rightW_apply (g h k : G) (i : Fin (F.bondDim g)) (j : Fin (F.bondDim h))
    (l : Fin (F.bondDim k)) (a : Fin (F.bondDim (g * h * k))) :
    fd.rightW g h k (finProdFinEquiv (finProdFinEquiv (i, j), l)) a =
      ∑ e, fd.W h k (finProdFinEquiv (j, l)) e *
        fd.W g (h * k) (finProdFinEquiv (i, e)) (Fin.cast (congrArg F.bondDim (mul_assoc g h k)) a)
    := by
  rw [FusionData.rightW, castMat_eq_finCongr, PEquiv.mul_toMatrix_toPEquiv,
    mulTensorAssocMatrix, PEquiv.toMatrix_toPEquiv_mul]
  simp only [Matrix.submatrix_apply, id, mulTensorAssocEquiv_apply]
  rw [idKron_mul_apply]
  rfl

end Trees

/-! ### The trees of the tensors `W` -/

section TreesW

variable {fd : F.FusionData}

omit [Group G] [Fintype α] in
/-- The tensor of a group element is the tensor of an equal element, after identifying the bond
spaces. -/
theorem tensor_eq_castMat {a b : G} (e : a = b) (p : α × α) :
    F.tensor a p = F.castMat e.symm * F.tensor b p * F.castMat e := by
  subst e
  simp

/-- The letters of the triple product `(T_g T_h) T_k` through the tree `W⁻¹_{gh,k} (W⁻¹_{g,h} ⊗ 1)`
(`eq:fusiontensors` twice). -/
theorem tripleTensor_eq_left (hfus : IsExactFusion fd) (g h k : G) (p : α × α) :
    F.tripleTensor g h k p = fd.leftW g h k * F.tensor (g * h * k) p * fd.leftV g h k := by
  obtain ⟨i, l⟩ := p
  have hsum : F.tripleTensor g h k (i, l) =
      kronId (fd.W g h) (F.bondDim k) * mulTensor (F.tensor (g * h)) (F.tensor k) (i, l) *
        kronId (fd.V g h) (F.bondDim k) := by
    simp only [tripleTensor, mulTensor_apply, hfus g h, kronId_mul_submatrix_sum,
      submatrix_sum_mul_kronId]
  rw [hsum, hfus (g * h) k, FusionData.leftW, FusionData.leftV]
  simp only [Matrix.mul_assoc]

/-- The letters of the triple product `(T_g T_h) T_k` through the tree `W⁻¹_{g,hk} (1 ⊗ W⁻¹_{h,k})`
and the bond associator (`eq:fusiontensors` twice). -/
theorem tripleTensor_eq_right (hfus : IsExactFusion fd) (g h k : G) (p : α × α) :
    F.tripleTensor g h k p = fd.rightW g h k * F.tensor (g * h * k) p * fd.rightV g h k := by
  obtain ⟨i, l⟩ := p
  have hS : F.tripleTensor g h k (i, l) =
      mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
        mulTensor (F.tensor g) (mulTensor (F.tensor h) (F.tensor k)) (i, l) *
        mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) := by
    rw [← mulTensor_mul_assocMatrix, Matrix.mul_assoc, mulTensorAssocMatrix_mul_invMatrix,
      Matrix.mul_one]
  have hR : mulTensor (F.tensor g) (mulTensor (F.tensor h) (F.tensor k)) (i, l) =
      idKron (F.bondDim g) (fd.W h k) * mulTensor (F.tensor g) (F.tensor (h * k)) (i, l) *
        idKron (F.bondDim g) (fd.V h k) := by
    simp only [mulTensor_apply, hfus h k, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
  rw [hS, hR, hfus g (h * k), tensor_eq_castMat (mul_assoc g h k).symm, FusionData.rightW,
    FusionData.rightV]
  simp only [Matrix.mul_assoc]

/-- **The fusion trees of the tensors `W` coincide**: with exact fusion tensors, a trivial
associator and injective tensors (arXiv:2209.07355, lines 452, 465–503 and 650–666),
`(W_{g,h} ⊗ 1) W_{gh,k} = (1 ⊗ W_{h,k}) W_{g,hk}`. The source uses this in the group law of the
local operators (lines 709–773). -/
theorem leftW_eq_rightW (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g)) (g h k : G) :
    fd.leftW g h k = fd.rightW g h k := by
  have hVW : fd.leftV g h k * fd.leftW g h k = 1 := (fd.isReduction_left g h k).mul_eq_one
  have hletter : ∀ p, (fd.leftW g h k - fd.rightW g h k) * F.tensor (g * h * k) p = 0 := by
    intro p
    have h₁ := congrArg (· * fd.leftW g h k) (tripleTensor_eq_left hfus g h k p)
    have h₂ := congrArg (· * fd.leftW g h k) (tripleTensor_eq_right hfus g h k p)
    simp only [Matrix.mul_assoc, ← htriv g h k, hVW, Matrix.mul_one] at h₁ h₂
    rw [Matrix.sub_mul, ← h₁, ← h₂, sub_self]
  let φ : Matrix (Fin (F.bondDim (g * h * k))) (Fin (F.bondDim (g * h * k))) ℂ →ₗ[ℂ]
      Matrix (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) (Fin (F.bondDim (g * h * k))) ℂ :=
    { toFun := fun X ↦ (fd.leftW g h k - fd.rightW g h k) * X
      map_add' := Matrix.mul_add _
      map_smul' := fun c X ↦ Matrix.mul_smul _ c X }
  have hle : Submodule.span ℂ (Set.range (F.tensor (g * h * k))) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun p ↦ hletter p)
  rw [(hinj _).span_eq_top] at hle
  have h1 : φ 1 = 0 := hle Submodule.mem_top
  simpa [φ, sub_eq_zero] using h1

end TreesW

/-! ### The trees with the products as variables -/

variable {fd : F.FusionData}

/-- **The trivial associator entrywise** (`3cocytriv`, lines 650–666), with the products of group
elements as variables `gh`, `hk`, `ghk`:
`Σ_e W⁻¹_{gh,k}(a, (e, l)) W⁻¹_{g,h}(e, (i, j))` equals
`Σ_e W⁻¹_{g,hk}(a, (i, e)) W⁻¹_{h,k}(e, (j, l))`. -/
theorem sum_V_mul_V (htriv : IsTrivialAssociator fd) {g h k gh hk ghk : G} (e₁ : g * h = gh)
    (e₂ : h * k = hk) (e₃ : gh * k = ghk) (e₄ : g * hk = ghk) (a : Fin (F.bondDim ghk))
    (i : Fin (F.bondDim g)) (j : Fin (F.bondDim h)) (l : Fin (F.bondDim k)) :
    ∑ e, fd.V gh k (Fin.cast (congrArg F.bondDim e₃.symm) a) (finProdFinEquiv (e, l)) *
        fd.V g h (Fin.cast (congrArg F.bondDim e₁.symm) e) (finProdFinEquiv (i, j)) =
      ∑ e, fd.V g hk (Fin.cast (congrArg F.bondDim e₄.symm) a) (finProdFinEquiv (i, e)) *
        fd.V h k (Fin.cast (congrArg F.bondDim e₂.symm) e) (finProdFinEquiv (j, l)) := by
  subst e₁ e₂ e₃
  have := congrFun (congrFun (htriv g h k) a) (finProdFinEquiv (finProdFinEquiv (i, j), l))
  rw [leftV_apply, rightV_apply] at this
  simpa using this

/-- **The fusion trees of the tensors `W` entrywise**, with the products of group elements as
variables: `Σ_e W_{g,h}((i, j), e) W_{gh,k}((e, l), a)` equals
`Σ_e W_{h,k}((j, l), e) W_{g,hk}((i, e), a)`.
-/
theorem sum_W_mul_W (hW : ∀ g h k, fd.leftW g h k = fd.rightW g h k) {g h k gh hk ghk : G}
    (e₁ : g * h = gh) (e₂ : h * k = hk) (e₃ : gh * k = ghk) (e₄ : g * hk = ghk)
    (i : Fin (F.bondDim g)) (j : Fin (F.bondDim h)) (l : Fin (F.bondDim k))
    (a : Fin (F.bondDim ghk)) :
    ∑ e, fd.W g h (finProdFinEquiv (i, j)) (Fin.cast (congrArg F.bondDim e₁.symm) e) *
        fd.W gh k (finProdFinEquiv (e, l)) (Fin.cast (congrArg F.bondDim e₃.symm) a) =
      ∑ e, fd.W h k (finProdFinEquiv (j, l)) (Fin.cast (congrArg F.bondDim e₂.symm) e) *
        fd.W g hk (finProdFinEquiv (i, e)) (Fin.cast (congrArg F.bondDim e₄.symm) a) := by
  subst e₁ e₂ e₃
  have := congrFun (congrFun (hW g h k) (finProdFinEquiv (finProdFinEquiv (i, j), l))) a
  rw [leftW_apply, rightW_apply] at this
  simpa using this

/-- **`eq:Zmatrix` with variables**: for `g x = y`,
`W_{g,x}((b, c), d) = Σ_f Z_g(f, b) W⁻¹_{g⁻¹,y}(c, (f, d))`. -/
theorem W_apply_eq_sum_Z_mul_V {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ}
    (hZ : IsZMatrix fd Z) {g x y : G} (e : g * x = y) (e' : g⁻¹ * y = x) (b : Fin (F.bondDim g))
    (c : Fin (F.bondDim x)) (d : Fin (F.bondDim (g * x))) :
    fd.W g x (finProdFinEquiv (b, c)) d =
      ∑ f, Z g f b * fd.V g⁻¹ y (Fin.cast (congrArg F.bondDim e'.symm) c)
        (finProdFinEquiv (f, Fin.cast (congrArg F.bondDim e) d)) := by
  subst e'
  simpa using hZ g y b c d

end MPOGauging

end LGT
