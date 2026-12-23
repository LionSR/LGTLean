/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.Subgroup

/-!
# The residual symmetry after gauging a normal subgroup of a matrix product operator symmetry

Garre-Rubio and Kull gauge a normal subgroup `N` of a non-anomalous symmetry `U_g = O_{T_g}` by
matrix product operators (arXiv:2209.07355v2, lines 1015–1083), with the gauge field
`⊕_{n ∈ N} ℂ^{χ_n}` on every edge. The remaining global symmetry acts on the matter and the gauge
field through the operators `Û_g` of `eq:defUhat`: a matrix product operator of bond dimension
`χ_g`, with the tensor `T_g` on every site and, on every edge, the operator that takes the block
`n` of the gauge field to the block `g n g⁻¹`, contracting `W_{g,n}` with the right leg of `T_g`
at the site to its left and `W⁻¹_{gng⁻¹,g}` with the left leg of `T_g` at the site to its right.

On the edge, this operator is the product `L_g^{b'} R_g^b` of the edge factors of the local
operator `û_g` (`LGT.MPOGauging.leftEdge`, `LGT.MPOGauging.rightEdge`): `R_g^b` fuses the
virtual index `b` of `T_g` into the block `n` and `L_g^{b'}` splits off the index `b'`. The
operator `LGT.MPOGauging.uhatEdge fd g b b' = L_g^{b'} R_g^b` acts on the whole gauge field
`⊕_{x ∈ G} ℂ^{χ_x}`; `Û_g` uses its blocks in `N`.

This file proves the group law `eq:Uhatgrouprop` (proof at lines 1919–1975): from the
commutation `R_g^b L_h^{b'} = L_h^{b'} R_g^b` of `eq:commUsimp`, the product
`(L_g^{b₁'} R_g^{b₁}) (L_h^{b₂'} R_h^{b₂})` is `(L_g^{b₁'} L_h^{b₂'}) (R_g^{b₁} R_h^{b₂})`, and the
fusion tensors `W_{g,h}` and `W⁻¹_{g,h}` fuse the two pairs into `L_{gh}` and `R_{gh}`
(`LGT.MPOGauging.sum_smul_uhatEdge_mul_uhatEdge`). Normality of `N` keeps the intermediate
block `g⁻¹ x g` of the gauge field in `N`.

The hypotheses are those of the source: a finite group, a normal subgroup (line 1018), injective
tensors `T_g` (line 452, for the trees of the tensors `W`, `LGT.MPOGauging.leftW_eq_rightW`),
exact fusion tensors (`eq:fusiontensors`), the trivial associator (`3cocytriv`) and the matrices
`Z_g` (`eq:Zmatrix`, for `eq:commUsimp`). The periodic chain has `L ≥ 1` sites.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 1015–1083 and 1919–2094.

## Main definitions

* `LGT.MPOGauging.uhatEdge` — the edge operator `L_g^{b'} R_g^b` of `eq:defUhat`.
* `LGT.MPOGauging.edgeIncl` — the blocks of `N` among the blocks of `G`.
* `LGT.MPOGauging.uhatTensor`, `LGT.MPOGauging.uhat` — the tensor of `Û_g` and `Û_g`.

## Main results

* `LGT.MPOGauging.sum_smul_uhatEdge_mul_uhatEdge` — the edge operators under the group law.
* `LGT.MPOGauging.mpo_eq_of_factor` — two tensors `Q X_p` and `X_p Q` give the same periodic
  operator.
* `LGT.MPOGauging.uhat_mul` — `Û_g Û_h = Û_{gh}` (`eq:Uhatgrouprop`).
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  {F : GroupFamily G α}

/-! ### The edge operator -/

/-- **The edge operator of `Û_g`** (arXiv:2209.07355, `eq:defUhat`, lines 1037–1067): for the
right virtual index `b` of `T_g` at the site to the left of the edge and the left virtual index
`b'` of `T_g` at the site to its right, the operator `L_g^{b'} R_g^b` on `⊕_x ℂ^{χ_x}`:
`|y, c⟩ ↦ Σ_{e, a} W_{g,y}((b, c), e) W⁻¹_{x,g}(e, (a, b')) |x, a⟩` with `x g = g y`. -/
noncomputable def uhatEdge (fd : F.FusionData) (g : G) (b b' : Fin (F.bondDim g)) :
    Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
  leftEdge fd g b' * rightEdge fd g b

variable {fd : F.FusionData}

/-- The edge operator of `Û_g` maps the block `y` to the block `g y g⁻¹`. -/
theorem uhatEdge_apply_eq_zero (g : G) (b b' : Fin (F.bondDim g)) {p q : EdgeIndex F}
    (h : ¬ g * q.1 = p.1 * g) : uhatEdge fd g b b' p q = 0 := by
  rw [uhatEdge, leftEdge_mul_rightEdge_apply]
  simp [h]

/-- **The edge operators under the group law** (arXiv:2209.07355, the display proving
`eq:Uhatgrouprop`, lines 1919–1975): contracting `(L_g^{b₁'} R_g^{b₁}) (L_h^{b₂'} R_h^{b₂})` with
`W⁻¹_{g,h}` on `(b₁, b₂)` and with `W_{g,h}` on `(b₁', b₂')` gives `L_{gh}^{c'} R_{gh}^c`. -/
theorem sum_smul_uhatEdge_mul_uhatEdge
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (hW : ∀ g h k, fd.leftW g h k = fd.rightW g h k)
    (g h : G) (c c' : Fin (F.bondDim (g * h))) :
    ∑ b₁, ∑ b₂, ∑ b₁', ∑ b₂',
        (fd.V g h c (finProdFinEquiv (b₁, b₂)) * fd.W g h (finProdFinEquiv (b₁', b₂')) c') •
          (uhatEdge fd g b₁ b₁' * uhatEdge fd h b₂ b₂') =
      uhatEdge fd (g * h) c c' := by
  have hmul : ∀ b₁ b₁' b₂ b₂', uhatEdge fd g b₁ b₁' * uhatEdge fd h b₂ b₂' =
      (leftEdge fd g b₁' * leftEdge fd h b₂') * (rightEdge fd g b₁ * rightEdge fd h b₂) := by
    intro b₁ b₁' b₂ b₂'
    simp only [uhatEdge, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rightEdge fd g b₁), rightEdge_mul_leftEdge hZ htriv,
      Matrix.mul_assoc]
  rw [uhatEdge, ← sum_W_smul_leftEdge_mul_leftEdge htriv g h c',
    ← sum_V_smul_rightEdge_mul_rightEdge hW g h c]
  simp only [hmul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ### The blocks of a subgroup -/

variable (F) in
/-- **The blocks of a subgroup among the blocks of the group**: the basis vector `|n, a⟩` of the
gauge field `⊕_{n ∈ N} ℂ^{χ_n}` of the gauged subgroup (arXiv:2209.07355, line 1036) as a basis
vector of `⊕_{x ∈ G} ℂ^{χ_x}`. -/
def edgeIncl (N : Subgroup G) (y : EdgeIndex (F.comap N.subtype)) : EdgeIndex F :=
  ⟨y.1, y.2⟩

omit [DecidableEq G] [Fintype α] in
/-- A sum over the blocks of a subgroup is the sum over all blocks of a function vanishing off
the subgroup. -/
theorem sum_edgeIncl (N : Subgroup G) [Fintype N] (f : EdgeIndex F → ℂ)
    (hf : ∀ w : EdgeIndex F, w.1 ∉ N → f w = 0) :
    ∑ y, f (edgeIncl F N y) = ∑ w, f w := by
  classical
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  let φ : G → ℂ := fun x ↦ ∑ a : Fin (F.bondDim x), f ⟨x, a⟩
  change ∑ n : N, φ n = ∑ x, φ x
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ N)) (by simp) φ]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
  exact Finset.sum_eq_zero fun a _ ↦ hf ⟨x, a⟩ (by simpa using hx)

/-- **Normality keeps the gauge field in the subgroup**: the edge operator of `Û_g` vanishes
between a block `x ∈ N` and a block outside `N`, since `g y = x g` gives `y = g⁻¹ x g`. -/
theorem uhatEdge_edgeIncl_eq_zero {N : Subgroup G} (hN : N.Normal) (g : G)
    (b b' : Fin (F.bondDim g)) (x : EdgeIndex (F.comap N.subtype)) (w : EdgeIndex F)
    (hw : w.1 ∉ N) : uhatEdge fd g b b' (edgeIncl F N x) w = 0 := by
  refine uhatEdge_apply_eq_zero g b b' fun h ↦ hw ?_
  have hy : w.1 = g⁻¹ * (x.1 : G) * g⁻¹⁻¹ := by
    rw [inv_inv, mul_assoc]
    exact eq_inv_mul_iff_mul_eq.2 h
  rw [hy]
  exact hN.conj_mem _ x.1.2 _

/-! ### The operators `Û_g` -/

/-- The edge matrix of `Û_g` between the blocks `x` and `y` of the gauge field of `N`: the matrix
`(b, b') ↦ ⟨x| L_g^{b'} R_g^b |y⟩` in the virtual indices of `T_g`. -/
noncomputable def uhatBond (fd : F.FusionData) (N : Subgroup G) (g : G)
    (x y : EdgeIndex (F.comap N.subtype)) : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ :=
  Matrix.of fun b b' ↦ uhatEdge fd g b b' (edgeIncl F N x) (edgeIncl F N y)

/-- **The tensor of `Û_g`** (arXiv:2209.07355, `eq:defUhat`): on a site and the edge to its
right, with matter indices `(σ, τ)` and gauge-field indices `(x, y)` in the blocks of `N`, the
letter `T_g^{στ} K_g(x, y)`, with `K_g(x, y)` the edge matrix `LGT.MPOGauging.uhatBond`. -/
noncomputable def uhatTensor (fd : F.FusionData) (N : Subgroup G) (g : G) :
    MPTensor ((α × EdgeIndex (F.comap N.subtype)) × (α × EdgeIndex (F.comap N.subtype)))
      (Fin (F.bondDim g)) :=
  fun p ↦ F.tensor g (p.1.1, p.2.1) * uhatBond fd N g p.1.2 p.2.2

/-- **The operators `Û_g`** (arXiv:2209.07355, `eq:defUhat`, lines 1037–1067) on the periodic
chain of `L` sites with the gauge field of the normal subgroup `N`: the periodic matrix product
operator of `LGT.MPOGauging.uhatTensor`, acting on the configurations of the matter and the gauge
field as `LGT.MPOGauging.gaugingMap`. -/
noncomputable def uhat (fd : F.FusionData) (N : Subgroup G) (g : G) (L : ℕ) :
    Matrix (Fin L → α × EdgeIndex (F.comap N.subtype)) (Fin L → α × EdgeIndex (F.comap N.subtype))
      ℂ :=
  mpo (uhatTensor fd N g) L

/-- **Periodic operators of tensors `Q X_p` and `X_p Q` coincide**, for a rectangular `Q`: the
cyclicity of the trace along the chain. -/
theorem mpo_eq_of_factor {β : Type*} {D₁ D₂ L : ℕ} [NeZero L] {M : MPTensor (β × β) (Fin D₁)}
    {M' : MPTensor (β × β) (Fin D₂)} (Q : Matrix (Fin D₁) (Fin D₂) ℂ)
    (X : β × β → Matrix (Fin D₂) (Fin D₁) ℂ) (hM : ∀ p, M p = Q * X p)
    (hM' : ∀ p, X p * Q = M' p) : mpo M L = mpo M' L := by
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry, evalWord_ofFn, hM, ← hM']
  exact trace_list_prod_ofFn_mul_comm Q _

/-- **The edge matrices under the group law** (arXiv:2209.07355, lines 1919–1975):
`W⁻¹_{g,h} (Σ_y K_g(x, y) ⊗ K_h(y, z)) W_{g,h} = K_{gh}(x, z)`, the intermediate block `y`
ranging over `N`. -/
theorem V_mul_sum_uhatBond_mul_W {N : Subgroup G} [Fintype N] (hN : N.Normal)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (hW : ∀ g h k, fd.leftW g h k = fd.rightW g h k)
    (g h : G) (x z : EdgeIndex (F.comap N.subtype)) :
    fd.V g h * (∑ y, uhatBond fd N g x y ⊗ₖ uhatBond fd N h y z).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm * fd.W g h =
      uhatBond fd N (g * h) x z := by
  ext c c'
  have hE : ∀ b₁ b₂ b₁' b₂', ∑ y, (uhatBond fd N g x y ⊗ₖ uhatBond fd N h y z)
      (b₁, b₂) (b₁', b₂') = ∑ j, uhatEdge fd g b₁ b₁' (edgeIncl F N x) j *
        uhatEdge fd h b₂ b₂' j (edgeIncl F N z) := by
    intro b₁ b₂ b₁' b₂'
    simp only [Matrix.kroneckerMap_apply, uhatBond, Matrix.of_apply]
    exact sum_edgeIncl N (fun w ↦ uhatEdge fd g b₁ b₁' (edgeIncl F N x) w *
      uhatEdge fd h b₂ b₂' w (edgeIncl F N z))
      fun w hw ↦ by rw [uhatEdge_edgeIncl_eq_zero hN g b₁ b₁' x w hw, zero_mul]
  rw [uhatBond, Matrix.of_apply, ← sum_smul_uhatEdge_mul_uhatEdge hZ htriv hW g h c c']
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b₁ _ ↦ ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b₂ _ ↦ ?_)
  refine Finset.sum_congr rfl fun b₁' _ ↦ Finset.sum_congr rfl fun b₂' _ ↦ ?_
  rw [hE]
  ring

/-- **The group law of `Û_g`** (arXiv:2209.07355, `eq:Uhatgrouprop`, proof at lines 1919–1975):
`Û_g Û_h = Û_{gh}` on the periodic chain with the gauge field of a normal subgroup `N`, for
exact fusion tensors (`eq:fusiontensors`), a trivial associator (`3cocytriv`), injective tensors
`T_g` (line 452) and the matrices `Z_g` (`eq:Zmatrix`). Stacking `T_h` under `T_g` is fused into
`T_{gh}` by `W_{g,h}`, and the fusion tensors turn the stacked edge matrices into those of
`Û_{gh}` (`LGT.MPOGauging.V_mul_sum_uhatBond_mul_W`). -/
theorem uhat_mul {N : Subgroup G} [Fintype N] (hN : N.Normal) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {L : ℕ} [NeZero L] (g h : G) :
    uhat fd N g L * uhat fd N h L = uhat fd N (g * h) L := by
  have hW := leftW_eq_rightW hfus htriv hinj
  rw [uhat, uhat, ← mpo_mulTensor, uhat]
  refine mpo_eq_of_factor (fd.W g h) (fun p ↦ F.tensor (g * h) (p.1.1, p.2.1) * fd.V g h *
    (∑ y, uhatBond fd N g p.1.2 y ⊗ₖ uhatBond fd N h y p.2.2).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm) (fun p ↦ ?_) (fun p ↦ ?_)
  · obtain ⟨⟨σ, x⟩, ⟨ρ, z⟩⟩ := p
    have hT : (∑ τ, F.tensor g (σ, τ) ⊗ₖ F.tensor h (τ, ρ)).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm = fd.W g h * F.tensor (g * h) (σ, ρ) * fd.V g h := by
      rw [← mulTensor_apply]
      exact hfus g h (σ, ρ)
    have hsum : ∑ j : α × EdgeIndex (F.comap N.subtype),
        uhatTensor fd N g ((σ, x), j) ⊗ₖ uhatTensor fd N h (j, (ρ, z)) =
        (∑ τ, F.tensor g (σ, τ) ⊗ₖ F.tensor h (τ, ρ)) *
          ∑ y, uhatBond fd N g x y ⊗ₖ uhatBond fd N h y z := by
      simp only [uhatTensor, Matrix.mul_kronecker_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    rw [mulTensor_apply, hsum, ← Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _, hT]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fd.V g h), V_mul_sum_uhatBond_mul_W hN hZ htriv hW]
    rfl

end MPOGauging

end LGT
