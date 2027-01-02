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

This file proves the group law `eq:Uhatgrouprop` (proof at lines 1919–1968): from the
commutation `R_g^b L_h^{b'} = L_h^{b'} R_g^b` of `eq:commUsimp`, the product
`(L_g^{b₁'} R_g^{b₁}) (L_h^{b₂'} R_h^{b₂})` is `(L_g^{b₁'} L_h^{b₂'}) (R_g^{b₁} R_h^{b₂})`, and the
fusion tensors `W_{g,h}` and `W⁻¹_{g,h}` fuse the two pairs into `L_{gh}` and `R_{gh}`
(`LGT.MPOGauging.sum_smul_uhatEdge_mul_uhatEdge`). Normality of `N` keeps the intermediate
block `g⁻¹ x g` of the gauge field in `N`.

It then proves `eq:UhatGNprop`, `Û_g 𝒢_N = 𝒢_N U_g` (proof at lines 1970–2094), from the explicit
form `eq:gaugeop` of the gauging map `𝒢_N` of the restricted symmetry on both sides. On the left,
`T_g` over `⊕_{n ∈ N} T_n` fuses into `⊕_n T_{gn}` by the tensors `W_{g,n}`
(`LGT.MPOGauging.sum_kronecker_blockTensor_comap`); on the right, `⊕_{n ∈ N} T_n` over `T_g`
fuses into `⊕_n T_{ng}` by `W_{n,g}` (`LGT.MPOGauging.sum_blockTensor_comap_kronecker`). After
moving the fusion tensors around the trace, both sides carry the edge tensors of `G` on the coset
`gN = Ng` (`LGT.MPOGauging.leftFusionV_mul_sum_eq_fusionV_mul_edgeTensor`), which is the
relabelling `n ↦ g n g⁻¹` of the source. Combined with `𝒢_N U_n = 𝒢_N` and `û^{[i]}_n 𝒢_N = 𝒢_N`
(`LGT.MPOGauging.gaugingMap_subtype_mul_mpo`,
`LGT.MPOGauging.placeOp_localOp_mul_gaugingMap_subtype`), this gives the residual `G/N`
symmetry of the display after `eq:UhatGNprop` (lines 1079–1083).

The hypotheses are those of the source: a finite group, a normal subgroup (line 1017), exact
fusion tensors (`eq:fusiontensors`), the trivial associator (`3cocytriv`), the matrices `Z_g`
(`eq:Zmatrix`, for `eq:commUsimp` and `eq:Zmatrix` in the gauging map) and the vector `|v⟩` of
the gauging map. Injectivity of the tensors `T_g` (line 452) is used for the group law, through
the trees of the tensors `W` (`LGT.MPOGauging.leftW_eq_rightW`), and for the residual symmetry,
through `û^{[i]}_n 𝒢_N = 𝒢_N`; `eq:UhatGNprop` itself does not use it. The periodic chain has
`L ≥ 1` sites for the group law and `L ≥ 2` wherever the gauging map enters, as for the gauging
map itself.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 1015–1083 and 1919–2094.

## Main definitions

* `LGT.MPOGauging.uhatEdge` — the edge operator `L_g^{b'} R_g^b` of `eq:defUhat`.
* `LGT.MPOGauging.edgeIncl` — the blocks of `N` among the blocks of `G`.
* `LGT.MPOGauging.uhatTensor`, `LGT.MPOGauging.uhat` — the tensor of `Û_g` and `Û_g`.
* `LGT.MPOGauging.leftFusionW`, `LGT.MPOGauging.leftFusionV` — the fusion of `T_g` with
  `⊕_x T_x` from the left, the counterparts of `LGT.MPOGauging.fusionW`,
  `LGT.MPOGauging.fusionV`.

## Main results

* `LGT.MPOGauging.sum_smul_uhatEdge_mul_uhatEdge` — the edge operators under the group law.
* `LGT.MPOGauging.mpo_eq_of_factor` — two tensors `Q X_p` and `X_p Q` give the same periodic
  operator.
* `LGT.MPOGauging.uhat_mul` — `Û_g Û_h = Û_{gh}` (`eq:Uhatgrouprop`).
* `LGT.MPOGauging.uhat_mul_gaugingMap` — `Û_g 𝒢_N = 𝒢_N U_g` (`eq:UhatGNprop`).
* `LGT.MPOGauging.uhat_mul_localOp_mul_gaugingMap` — `Û_g (Π_i û^{[i]}_{n_i}) 𝒢_N = 𝒢_N U_{g'}`
  for `g' ∈ gN`.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  {F : GroupFamily G α}

/-! ### The edge operator -/

/-- **The edge operator of `Û_g`** (arXiv:2209.07355, `eq:defUhat`, lines 1036–1070): for the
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

/-- **The edge operators under the group law** (arXiv:2209.07355, lines 1919–1968,
the display proving `eq:Uhatgrouprop`): contracting `(L_g^{b₁'} R_g^{b₁}) (L_h^{b₂'} R_h^{b₂})` with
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
gauge field `⊕_{n ∈ N} ℂ^{χ_n}` of the gauged subgroup (arXiv:2209.07355, line 1035) as a basis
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
  exact hN.conj_mem _ x.1.property _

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

/-- **The operators `Û_g`** (arXiv:2209.07355, `eq:defUhat`, lines 1036–1070) on the periodic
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

/-- **The edge matrices under the group law** (arXiv:2209.07355, lines 1919–1968):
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

/-- **The group law of `Û_g`** (arXiv:2209.07355, `eq:Uhatgrouprop`, proof at lines 1919–1968):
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

/-! ### Fusion from the left -/

/-- The fusion tensors `W_{g,x}` for all `x`, from the block `g x` to the bond space of `T_g`
tensored with the block `x`: the entry at `((b, β), u)` is `⟨u| R_g^b |β⟩`. -/
noncomputable def leftFusionW (fd : F.FusionData) (g : G) :
    Matrix (Fin (F.bondDim g) × EdgeIndex F) (EdgeIndex F) ℂ :=
  Matrix.of fun p u ↦ rightEdge fd g p.1 u p.2

/-- The fusion tensors `W⁻¹_{g,x}` for all `x`, from the bond space of `T_g` tensored with the
block `x` to the block `g x`. -/
noncomputable def leftFusionV (fd : F.FusionData) (g : G) :
    Matrix (EdgeIndex F) (Fin (F.bondDim g) × EdgeIndex F) ℂ :=
  Matrix.of fun u p ↦ if h : g * p.2.1 = u.1 then
    fd.V g p.2.1 (Fin.cast (congrArg F.bondDim h.symm) u.2) (finProdFinEquiv (p.1, p.2.2)) else 0

/-- `W⁻¹_{g,x} W_{g,x} = 1` for all `x` (`orthoMPOG`). -/
theorem leftFusionV_mul_leftFusionW (g : G) : leftFusionV fd g * leftFusionW fd g = 1 := by
  ext ⟨k, a⟩ ⟨k', a'⟩
  obtain ⟨m, rfl⟩ : ∃ m, g * m = k := ⟨g⁻¹ * k, mul_inv_cancel_left g k⟩
  obtain ⟨m', rfl⟩ : ∃ m', g * m' = k' := ⟨g⁻¹ * k', mul_inv_cancel_left g k'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [leftFusionV, leftFusionW, rightEdge, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.sum_eq_single m]
  · by_cases hm : m = m'
    · subst hm
      simp only [Fin.cast_eq_self, dite_true]
      rw [sum_V_mul_W]
      simp [Matrix.one_apply]
    · have hm' : g * m ≠ g * m' := fun h ↦ hm (mul_left_cancel h)
      simp [hm']
  · intro x _ hx
    have hx' : ¬ g * x = g * m := fun h ↦ hx (mul_left_cancel h)
    simp [hx']
  · simp

/-- **Fusing the left edge factors from the left** (arXiv:2209.07355, `eq:trivial3ortho`):
`Σ_{b, β} ⟨γ| R_g^b |β⟩ L_g^b L_β = L_γ`. -/
theorem sum_leftFusionW_smul (htriv : IsTrivialAssociator fd) (g : G) (γ : EdgeIndex F) :
    ∑ p, leftFusionW fd g p γ • (leftEdge fd g p.1 * leftEdge fd p.2.1 p.2.2) =
      leftEdge fd γ.1 γ.2 := by
  obtain ⟨k, c⟩ := γ
  obtain ⟨m, rfl⟩ : ∃ m, g * m = k := ⟨g⁻¹ * k, mul_inv_cancel_left g k⟩
  rw [Fintype.sum_prod_type]
  simp only [leftFusionW, rightEdge, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.sum_eq_single m]
  · simp only [Fin.cast_eq_self, dite_true]
    exact sum_W_smul_leftEdge_mul_leftEdge htriv g m c
  · intro x _ hx
    have hx' : ¬ g * x = g * m := fun h ↦ hx (mul_left_cancel h)
    simp [hx']
  · simp

/-- **Exact fusion on the direct sum, from the left** (arXiv:2209.07355, `eq:fusiontensors`):
stacking `⊕_x T_x` under `T_g` gives `⊕_x W_{g,x} T_{gx} W⁻¹_{g,x}`. -/
theorem sum_kronecker_blockTensor (hfus : IsExactFusion fd) (g : G) (σ τ : α) :
    ∑ s, F.tensor g (σ, s) ⊗ₖ blockTensor F (s, τ) =
      leftFusionW fd g * blockTensor F (σ, τ) * leftFusionV fd g := by
  ext ⟨b, ⟨m, a⟩⟩ ⟨b', ⟨m', a'⟩⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_sigma,
    leftFusionW, leftFusionV, rightEdge, Matrix.of_apply, dite_mul, mul_dite, zero_mul, mul_zero,
    Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq, Finset.mem_univ, ite_true,
    Fin.cast_eq_self]
  by_cases hm : m = m'
  · subst hm
    have hT := congrArg (fun M ↦ M (finProdFinEquiv (b, a)) (finProdFinEquiv (b', a')))
      (hfus g m (σ, τ))
    simp only [mulTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.mul_apply] at hT
    simp only [blockTensor, Matrix.blockDiagonal'_apply_eq, hT]
  · have hm' : g * m ≠ g * m' := fun e ↦ hm (mul_left_cancel e)
    simp [blockTensor, Matrix.blockDiagonal'_apply_ne _ _ _ hm,
      Matrix.blockDiagonal'_apply_ne _ _ _ hm']

/-- **The edge tensors under `Û_g`** (arXiv:2209.07355, lines 1970–2094, the display proving
`eq:UhatGNprop`): stacking the edge matrices of `Û_g` on the edge tensors `E_w` of the gauged
state and fusing with `W_{g,·}` gives back the edge tensor:
`W⁻¹_g (Σ_w K_g(z, w) ⊗ E_w) W_g = E_z`. -/
theorem leftFusionV_mul_sum_mul_leftFusionW
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) (g : G) (z : EdgeIndex F) :
    leftFusionV fd g * (∑ w, (Matrix.of fun b b' ↦ uhatEdge fd g b b' z w) ⊗ₖ edgeTensor fd w) *
      leftFusionW fd g = edgeTensor fd z := by
  ext γ' γ
  have hM : ∀ b β' p', (∑ w, (Matrix.of fun b b' ↦ uhatEdge fd g b b' z w) ⊗ₖ edgeTensor fd w)
      (b, β') p' = (leftEdge fd g p'.1 * leftEdge fd p'.2.1 p'.2.2 * rightEdge fd g b) z β' := by
    intro b β' p'
    rw [Matrix.mul_assoc, ← rightEdge_mul_leftEdge hZ htriv, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, edgeTensor]
    rfl
  have hMJ : ∀ b β', ((∑ w, (Matrix.of fun b b' ↦ uhatEdge fd g b b' z w) ⊗ₖ edgeTensor fd w) *
      leftFusionW fd g) (b, β') γ = (leftEdge fd γ.1 γ.2 * rightEdge fd g b) z β' := by
    intro b β'
    rw [← sum_leftFusionW_smul htriv g γ, Finset.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [hM, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hMJ, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hJ : ∀ t, ∑ p, leftFusionV fd g γ' p * (leftEdge fd γ.1 γ.2 z t * rightEdge fd g p.1 t p.2) =
      leftEdge fd γ.1 γ.2 z t * (leftFusionV fd g * leftFusionW fd g) γ' t := by
    intro t
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [leftFusionW, Matrix.of_apply]
    ring
  simp only [hJ, leftFusionV_mul_leftFusionW, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-! ### The gauged subgroup inside the group -/

omit [Fintype G] [DecidableEq G] [Fintype α] in
/-- The blocks of a subgroup are distinct blocks of the group. -/
theorem edgeIncl_injective (N : Subgroup G) : Function.Injective (edgeIncl F N) := by
  rintro ⟨n, a⟩ ⟨n', a'⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : n = n' := Subtype.ext h₁
  obtain rfl := eq_of_heq h₂
  rfl

/-- A sum over the image of an injective map of a function whose nonzero values lie in the image
exactly when a condition `a` holds. -/
theorem sum_comp_of_injective {ι' ι : Type*} [Fintype ι'] [Fintype ι] {e : ι' → ι}
    (he : Function.Injective e) (a : Prop) [Decidable a] (f : ι → ℂ)
    (hf : ∀ i, f i ≠ 0 → (i ∈ Set.range e ↔ a)) :
    ∑ q, f (e q) = if a then ∑ i, f i else 0 := by
  split_ifs with h
  · refine Fintype.sum_of_injective e he _ f (fun i hi ↦ ?_) fun _ ↦ rfl
    by_contra hne
    exact hi ((hf i hne).2 h)
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_contra hne
    exact h ((hf _ hne).1 ⟨q, rfl⟩)

omit [Fintype G] [Fintype α] in
/-- The direct sum `⊕_{n ∈ N} T_n` of the restricted symmetry is the corresponding block of
`⊕_{x ∈ G} T_x`. -/
theorem blockTensor_comap (N : Subgroup G) (p : α × α) :
    blockTensor (F.comap N.subtype) p =
      (blockTensor F p).submatrix (edgeIncl F N) (edgeIncl F N) := by
  ext ⟨n, a⟩ ⟨n', a'⟩
  by_cases h : n = n'
  · subst h
    exact (Matrix.blockDiagonal'_apply_eq (fun g : N ↦ (F.comap N.subtype).tensor g p) n a
      a').trans (Matrix.blockDiagonal'_apply_eq (fun g : G ↦ F.tensor g p) (n : G) a a').symm
  · have h' : (n : G) ≠ n' := fun e ↦ h (Subtype.ext e)
    exact (Matrix.blockDiagonal'_apply_ne (fun g : N ↦ (F.comap N.subtype).tensor g p) a a'
      h).trans (Matrix.blockDiagonal'_apply_ne (fun g : G ↦ F.tensor g p)
        (a : Fin (F.bondDim n)) (a' : Fin (F.bondDim n')) h').symm

omit [Fintype G] in
/-- The left edge factors of the restricted symmetry are those of the symmetry on the blocks of
the subgroup. -/
theorem leftEdge_comap {N : Subgroup G} (n : N) (a : Fin (F.bondDim n))
    (y y' : EdgeIndex (F.comap N.subtype)) :
    leftEdge (fd.comap N.subtype) n a y y' =
      leftEdge fd n a (edgeIncl F N y) (edgeIncl F N y') := by
  by_cases h : y.1 * n = y'.1
  · have h' : (y.1 : G) * n = y'.1 := by rw [← h]; rfl
    simp only [leftEdge, Matrix.of_apply, h, h', dite_true, edgeIncl, comap_V_apply]
    rfl
  · have h' : ¬ (y.1 : G) * n = y'.1 := fun e ↦ h (Subtype.ext e)
    simp only [leftEdge, Matrix.of_apply, h, h', dite_false, edgeIncl]

omit [Fintype G] in
/-- The edge tensors of the restricted symmetry are blocks of those of the symmetry. -/
theorem edgeTensor_comap {N : Subgroup G} (y : EdgeIndex (F.comap N.subtype)) :
    edgeTensor (fd.comap N.subtype) y =
      (edgeTensor fd (edgeIncl F N y)).submatrix (edgeIncl F N) (edgeIncl F N) := by
  ext β' β
  exact leftEdge_comap β.1 β.2 y β'

omit [Fintype G] [DecidableEq G] [Fintype α] in
/-- A pair of a virtual index and a block of the group is the image of a pair with a block of the
subgroup exactly when its block lies in the subgroup. -/
theorem mem_range_prodMap_edgeIncl {N : Subgroup G} {β : Type*} (p : β × EdgeIndex F) :
    p ∈ Set.range (Prod.map id (edgeIncl F N)) ↔ p.2.1 ∈ N := by
  constructor
  · rintro ⟨q, rfl⟩
    exact q.2.1.property
  · intro h
    exact ⟨(p.1, ⟨⟨p.2.1, h⟩, p.2.2⟩), rfl⟩

omit [Fintype G] [DecidableEq G] [Fintype α] in
/-- A pair of a block of the group and a virtual index is the image of a pair with a block of the
subgroup exactly when its block lies in the subgroup. -/
theorem mem_range_prodMap_edgeIncl' {N : Subgroup G} {β : Type*} (p : EdgeIndex F × β) :
    p ∈ Set.range (Prod.map (edgeIncl F N) id) ↔ p.1.1 ∈ N := by
  constructor
  · rintro ⟨q, rfl⟩
    exact q.1.1.property
  · intro h
    exact ⟨(⟨⟨p.1.1, h⟩, p.1.2⟩, p.2), rfl⟩

/-- A product `A_e B_e C_e` of blocks along an injective `e`, when the nonzero entries of `A` in a
row `k` and of `C` in a column `k'` lie in the image of `e` exactly when `a k`, respectively
`c k'`, holds. -/
theorem submatrix_mul_submatrix_mul_submatrix_apply {κ κ' ι ι' : Type*} [Fintype ι]
    [Fintype ι'] {e : ι' → ι} (he : Function.Injective e) (A : Matrix κ ι ℂ) (B : Matrix ι ι ℂ)
    (C : Matrix ι κ' ℂ) (a : κ → Prop) [DecidablePred a] (c : κ' → Prop) [DecidablePred c]
    (hA : ∀ k i, A k i ≠ 0 → (i ∈ Set.range e ↔ a k))
    (hC : ∀ i k', C i k' ≠ 0 → (i ∈ Set.range e ↔ c k')) (k : κ) (k' : κ') :
    (A.submatrix id e * (B.submatrix e e * C.submatrix e id)) k k' =
      if a k then (if c k' then (A * (B * C)) k k' else 0) else 0 := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have hin : ∀ q, ∑ q', B (e q) (e q') * C (e q') k' =
      if c k' then ∑ i, B (e q) i * C i k' else 0 := fun q ↦
    sum_comp_of_injective he _ (fun i ↦ B (e q) i * C i k') fun i hi ↦
      hC i k' (right_ne_zero_of_mul hi)
  simp only [hin]
  rw [sum_comp_of_injective he (a k) (fun i ↦ A k i * if c k' then ∑ j, B i j * C j k' else 0)
    fun i hi ↦ hA k i (left_ne_zero_of_mul hi)]
  split_ifs <;> simp

/-- Stacking `⊕_{n ∈ N} T_n` under `T_g`, through the blocks of `G`
(`LGT.MPOGauging.sum_kronecker_blockTensor`). -/
theorem sum_kronecker_blockTensor_comap (hfus : IsExactFusion fd) (N : Subgroup G)
    (g : G) (σ τ : α) :
    ∑ s, F.tensor g (σ, s) ⊗ₖ blockTensor (F.comap N.subtype) (s, τ) =
      (leftFusionW fd g).submatrix (Prod.map id (edgeIncl F N)) id * blockTensor F (σ, τ) *
        (leftFusionV fd g).submatrix id (Prod.map id (edgeIncl F N)) := by
  ext i j
  have h := congrArg (fun M ↦ M (Prod.map id (edgeIncl F N) i) (Prod.map id (edgeIncl F N) j))
    (sum_kronecker_blockTensor hfus g σ τ)
  simpa [Matrix.sum_apply, Matrix.mul_apply, blockTensor_comap, Matrix.kroneckerMap_apply]
    using h

/-- Stacking `T_g` under `⊕_{n ∈ N} T_n`, through the blocks of `G`
(`LGT.MPOGauging.sum_blockTensor_kronecker`). -/
theorem sum_blockTensor_comap_kronecker (hfus : IsExactFusion fd) (N : Subgroup G)
    (g : G) (σ τ : α) :
    ∑ s, blockTensor (F.comap N.subtype) (σ, s) ⊗ₖ F.tensor g (s, τ) =
      (fusionW fd g).submatrix (Prod.map (edgeIncl F N) id) id * blockTensor F (σ, τ) *
        (fusionV fd g).submatrix id (Prod.map (edgeIncl F N) id) := by
  ext i j
  have h := congrArg (fun M ↦ M (Prod.map (edgeIncl F N) id i) (Prod.map (edgeIncl F N) id j))
    (sum_blockTensor_kronecker hfus g σ τ)
  simpa [Matrix.sum_apply, Matrix.mul_apply, blockTensor_comap, Matrix.kroneckerMap_apply]
    using h

/-- **The edge tensors on the two sides of `eq:UhatGNprop`** (arXiv:2209.07355, lines
1970–2094): for a block `x ∈ N` of the gauge field, the edge matrices of `Û_g` stacked on the
edge tensors of `𝒢_N` and fused by `W_{g,·}` agree with the edge tensor of `𝒢_N` stacked with the
identity and fused by `W_{·,g}`: both are the edge tensor `E_x` of `G` on the blocks of the coset
`g N = N g`. -/
theorem leftFusionV_mul_sum_eq_fusionV_mul_edgeTensor {N : Subgroup G} [Fintype N]
    (hN : N.Normal) {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ}
    (hZ : IsZMatrix fd Z) (htriv : IsTrivialAssociator fd) (g : G)
    (x : EdgeIndex (F.comap N.subtype)) :
    (leftFusionV fd g).submatrix id (Prod.map id (edgeIncl F N)) *
        ((∑ y, uhatBond fd N g x y ⊗ₖ edgeTensor (fd.comap N.subtype) y) *
          (leftFusionW fd g).submatrix (Prod.map id (edgeIncl F N)) id) =
      (fusionV fd g).submatrix id (Prod.map (edgeIncl F N) id) *
        ((edgeTensor (fd.comap N.subtype) x ⊗ₖ
            (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)) *
          (fusionW fd g).submatrix (Prod.map (edgeIncl F N) id) id) := by
  classical
  have hM : (∑ y, uhatBond fd N g x y ⊗ₖ edgeTensor (fd.comap N.subtype) y) =
      (∑ w, (Matrix.of fun b b' ↦ uhatEdge fd g b b' (edgeIncl F N x) w) ⊗ₖ
        edgeTensor fd w).submatrix (Prod.map id (edgeIncl F N)) (Prod.map id (edgeIncl F N)) := by
    ext ⟨b, y'⟩ ⟨b', y⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Prod.map,
      id, uhatBond, Matrix.of_apply, edgeTensor_comap]
    exact sum_edgeIncl N (fun w ↦ uhatEdge fd g b b' (edgeIncl F N x) w *
      edgeTensor fd w (edgeIncl F N y') (edgeIncl F N y))
      fun w hw ↦ by rw [uhatEdge_edgeIncl_eq_zero hN g b b' x w hw, zero_mul]
  have hE : edgeTensor (fd.comap N.subtype) x ⊗ₖ
      (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ) =
      (edgeTensor fd (edgeIncl F N x) ⊗ₖ
        (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)).submatrix
          (Prod.map (edgeIncl F N) id) (Prod.map (edgeIncl F N) id) := by
    rw [edgeTensor_comap]
    rfl
  have hinj := edgeIncl_injective (F := F) N
  ext u u'
  rw [hM, hE, submatrix_mul_submatrix_mul_submatrix_apply (Function.injective_id.prodMap hinj)
      _ _ _ (fun u : EdgeIndex F ↦ g⁻¹ * u.1 ∈ N) (fun u : EdgeIndex F ↦ g⁻¹ * u.1 ∈ N),
    submatrix_mul_submatrix_mul_submatrix_apply (hinj.prodMap Function.injective_id)
      _ _ _ (fun u : EdgeIndex F ↦ u.1 * g⁻¹ ∈ N) (fun u : EdgeIndex F ↦ u.1 * g⁻¹ ∈ N)]
  · rw [← Matrix.mul_assoc, leftFusionV_mul_sum_mul_leftFusionW hZ htriv,
      ← Matrix.mul_assoc, fusionV_mul_edgeTensor_mul_fusionW htriv]
    simp only [hN.mem_comm_iff (a := u.1), hN.mem_comm_iff (a := u'.1)]
  · intro v p hp
    rw [mem_range_prodMap_edgeIncl']
    by_cases h : p.1.1 * g = v.1
    · rw [← h, mul_inv_cancel_right]
    · simp [fusionV, h] at hp
  · intro p v hp
    rw [mem_range_prodMap_edgeIncl']
    by_cases h : p.1.1 * g = v.1
    · rw [← h, mul_inv_cancel_right]
    · simp [fusionW, h] at hp
  · intro v p hp
    rw [mem_range_prodMap_edgeIncl]
    by_cases h : g * p.2.1 = v.1
    · rw [← h, inv_mul_cancel_left]
    · simp [leftFusionV, h] at hp
  · intro p v hp
    rw [mem_range_prodMap_edgeIncl]
    by_cases h : g * p.2.1 = v.1
    · rw [← h, inv_mul_cancel_left]
    · simp [leftFusionW, rightEdge, h] at hp

/-! ### The residual symmetry of the gauged states -/

variable [DecidableEq α]

/-- **`Û_g` intertwines the partial gauging map with `U_g`** (arXiv:2209.07355, `eq:UhatGNprop`,
proof at lines 1970–2094): `Û_g 𝒢_N = 𝒢_N U_g` for every `g ∈ G`, with `𝒢_N` the gauging map of
the symmetry restricted to the normal subgroup `N` and `U_g = mpo (F.tensor g) L`.

As in the source, the explicit form `eq:gaugeop` of `𝒢_N` is used on both sides: on the left,
`T_g` stacked over `⊕_{n ∈ N} T_n` fuses into `⊕_n T_{gn}` by `W_{g,n}`; on the right,
`⊕_{n ∈ N} T_n` stacked over `T_g` fuses into `⊕_n T_{ng}` by `W_{n,g}`. After the cyclicity of the
trace, both sides carry `⊕_{y ∈ gN} T_y` and the edge tensors of `G` on the coset `gN = Ng`
(`LGT.MPOGauging.leftFusionV_mul_sum_eq_fusionV_mul_edgeTensor`), which is the source's
relabelling `n ↦ g n g⁻¹`. The hypotheses are those of the source: a normal subgroup, exact fusion
tensors, the trivial associator, the matrices `Z_g` and the vector `|v⟩`; injectivity of the
tensors `T_g` is not used. The chain has at least two sites, as for the gauging map. -/
theorem uhat_mul_gaugingMap {N : Subgroup G} [Fintype N] (hN : N.Normal) {L : ℕ} [NeZero L]
    (hL : 1 < L) (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (g : G) :
    uhat fd N g L * gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L =
      gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L *
        mpo (F.tensor g) L := by
  have hZN := isZMatrix_comap N.subtype hZ
  have htrivN := isTrivialAssociator_comap N.subtype htriv
  have hvN := isUnitVector_comap N.subtype hv
  ext p τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [gaugingMap_apply hL hZN htrivN hvN, uhat, mpo_apply, mpoMatrixEntry, evalWord_ofFn]
  simp only [mul_left_comm _ (((Fintype.card N : ℂ))⁻¹ ^ L), mul_assoc, ← Finset.mul_sum]
  congr 1
  have hkeyL : ∀ q : Fin L → α × EdgeIndex (F.comap N.subtype),
      (List.ofFn fun k ↦ uhatTensor fd N g (p k, q k)).prod.trace *
        (List.ofFn fun k ↦ blockTensor (F.comap N.subtype) ((q k).1, τ k) *
          edgeTensor (fd.comap N.subtype) (q k).2).prod.trace =
      (List.ofFn fun k ↦ uhatTensor fd N g (p k, q k) ⊗ₖ
        (blockTensor (F.comap N.subtype) ((q k).1, τ k) *
          edgeTensor (fd.comap N.subtype) (q k).2)).prod.trace := fun q ↦ by
    rw [← Matrix.trace_kronecker, ← list_prod_ofFn_kronecker]
  have hkeyR : ∀ σ' : Fin L → α,
      (List.ofFn fun k ↦ blockTensor (F.comap N.subtype) ((p k).1, σ' k) *
          edgeTensor (fd.comap N.subtype) (p k).2).prod.trace *
        (List.ofFn fun k ↦ F.tensor g (σ' k, τ k)).prod.trace =
      (List.ofFn fun k ↦ (blockTensor (F.comap N.subtype) ((p k).1, σ' k) *
          edgeTensor (fd.comap N.subtype) (p k).2) ⊗ₖ F.tensor g (σ' k, τ k)).prod.trace :=
    fun σ' ↦ by rw [← Matrix.trace_kronecker, ← list_prod_ofFn_kronecker]
  simp only [hkeyL, hkeyR]
  rw [← Matrix.trace_sum, ← List.prod_ofFn_sum (fun k j ↦ uhatTensor fd N g (p k, j) ⊗ₖ
      (blockTensor (F.comap N.subtype) (j.1, τ k) * edgeTensor (fd.comap N.subtype) j.2)),
    ← Matrix.trace_sum, ← List.prod_ofFn_sum (fun k s ↦ (blockTensor (F.comap N.subtype)
      ((p k).1, s) * edgeTensor (fd.comap N.subtype) (p k).2) ⊗ₖ F.tensor g (s, τ k))]
  have hA : ∀ σ x τ, ∑ j : α × EdgeIndex (F.comap N.subtype),
      uhatTensor fd N g ((σ, x), j) ⊗ₖ
        (blockTensor (F.comap N.subtype) (j.1, τ) * edgeTensor (fd.comap N.subtype) j.2) =
      (leftFusionW fd g).submatrix (Prod.map id (edgeIncl F N)) id * (blockTensor F (σ, τ) *
        ((leftFusionV fd g).submatrix id (Prod.map id (edgeIncl F N)) *
          ∑ y, uhatBond fd N g x y ⊗ₖ edgeTensor (fd.comap N.subtype) y)) := by
    intro σ x τ
    rw [Fintype.sum_prod_type]
    simp only [uhatTensor, Matrix.mul_kronecker_mul]
    rw [← Finset.sum_mul_sum, sum_kronecker_blockTensor_comap hfus]
    simp only [Matrix.mul_assoc]
  have hB : ∀ σ x τ, ∑ s, (blockTensor (F.comap N.subtype) (σ, s) *
      edgeTensor (fd.comap N.subtype) x) ⊗ₖ F.tensor g (s, τ) =
      (fusionW fd g).submatrix (Prod.map (edgeIncl F N) id) id * (blockTensor F (σ, τ) *
        ((fusionV fd g).submatrix id (Prod.map (edgeIncl F N) id) *
          (edgeTensor (fd.comap N.subtype) x ⊗ₖ
            (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)))) := by
    intro σ x τ
    have hs : ∀ s, (blockTensor (F.comap N.subtype) (σ, s) * edgeTensor (fd.comap N.subtype) x) ⊗ₖ
        F.tensor g (s, τ) = (blockTensor (F.comap N.subtype) (σ, s) ⊗ₖ F.tensor g (s, τ)) *
          (edgeTensor (fd.comap N.subtype) x ⊗ₖ
            (1 : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ)) :=
      fun s ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, ← Finset.sum_mul,
      sum_blockTensor_comap_kronecker hfus]
    simp only [Matrix.mul_assoc]
  simp only [hA, hB]
  rw [trace_list_prod_ofFn_mul_comm, trace_list_prod_ofFn_mul_comm]
  simp only [Matrix.mul_assoc, leftFusionV_mul_sum_eq_fusionV_mul_edgeTensor hN hZ htriv]

/-- **The residual symmetry is `G/N`** (arXiv:2209.07355, the display after `eq:UhatGNprop`,
lines 1079–1083): `Û_g (Π_i û^{[i]}_{n_i}) 𝒢_N = 𝒢_N U_{g'}` for all `n_i ∈ N` and every `g'` in
the coset `g N`. Besides the hypotheses of `LGT.MPOGauging.uhat_mul_gaugingMap`, this uses
injective tensors `T_g` (line 452, for `û^{[i]}_n 𝒢_N = 𝒢_N`) and the representation law
`U_a U_b = U_{ab}` on the chain (line 465, for `𝒢_N U_{g'} = 𝒢_N U_{g' g⁻¹} U_g`). -/
theorem uhat_mul_localOp_mul_gaugingMap {N : Subgroup G} [Fintype N] (hN : N.Normal) {L : ℕ}
    [NeZero L] (hL : 1 < L) (hfus : IsExactFusion fd) (htriv : IsTrivialAssociator fd)
    (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    (hU : ∀ a b : G, mpo (F.tensor a) L * mpo (F.tensor b) L = mpo (F.tensor (a * b)) L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (n : Fin L → N) {g g' : G}
    (hg : g⁻¹ * g' ∈ N) :
    uhat fd N g L * ((List.ofFn fun i ↦ placeOp L i (localOp (fd.comap N.subtype) (n i)) :
        List (Matrix (Fin L → α × EdgeIndex (F.comap N.subtype))
          (Fin L → α × EdgeIndex (F.comap N.subtype)) ℂ)).prod *
        gaugingMap (fd.comap N.subtype)
          (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L) =
      gaugingMap (fd.comap N.subtype)
        (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L *
        mpo (F.tensor g') L := by
  set 𝒢 := gaugingMap (fd.comap N.subtype)
    (fun l ↦ v (Fin.cast (congrArg F.bondDim (map_one N.subtype)) l)) L
  have habs : ∀ l : List (Matrix (Fin L → α × EdgeIndex (F.comap N.subtype))
      (Fin L → α × EdgeIndex (F.comap N.subtype)) ℂ), (∀ m ∈ l, m * 𝒢 = 𝒢) → l.prod * 𝒢 = 𝒢 := by
    intro l
    induction l with
    | nil => intro _; exact Matrix.one_mul 𝒢
    | cons a l ih =>
      intro h
      rw [List.prod_cons, Matrix.mul_assoc, ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm),
        h a List.mem_cons_self]
  rw [habs _ fun m hm ↦ ?_, uhat_mul_gaugingMap hN hL hfus htriv hZ hv]
  · have hn : g' * g⁻¹ ∈ N := by
      have := hN.conj_mem _ hg g
      rwa [← mul_assoc, mul_inv_cancel, one_mul] at this
    rw [show g' = g' * g⁻¹ * g by group, ← hU, ← Matrix.mul_assoc,
      gaugingMap_subtype_mul_mpo hL N hfus htriv hZ hv hn]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
    exact placeOp_localOp_mul_gaugingMap_subtype hL N hfus htriv hinj hZ _ i (n i)

end MPOGauging

end LGT
