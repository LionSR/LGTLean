/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.Chain
import QICLean.Algebra.Matrix.MatrixCyclicPathSum
import QICLean.Algebra.Word.OrderedProduct

/-!
# The gauging map of a non-anomalous matrix product operator symmetry

Garre-Rubio and Kull gauge a non-anomalous symmetry of the periodic chain by matrix product
operators `U_g = O_{T_g}` by coupling a state to the vector `|v⟩` of `eq:vectore` on every edge
and projecting onto the states invariant under every local operator `û^{[i]}_g`
(arXiv:2209.07355v2, lines 852–857):

`𝒢 ψ = 𝒫 (ψ ⊗ |v⟩^{⊗L})`, `𝒫 = Π_i 𝒫^{[i]}`.

Here `𝒢` is the matrix `LGT.MPOGauging.gaugingMap fd v L` from the configurations of the matter
to the configurations of the matter and the gauge field (`LGT.MPOGauging.coupling` is
`ψ ↦ ψ ⊗ |v⟩^{⊗L}` and `LGT.MPOGauging.gaugeProj` is `𝒫`). This file proves:

* **the explicit form `eq:gaugeop`** (lines 859–881): the factor `R_g^{b'}` of `û^{[i]}_g` takes
  `|v⟩` to the basis vector `|g, b'⟩` (`LGT.MPOGauging.rightEdge_mulVec_unitEdge`, from
  `eq:vectore`), so that the edge `i` of the gauged state carries the fusion tensor
  `W⁻¹_{x, g_{i+1}}` of the block `x = g_i g_{i+1}⁻¹`, contracted with the right leg of `T_{g_i}`
  and the left leg of `T_{g_{i+1}}`:
  `⟨σ, x| 𝒢 |τ⟩ = |G|^{-L} Σ_{g, b, b'} Π_i (T_{g_i}^{σ_i τ_i})_{b_i b'_i}
    W⁻¹_{x_i, g_{i+1}}(b'_i, (x_i, b_{i+1}))`. In
  terms of the direct sum `𝕋 = ⊕_g T_g` (`LGT.MPOGauging.blockTensor`) and the matrices
  `E_y(β', β) = L_β(y, β')` of the edges (`LGT.MPOGauging.edgeTensor`), this is the periodic
  operator `|G|^{-L} tr(Π_i 𝕋^{σ_i τ_i} E_{x_i})` (`LGT.MPOGauging.gaugingMap_apply`);
* **gauge invariance** `𝒢 U_h = 𝒢` (`MPOgaugedinv`, lines 883–988), with
  `U_h = mpo (F.tensor h) L` the periodic matrix product operator of `T_h`
  (`LGT.MPOGauging.gaugingMap_mul_mpo`). As in the source's `eq:calc1`, stacking `T_h` under
  `T_{g_i}` is fused into `T_{g_i h}` by `eq:fusiontensors`
  (`LGT.MPOGauging.sum_blockTensor_kronecker`), the fusion tensors are absorbed into the edge
  tensors by the trivial associator `3cocytriv` and `W⁻¹ W = 1`
  (`LGT.MPOGauging.fusionV_mul_edgeTensor_mul_fusionW`), and the relabelling `g_i h → g_i` is
  the cyclicity of the trace.

The hypotheses are the source's: exact fusion tensors (`eq:fusiontensors`), the trivial
associator (`3cocytriv`), the matrices `Z_g` (`eq:Zmatrix`, for the commutation of the local
operators), and `|v⟩` (`eq:vectore`, of which only the contraction with `W_{g,e}` is used).
Injectivity of the tensors `T_g` and the group law `U_g U_h = U_{gh}` are not used. The chain has
at least two sites (`LGTLean.States.MPOGauging.Chain`).

Source: Garre-Rubio and Kull, arXiv:2209.07355v2, lines 852–988.

## Main definitions

* `LGT.MPOGauging.unitEdge` — the vector `|v⟩` on an edge.
* `LGT.MPOGauging.coupling` — `ψ ↦ ψ ⊗ |v⟩^{⊗L}`.
* `LGT.MPOGauging.gaugingMap` — the gauging map `𝒢`.
* `LGT.MPOGauging.blockTensor`, `LGT.MPOGauging.edgeTensor` — the tensors of `eq:gaugeop`.

## Main results

* `LGT.MPOGauging.list_prod_placeOp_eq_sum` — products of local operators over the chain, expanded
  over the local terms.
* `LGT.MPOGauging.weightedProd_mul_coupling_apply`, `LGT.MPOGauging.gaugingMap_apply` —
  `eq:gaugeop`, with a weight for every site and group element and for `𝒢`.
* `LGT.MPOGauging.weightedProd_mul_coupling_mul_mpo` — `U_h` relabels the weights (`eq:calc1`).
* `LGT.MPOGauging.gaugingMap_mul_mpo` — `𝒢 U_h = 𝒢` (`MPOgaugedinv`).
* `LGT.MPOGauging.placeOp_localOp_mul_gaugingMap` — `û^{[i]}_g 𝒢 = 𝒢`.
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  [DecidableEq α] {F : GroupFamily G α} {L : ℕ} [NeZero L]

/-! ### The vector `|v⟩` and the coupling -/

/-- **The vector `|v⟩` on an edge** (arXiv:2209.07355, lines 852–857): the vector `v` of the
unit block `ℂ^{χ_e}` of `⊕_x ℂ^{χ_x}`. -/
def unitEdge (v : Fin (F.bondDim 1) → ℂ) : EdgeIndex F → ℂ :=
  fun p ↦ if h : p.1 = 1 then v (Fin.cast (congrArg F.bondDim h) p.2) else 0

/-- The coupling `ψ ↦ ψ ⊗ |v⟩` at one site and its edge. -/
def couplingSite (v : Fin (F.bondDim 1) → ℂ) : Matrix (α × EdgeIndex F) α ℂ :=
  Matrix.of fun p t ↦ (1 : Matrix α α ℂ) p.1 t * unitEdge v p.2

variable (L) in
/-- **The coupling `ψ ↦ ψ ⊗ |v⟩^{⊗L}`** to the gauge field (arXiv:2209.07355, line 855). -/
def coupling (v : Fin (F.bondDim 1) → ℂ) : Matrix (Fin L → α × EdgeIndex F) (Fin L → α) ℂ :=
  Matrix.piKronecker fun _ ↦ couplingSite v

/-- **The gauging map** (arXiv:2209.07355, lines 852–857): `𝒢 ψ = 𝒫 (ψ ⊗ |v⟩^{⊗L})`. -/
noncomputable def gaugingMap (fd : F.FusionData) (v : Fin (F.bondDim 1) → ℂ) (L : ℕ) [NeZero L] :
    Matrix (Fin L → α × EdgeIndex F) (Fin L → α) ℂ :=
  gaugeProj fd L * coupling L v

/-! ### The tensors of the explicit form -/

variable (F) in
/-- **The direct sum `⊕_g T_g`** of the tensors of the symmetry, a tensor with bond space
`⊕_g ℂ^{χ_g}`. -/
noncomputable def blockTensor (p : α × α) : Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
  Matrix.blockDiagonal' fun g ↦ F.tensor g p

variable (F) in
/-- The physical matrix of `⊕_g T_g` at the virtual indices `β, β'`. -/
noncomputable def blockSlice (β β' : EdgeIndex F) : Matrix α α ℂ :=
  Matrix.of fun s t ↦ blockTensor F (s, t) β β'

/-- **The tensor of an edge of the gauged state** (arXiv:2209.07355, `eq:gaugeop`): for the
configuration `y` of the edge, `E_y(β', β) = L_β(y, β')`, that is
`W⁻¹_{y₁, g}(b', (y₂, b))` for `β = (g, b)`, `β' = (y₁ g, b')`, and zero otherwise. -/
noncomputable def edgeTensor (fd : F.FusionData) (y : EdgeIndex F) :
    Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
  Matrix.of fun β' β ↦ leftEdge fd β.1 β.2 y β'

variable {fd : F.FusionData}

omit [DecidableEq α] in
/-- **`R_g^{b'}` takes `|v⟩` to `|g, b'⟩`** (arXiv:2209.07355, `eq:vectore`, lines 590–611):
contracting the leg `e` of `W_{g,e}` with `v` gives the identity. -/
theorem rightEdge_mulVec_unitEdge {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (g : G)
    (b : Fin (F.bondDim g)) : rightEdge fd g b *ᵥ unitEdge v = Pi.single ⟨g, b⟩ 1 := by
  funext ⟨k, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, rightEdge, unitEdge, Matrix.of_apply]
  rw [Finset.sum_eq_single 1]
  · by_cases hk : g = k
    · subst hk
      simp only [dite_eq_left (mul_one g), Fin.cast_eq_self, dite_true]
      have h := (hv g b (Fin.cast (congrArg F.bondDim (mul_one g).symm) a)
        (Fin.cast (congrArg F.bondDim (one_mul g).symm) a)).1
      rw [Finset.sum_congr rfl fun l _ ↦ mul_comm _ _, h]
      simp [Pi.single_apply, Matrix.one_apply]
    · simp [hk, Ne.symm hk]
  · intro z _ hz
    simp [hz]
  · simp

/-- `(B ⊗ E) (ψ ⊗ |v⟩)` at one site. -/
theorem kronecker_mul_couplingSite (v : Fin (F.bondDim 1) → ℂ) (B : Matrix α α ℂ)
    (E : Matrix (EdgeIndex F) (EdgeIndex F) ℂ) :
    (B ⊗ₖ E) * couplingSite v = Matrix.of fun p t ↦ B p.1 t * (E *ᵥ unitEdge v) p.2 := by
  ext p t
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, couplingSite,
    Matrix.of_apply, Matrix.one_apply, Matrix.mulVec, dotProduct]
  simp [ite_mul, mul_ite, Finset.mul_sum, mul_assoc]

/-! ### The explicit form of the projector and of the gauging map -/

omit [Group G] in
/-- **Products of local terms over the chain**: if the local operator at the site `i` is
`Σ_c A_c ⊗ B_i(c) ⊗ C_c` and the operators `C_c` and `A_{c'}` on a shared edge commute, the product
of the local operators over the chain is the sum over the choices `c_i` at every site of the
Kronecker products of `B_i(c_i)` at the site `i` and `A_{c_{i+1}} C_{c_i}` at the edge `i`. -/
theorem list_prod_placeOp_eq_sum (hL : 1 < L) {κ : Type*} [Fintype κ]
    (A C : κ → Matrix (EdgeIndex F) (EdgeIndex F) ℂ)
    (B : Fin L → κ → Matrix α α ℂ) (hAC : ∀ c c', Commute (C c) (A c')) :
    (List.ofFn fun i ↦ placeOp L i (∑ c, A c ⊗ₖ (B i c ⊗ₖ C c))).prod =
      ∑ c : Fin L → κ, Matrix.piKronecker fun k ↦ B k (c k) ⊗ₖ (A (c (k + 1)) * C (c k)) := by
  classical
  simp only [map_sum, placeOp_kronecker hL]
  rw [List.prod_ofFn_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [List.ofFn_eq_map, Matrix.list_prod_map_piKronecker]
  congr 1
  funext k
  rw [← List.ofFn_eq_map]
  simp only [placeFactor]
  rw [list_prod_ofFn_kronecker]
  have hk : k ≠ k - 1 := (sub_one_ne_self hL k).symm
  have hk' : k + 1 ≠ k := fun h ↦ sub_one_ne_self hL (k + 1) (by rw [add_sub_cancel_right, h])
  congr 1
  · rw [list_prod_ofFn_eq_of_eq_one _ k fun i hi ↦ by simp [Ne.symm hi], ite_eq_left rfl]
  · rw [list_prod_ofFn_eq_mul_of_eq_one _ hk'
      (fun i hi hi' ↦ by
        have : k ≠ i - 1 := fun h ↦ hi (by rw [h, sub_add_cancel])
        simp [this, Ne.symm hi'])]
    · simp [hk]
    · simp only [add_sub_cancel_right, ite_true, hk, ite_false]
      exact (hAC _ _).symm

omit [DecidableEq α] in
/-- `Σ_g w(g) û_g` as a sum of local terms indexed by two basis vectors of `⊕_x ℂ^{χ_x}`:
`Σ_{β, β'} L_β ⊗ w(β) 𝕋_{ββ'} ⊗ R_{β'}`, where `w(β)` depends only on the block of `β`. -/
theorem sum_smul_localOp (w : G → ℂ) :
    ∑ g, w g • localOp fd g = ∑ c : EdgeIndex F × EdgeIndex F, leftEdge fd c.1.1 c.1.2 ⊗ₖ
      ((w c.1.1 • blockSlice F c.1 c.2) ⊗ₖ rightEdge fd c.2.1 c.2.2) := by
  symm
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [localOp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun b' _ ↦ ?_
    have : blockSlice F ⟨g, b⟩ ⟨g, b'⟩ = physicalSlice (F.tensor g) b b' := by
      ext s t
      simp [blockSlice, blockTensor, physicalSlice]
    simp [this, Matrix.smul_kronecker, Matrix.kronecker_smul]
  · intro g' _ hg
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    have : blockSlice F ⟨g, b⟩ ⟨g', b'⟩ = 0 := by
      ext s t
      simp [blockSlice, blockTensor, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hg)]
    simp [this]
  · simp

variable (fd) in
/-- **The product of weighted sums of the local operators**: `Π_i Σ_g w_i(g) û^{[i]}_g`. The
projector `𝒫` is the case `w_i = |G|⁻¹`, and the projector of a subgroup `N` acts as the case
`w_i = |N|⁻¹ 1_N`. -/
noncomputable def weightedProd (w : Fin L → G → ℂ) :
    Matrix (Fin L → α × EdgeIndex F) (Fin L → α × EdgeIndex F) ℂ :=
  (List.ofFn fun i ↦ placeOp L i (∑ g, w i g • localOp fd g)).prod

/-- The projector `𝒫` is the weighted product with the weights `|G|⁻¹`. -/
theorem gaugeProj_eq_weightedProd :
    gaugeProj fd L = weightedProd fd fun _ _ ↦ (Fintype.card G : ℂ)⁻¹ := by
  simp only [gaugeProj, weightedProd, localProj, Finset.smul_sum]

/-- **The explicit form of the weighted gauging maps** (arXiv:2209.07355, `eq:gaugeop`, lines
859–881): with `𝕋 = ⊕_g T_g` and the edge tensors `E_y`,
`⟨σ, x| Π_i (Σ_g w_i(g) û^{[i]}_g) (|τ⟩ ⊗ |v⟩^{⊗L}) = tr(Π_i w_i 𝕋^{σ_i τ_i} E_{x_i})`. -/
theorem weightedProd_mul_coupling_apply (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v)
    (w : Fin L → G → ℂ) (p : Fin L → α × EdgeIndex F) (τ : Fin L → α) :
    (weightedProd fd w * coupling L v) p τ = (List.ofFn fun k ↦
      Matrix.diagonal (fun β : EdgeIndex F ↦ w k β.1) *
        (blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2)).prod.trace := by
  have hsum : (weightedProd fd w * coupling L v) p τ =
      ∑ c : Fin L → EdgeIndex F × EdgeIndex F, ∏ k,
        (w k (c k).1.1 * blockTensor F ((p k).1, τ k) (c k).1 (c k).2) *
          leftEdge fd (c (k + 1)).1.1 (c (k + 1)).1.2 (p k).2 (c k).2 := by
    simp only [weightedProd, sum_smul_localOp]
    rw [list_prod_placeOp_eq_sum hL
      (fun c : EdgeIndex F × EdgeIndex F ↦ leftEdge fd c.1.1 c.1.2)
      (fun c ↦ rightEdge fd c.2.1 c.2.2) (fun k c ↦ w k c.1.1 • blockSlice F c.1 c.2)
      fun c c' ↦ rightEdge_mul_leftEdge hZ htriv _ _ _ _, coupling, Matrix.sum_mul,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.piKronecker_mul, Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [kronecker_mul_couplingSite, Matrix.of_apply, ← Matrix.mulVec_mulVec,
      rightEdge_mulVec_unitEdge hv, Matrix.mulVec_single_one]
    rfl
  have hM : ∀ k, Matrix.diagonal (fun β : EdgeIndex F ↦ w k β.1) *
      (blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2) = Matrix.of fun β β' ↦
        ∑ γ, w k β.1 * blockTensor F ((p k).1, τ k) β γ * edgeTensor fd (p k).2 γ β' :=
    fun k ↦ by
      ext β β'
      rw [Matrix.diagonal_mul]
      simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.of_apply, mul_assoc]
  simp only [hsum, hM]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos L)).symm⟩
  rw [Matrix.trace_ofFn_prod_eq_sum_cyclic,
    ← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ ↦ EdgeIndex F)
      (fun _ ↦ EdgeIndex F)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.of_apply, finRotate_apply, Finset.prod_univ_sum]
  rfl

/-- **The explicit form of the gauging map as a periodic operator** (arXiv:2209.07355,
`eq:gaugeop`): `⟨σ, x| 𝒢 |τ⟩ = |G|^{-L} tr(Π_i 𝕋^{σ_i τ_i} E_{x_i})`, with `𝕋 = ⊕_g T_g` and the
edge tensors `E_y`. -/
theorem gaugingMap_apply (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v)
    (p : Fin L → α × EdgeIndex F) (τ : Fin L → α) :
    gaugingMap fd v L p τ = ((Fintype.card G : ℂ)⁻¹) ^ L *
      (List.ofFn fun k ↦ blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2).prod.trace := by
  rw [gaugingMap, gaugeProj_eq_weightedProd, weightedProd_mul_coupling_apply hL hZ htriv hv]
  have h : ∀ k, Matrix.diagonal (fun _ : EdgeIndex F ↦ (Fintype.card G : ℂ)⁻¹) *
      (blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2) = (Fintype.card G : ℂ)⁻¹ •
        (blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2) := fun k ↦ by
    rw [← Matrix.smul_eq_diagonal_mul]
  simp only [h, list_prod_ofFn_smul, Matrix.trace_smul, smul_eq_mul]

/-! ### Invariance under the symmetry -/

/-- The fusion tensors `W_{g,h}` for all `g`, from the block `g h` to the block `g` tensored with
the bond space of `T_h`. -/
noncomputable def fusionW (fd : F.FusionData) (h : G) :
    Matrix (EdgeIndex F × Fin (F.bondDim h)) (EdgeIndex F) ℂ :=
  Matrix.of fun p q ↦ if e : p.1.1 * h = q.1 then
    fd.W p.1.1 h (finProdFinEquiv (p.1.2, p.2)) (Fin.cast (congrArg F.bondDim e.symm) q.2) else 0

/-- The fusion tensors `W⁻¹_{g,h}` for all `g`, from the block `g` tensored with the bond space of
`T_h` to the block `g h`. -/
noncomputable def fusionV (fd : F.FusionData) (h : G) :
    Matrix (EdgeIndex F) (EdgeIndex F × Fin (F.bondDim h)) ℂ :=
  Matrix.of fun q p ↦ if e : p.1.1 * h = q.1 then
    fd.V p.1.1 h (Fin.cast (congrArg F.bondDim e.symm) q.2) (finProdFinEquiv (p.1.2, p.2)) else 0

omit [DecidableEq α] in
/-- **Exact fusion on the direct sum** (arXiv:2209.07355, `eq:fusiontensors`, the first equality
of `eq:calc1`): stacking `T_h` under `⊕_g T_g` gives `⊕_g W_{g,h} T_{gh} W⁻¹_{g,h}`. -/
theorem sum_blockTensor_kronecker (hfus : IsExactFusion fd) (h : G) (σ τ : α) :
    ∑ s, blockTensor F (σ, s) ⊗ₖ F.tensor h (s, τ) =
      fusionW fd h * blockTensor F (σ, τ) * fusionV fd h := by
  ext ⟨⟨g, b⟩, c⟩ ⟨⟨g', b'⟩, c'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_sigma,
    fusionW, fusionV, Matrix.of_apply, dite_mul, mul_dite, zero_mul, mul_zero,
    Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq, Finset.mem_univ, ite_true,
    Fin.cast_eq_self]
  by_cases hg : g = g'
  · subst hg
    have hT := congrArg (fun M ↦ M (finProdFinEquiv (b, c)) (finProdFinEquiv (b', c')))
      (hfus g h (σ, τ))
    simp only [mulTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.mul_apply] at hT
    simp only [blockTensor, Matrix.blockDiagonal'_apply_eq, hT]
  · have hg' : g * h ≠ g' * h := fun e ↦ hg (mul_right_cancel e)
    simp [blockTensor, Matrix.blockDiagonal'_apply_ne _ _ _ hg,
      Matrix.blockDiagonal'_apply_ne _ _ _ hg']

omit [DecidableEq α] in
/-- **The fusion tensors are absorbed into the edge tensors** (arXiv:2209.07355, the second
equality of `eq:calc1`, from `3cocytriv` and `orthoMPOG`): `W⁻¹_h (E_y ⊗ 1) W_h = E_y`, the edge
tensor of the block `y₁` between the blocks `g h` and `g' h` being that between `g` and `g'`. -/
theorem fusionV_mul_edgeTensor_mul_fusionW (htriv : IsTrivialAssociator fd) (h : G)
    (y : EdgeIndex F) :
    fusionV fd h * (edgeTensor fd y ⊗ₖ (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ)) *
      fusionW fd h =
      edgeTensor fd y := by
  obtain ⟨x, e⟩ := y
  ext ⟨k', a'⟩ ⟨k'', a''⟩
  obtain ⟨gp, rfl⟩ : ∃ gp, gp * h = k' := ⟨k' * h⁻¹, inv_mul_cancel_right k' h⟩
  obtain ⟨gq, rfl⟩ : ∃ gq, gq * h = k'' := ⟨k'' * h⁻¹, inv_mul_cancel_right k'' h⟩
  have hEW : ∀ (β' : EdgeIndex F) (c : Fin (F.bondDim h)) (α'' : EdgeIndex F),
      ((edgeTensor fd ⟨x, e⟩ ⊗ₖ (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ)) *
        fusionW fd h) (β', c) α'' =
        ∑ β'', edgeTensor fd ⟨x, e⟩ β' β'' * fusionW fd h (β'', c) α'' := by
    intro β' c α''
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β'' _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hEW]
  simp only [Fintype.sum_sigma, fusionV, fusionW, edgeTensor, leftEdge, Matrix.of_apply]
  rw [Finset.sum_eq_single gp (fun g' _ hg' ↦ by simp [hg'])  (by simp)]
  simp only [Fin.cast_eq_self, dite_true]
  have hq : ∀ (b' : Fin (F.bondDim gp)) (c : Fin (F.bondDim h)), (∑ g'', ∑ b'',
      (if h₁ : x * g'' = gp then fd.V x g'' (Fin.cast (congrArg F.bondDim h₁.symm) b')
        (finProdFinEquiv (e, b'')) else 0) *
      (if h₂ : g'' * h = gq * h then fd.W g'' h (finProdFinEquiv (b'', c))
        (Fin.cast (congrArg F.bondDim h₂.symm) a'') else 0)) =
      ∑ b'', (if h₁ : x * gq = gp then fd.V x gq (Fin.cast (congrArg F.bondDim h₁.symm) b')
        (finProdFinEquiv (e, b'')) else 0) * fd.W gq h (finProdFinEquiv (b'', c)) a'' := by
    intro b' c
    rw [Finset.sum_eq_single gq (fun g'' _ hg'' ↦ by simp [hg'']) (by simp)]
    simp only [Fin.cast_eq_self, dite_true]
  simp only [hq]
  by_cases hx : x * gq = gp
  · subst hx
    rw [dite_eq_left (mul_assoc x gq h).symm]
    simp only [dite_true, Fin.cast_eq_self]
    have key : ∀ (b'' : Fin (F.bondDim gq)) (c : Fin (F.bondDim h)),
        ∑ b', fd.V (x * gq) h a' (finProdFinEquiv (b', c)) *
            fd.V x gq b' (finProdFinEquiv (e, b'')) =
          ∑ ε, fd.V x (gq * h) (Fin.cast (congrArg F.bondDim (mul_assoc x gq h)) a')
            (finProdFinEquiv (e, ε)) * fd.V gq h ε (finProdFinEquiv (b'', c)) := fun b'' c ↦ by
      simpa using
        sum_V_mul_V htriv (g := x) (h := gq) (k := h) rfl rfl rfl (mul_assoc x gq h).symm a' e b'' c
    calc _ = ∑ c, ∑ b'', (∑ b', fd.V (x * gq) h a' (finProdFinEquiv (b', c)) *
            fd.V x gq b' (finProdFinEquiv (e, b''))) *
              fd.W gq h (finProdFinEquiv (b'', c)) a'' := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ε, fd.V x (gq * h) (Fin.cast (congrArg F.bondDim (mul_assoc x gq h)) a')
            (finProdFinEquiv (e, ε)) * ∑ b'', ∑ c, fd.V gq h ε (finProdFinEquiv (b'', c)) *
              fd.W gq h (finProdFinEquiv (b'', c)) a'' := by
          simp only [key, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          conv_lhs => enter [2, c]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [Finset.sum_comm]
      _ = _ := by simp [sum_V_mul_W, Matrix.one_apply]
  · have hx' : ¬ x * (gq * h) = gp * h := by rwa [← mul_assoc, mul_left_inj]
    simp [hx, hx']

/-- `(Q X₀)(Q X₁)⋯(Q X_{N-1}) Q = Q (X₀ Q)(X₁ Q)⋯(X_{N-1} Q)` for rectangular matrices. -/
theorem list_prod_ofFn_mul_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {N : ℕ} (Q : Matrix m n ℂ) (X : Fin N → Matrix n m ℂ) :
    (List.ofFn fun k ↦ Q * X k).prod * Q = Q * (List.ofFn fun k ↦ X k * Q).prod := by
  induction N with
  | zero => simp
  | succ N ih => simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, ih]

/-- The cyclicity of the trace along a chain: `tr Π_k (Q X_k) = tr Π_k (X_k Q)`. -/
theorem trace_list_prod_ofFn_mul_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {N : ℕ} [NeZero N] (Q : Matrix m n ℂ) (X : Fin N → Matrix n m ℂ) :
    (List.ofFn fun k ↦ Q * X k).prod.trace = (List.ofFn fun k ↦ X k * Q).prod.trace := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc,
    Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc, list_prod_ofFn_mul_mul]

omit [DecidableEq α] in
/-- The fusion tensors `W_{g,h}` carry weights of the block `g h` to weights of the block `g`. -/
theorem diagonal_kronecker_one_mul_fusionW (h : G) (w : G → ℂ) :
    (Matrix.diagonal (fun β : EdgeIndex F ↦ w β.1) ⊗ₖ
        (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ)) * fusionW fd h =
      fusionW fd h * Matrix.diagonal fun β : EdgeIndex F ↦ w (β.1 * h⁻¹) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  ext ⟨⟨g, b⟩, c⟩ ⟨g', a⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : g * h = g'
  · subst e
    simp [mul_comm]
  · simp [fusionW, e]

/-- **The symmetry relabels the weights** (arXiv:2209.07355, `eq:calc1`, lines 883–988): with `U_h`
the periodic matrix product operator of `T_h`, applying `U_h` before the weighted gauging map
replaces the weights `w_i(g)` by `w_i(g h⁻¹)`. Stacking `T_h` under `T_{g_i}` gives `T_{g_i h}` up
to the fusion tensors (`eq:fusiontensors`), which are absorbed into the edge tensors
(`3cocytriv`). -/
theorem weightedProd_mul_coupling_mul_mpo (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (w : Fin L → G → ℂ) (h : G) :
    weightedProd fd w * coupling L v * mpo (F.tensor h) L =
      weightedProd fd (fun i g ↦ w i (g * h⁻¹)) * coupling L v := by
  ext p τ
  rw [Matrix.mul_apply, weightedProd_mul_coupling_apply hL hZ htriv hv]
  simp only [weightedProd_mul_coupling_apply hL hZ htriv hv, mpo_apply, mpoMatrixEntry,
    evalWord_ofFn]
  let D : Fin L → Matrix (EdgeIndex F) (EdgeIndex F) ℂ :=
    fun k ↦ Matrix.diagonal fun β ↦ w k β.1
  have hkey : ∀ σ' : Fin L → α,
      (List.ofFn fun k ↦ D k * (blockTensor F ((p k).1, σ' k) *
          edgeTensor fd (p k).2)).prod.trace *
        (List.ofFn fun k ↦ F.tensor h (σ' k, τ k)).prod.trace =
      (List.ofFn fun k ↦ (D k * (blockTensor F ((p k).1, σ' k) * edgeTensor fd (p k).2)) ⊗ₖ
        F.tensor h (σ' k, τ k)).prod.trace := fun σ' ↦ by
    rw [← Matrix.trace_kronecker, ← list_prod_ofFn_kronecker]
  have hsum := List.prod_ofFn_sum fun k s ↦
    (D k * (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2)) ⊗ₖ F.tensor h (s, τ k)
  rw [Finset.sum_congr rfl fun σ' _ ↦ hkey σ', ← Matrix.trace_sum, ← hsum]
  have hfac : ∀ k, ∑ s, (D k * (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2)) ⊗ₖ
      F.tensor h (s, τ k) = fusionW fd h * ((Matrix.diagonal fun β : EdgeIndex F ↦
        w k (β.1 * h⁻¹)) * (blockTensor F ((p k).1, τ k) * fusionV fd h *
        (edgeTensor fd (p k).2 ⊗ₖ (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ)))) := by
    intro k
    have hs : ∀ s, (D k * (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2)) ⊗ₖ
        F.tensor h (s, τ k) =
        (D k ⊗ₖ (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ)) *
          ((blockTensor F ((p k).1, s) ⊗ₖ F.tensor h (s, τ k)) *
          (edgeTensor fd (p k).2 ⊗ₖ (1 : Matrix (Fin (F.bondDim h)) (Fin (F.bondDim h)) ℂ))) :=
      fun s ↦ by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, ← Matrix.mul_sum, ← Matrix.sum_mul,
      sum_blockTensor_kronecker hfus]
    simp only [← Matrix.mul_assoc]
    rw [diagonal_kronecker_one_mul_fusionW]
  simp only [hfac]
  rw [trace_list_prod_ofFn_mul_comm]
  simp only [Matrix.mul_assoc, fusionV_mul_edgeTensor_mul_fusionW htriv]

/-- **Gauge invariance of the gauging map** (arXiv:2209.07355, `MPOgaugedinv` and `eq:calc1`,
lines 883–988): `𝒢 U_h = 𝒢`, with `U_h` the periodic matrix product operator of `T_h` on the
chain of `L` sites: `U_h` relabels `g_i h → g_i`, and the weights of `𝒢` are constant. -/
theorem gaugingMap_mul_mpo (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v) (h : G) :
    gaugingMap fd v L * mpo (F.tensor h) L = gaugingMap fd v L := by
  rw [gaugingMap, gaugeProj_eq_weightedProd,
    weightedProd_mul_coupling_mul_mpo hL hfus htriv hZ hv]

/-- **The gauged states are invariant under the local operators** (arXiv:2209.07355, lines
852–857): `û^{[i]}_g 𝒢 = 𝒢`, since `û^{[i]}_g 𝒫 = 𝒫`. -/
theorem placeOp_localOp_mul_gaugingMap (hL : 1 < L) (hfus : IsExactFusion fd)
    (htriv : IsTrivialAssociator fd) (hinj : ∀ g, Kraus.IsInjective (F.tensor g))
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (v : Fin (F.bondDim 1) → ℂ) (i : Fin L) (g : G) :
    placeOp L i (localOp fd g) * gaugingMap fd v L = gaugingMap fd v L := by
  rw [gaugingMap, ← Matrix.mul_assoc, placeOp_localOp_mul_gaugeProj hL hfus htriv hinj hZ]

end MPOGauging

end LGT
