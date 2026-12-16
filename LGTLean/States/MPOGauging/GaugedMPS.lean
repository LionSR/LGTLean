/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.MPOGauging.GaugingMap
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# The gauged matrix product state of a matrix product operator symmetry

Let `ψ_A` be a matrix product state on the periodic chain of `L` sites, invariant under a
non-anomalous symmetry by matrix product operators `U_g = O_{T_g}` of a finite group `G`, with the
action of `T_g` on `A` realized by action tensors (arXiv:2209.07355v2, `actensor`,
`eq:actiontensors` and `eq:orthoacten`, lines 524–564): every letter of the stacked tensor
`T_g · A`, `Σ_t T_g^{st} ⊗ A^t`, is `W^A_g A^s V^A_g`, with `V^A_g W^A_g = 1`. The action tensors
are TNLean's `MPOTensor.GroupFamily.ActionData`; the exact identity of letters is
`LGT.MPOGauging.IsExactAction`.

Garre-Rubio and Kull show that the gauged state is again a matrix product state
(`eq:gaugedmps`, lines 1118–1231),

`𝒢 ψ_A = ψ_{ÃB}`, `ψ_{ÃB}(σ, x) = tr(Ã^{σ_0} B^{x_0} Ã^{σ_1} B^{x_1} ⋯ Ã^{σ_{L-1}} B^{x_{L-1}})`,

with the matter tensor `Ã = A ⊗ 1_G`, `A` with a trivial bond space `ℂ[G]` added, and the tensor
`B` of the gauge field at an edge. This file proves:

* **`eq:gaugedmps`** (`LGT.MPOGauging.gaugingMap_mulVec_mpv`): from the explicit form
  `eq:gaugeop` of the gauging map (`LGT.MPOGauging.gaugingMap_apply`), the stacked tensor
  `Σ_t (⊕_g T_g)^{st} ⊗ A^t` is `𝕎 (A^s ⊗ 1_G) 𝕍` with `𝕎 = ⊕_g W^A_g` and `𝕍 = ⊕_g V^A_g`
  (`LGT.MPOGauging.sum_blockTensor_kronecker_eq`, the first equality of lines 1162–1218), and the
  cyclicity of the trace moves `𝕎` to the other side of the edge tensor:
  `B^y = |G|⁻¹ 𝕍 (E_y ⊗ 1) 𝕎` (`LGT.MPOGauging.gaugedBond`).
* **`Btensor`** (`LGT.MPOGauging.gaugedBond_apply`, line 1220): if the two action trees of
  `eq:Ldef` (lines 565–572) are proportional,
  `V^A_{gh} (W⁻¹_{g,h} ⊗ 1) = c_{g,h} V^A_g (1 ⊗ V^A_h)`, then `B^{(x, e)}` has the single block
  `(x h, h)` for every `h`, equal to `|G|⁻¹ c_{x,h} V^A_x(·, (e, ·))`: the action tensor of `x`
  with its operator leg fixed to `e`.

The hypotheses are the source's: exact fusion tensors and a trivial associator
(`eq:fusiontensors`, `3cocytriv`), the matrices `Z_g` and the vector `|v⟩` (`eq:Zmatrix`,
`eq:vectore`) for the gauging map, and the action tensors (`eq:actiontensors`,
`eq:orthoacten`) for the state; `eq:Ldef` only for the form `Btensor`. Injectivity of `A` and of
the tensors `T_g`, and the group law `U_g U_h = U_{gh}`, are not used. The chain has at least
two sites (`LGTLean/States/MPOGauging/Chain.lean`).

**Local fix (`Btensor`):** with `eq:Ldef` as printed, `fuse then act = L_{g,h} · act twice`, the
factor of the block `(g, h)` of `B` is `L_{gh⁻¹,h}`; the source writes `(L_{gh⁻¹,h})⁻¹`
(line 1220), which is the factor for the opposite reading `act twice = L_{g,h} · fuse then act`,
the convention of TNLean's `MPOTensor.GroupFamily.ActionData.lSymbol`. Here the scalar is a
variable `c` with `fuse then act = c_{g,h} · act twice`, so the source's `Btensor` is the case
`c = L⁻¹`. Recorded in `docs/paper-gaps/gk22_onsite_scope.tex`.

## Conventions

The bond space of the gauged state is `ℂ^D ⊗ ℂ[G]`, with basis `Fin D × G`, as for the on-site
case in `LGTLean/States/GaugedMPS.lean`. The configuration of the chain is
`p : Fin L → α × EdgeIndex F`, the matter at the site `k` paired with the gauge field at the edge
`k` to its right, as for `LGT.MPOGauging.gaugingMap`.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2: the action tensors, lines 524–576; the gauged
matrix product state, lines 1118–1231.

## Main definitions

* `LGT.MPOGauging.IsExactAction` — `eq:actiontensors`.
* `LGT.MPOGauging.actionW`, `LGT.MPOGauging.actionV` — `⊕_g W^A_g` and `⊕_g V^A_g`.
* `LGT.MPOGauging.gaugedBond` — the tensor `B` of the gauge field.

## Main results

* `LGT.MPOGauging.gaugingMap_mulVec_mpv` — `𝒢 ψ_A = ψ_{(A ⊗ 1) B}` (`eq:gaugedmps`).
* `LGT.MPOGauging.gaugedBond_apply` — the entries of `B` (`Btensor`).
-/

open scoped Matrix Kronecker
open MPOTensor MPOTensor.GroupFamily

namespace LGT

namespace MPOGauging

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {α : Type*} [Fintype α]
  [DecidableEq α] {F : GroupFamily G α} {D : ℕ} {A : MPTensor α (Fin D)}

/-! ### The action tensors -/

/-- **Exact action tensors** (arXiv:2209.07355, `eq:actiontensors`, lines 536–551): every letter
of the action tensor `T_g · A`, `Σ_t T_g^{st} ⊗ A^t`, is `W^A_g A^s V^A_g`. -/
def IsExactAction (ad : ActionData F A) : Prop :=
  ∀ g s, actTensor (F.tensor g) A s = ad.W g * A s * ad.V g

/-- **The direct sum `⊕_g W^A_g`** of the action tensors, from `ℂ^D ⊗ ℂ[G]` to
`(⊕_g ℂ^{χ_g}) ⊗ ℂ^D`: the block `g` of the target is `W^A_g` on the copy `g` of `ℂ^D`. -/
noncomputable def actionW (ad : ActionData F A) : Matrix (EdgeIndex F × Fin D) (Fin D × G) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.2 then ad.W p.1.1 (finProdFinEquiv (p.1.2, p.2)) q.1 else 0

/-- **The direct sum `⊕_g V^A_g`** of the action tensors, from `(⊕_g ℂ^{χ_g}) ⊗ ℂ^D` to
`ℂ^D ⊗ ℂ[G]`: the block `g` of the source is `V^A_g` onto the copy `g` of `ℂ^D`. -/
noncomputable def actionV (ad : ActionData F A) : Matrix (Fin D × G) (EdgeIndex F × Fin D) ℂ :=
  Matrix.of fun q p ↦ if p.1.1 = q.2 then ad.V p.1.1 q.1 (finProdFinEquiv (p.1.2, p.2)) else 0

/-- **The tensor of the gauge field of the gauged state** (arXiv:2209.07355, `eq:gaugedmps`,
lines 1118–1231): for the configuration `y` of an edge, `B^y = |G|⁻¹ 𝕍 (E_y ⊗ 1) 𝕎`, with the
edge tensor `E_y` of `eq:gaugeop` (`LGT.MPOGauging.edgeTensor`) and `𝕍 = ⊕_g V^A_g`,
`𝕎 = ⊕_g W^A_g`. -/
noncomputable def gaugedBond (fd : F.FusionData) (ad : ActionData F A) (y : EdgeIndex F) :
    Matrix (Fin D × G) (Fin D × G) ℂ :=
  (Fintype.card G : ℂ)⁻¹ •
    (actionV ad * (edgeTensor fd y ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * actionW ad)

variable {fd : F.FusionData} {ad : ActionData F A}

omit [Group G] [DecidableEq α] in
/-- **Exact action on the direct sum** (arXiv:2209.07355, `eq:actiontensors`, the first equality
of lines 1162–1218): `Σ_t (⊕_g T_g)^{st} ⊗ A^t = 𝕎 (A^s ⊗ 1_G) 𝕍`. -/
theorem sum_blockTensor_kronecker_eq (hact : IsExactAction ad) (s : α) :
    ∑ t, blockTensor F (s, t) ⊗ₖ A t =
      actionW ad * (A s ⊗ₖ (1 : Matrix G G ℂ)) * actionV ad := by
  ext ⟨⟨g, b⟩, d⟩ ⟨⟨g', b'⟩, d'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    actionW, actionV, Matrix.of_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hg : g = g'
  · subst hg
    have hA := congrArg (fun M ↦ M (finProdFinEquiv (b, d)) (finProdFinEquiv (b', d')))
      (hact g s)
    simp only [actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply] at hA
    simp [blockTensor, Matrix.blockDiagonal'_apply_eq, hA]
  · simp [blockTensor, Matrix.blockDiagonal'_apply_ne _ _ _ hg, hg]

/-! ### The gauged matrix product state -/

variable {L : ℕ} [NeZero L]

/-- **The gauged matrix product state** (arXiv:2209.07355, `eq:gaugedmps`, lines 1118–1231):
`𝒢 ψ_A = ψ_{ÃB}` with `Ã = A ⊗ 1_G` and the gauge-field tensor `B` of
`LGT.MPOGauging.gaugedBond`. Here `ψ_A` is the periodic matrix product state of `A` on `L` sites,
and `ψ_{ÃB}` that of the pair tensor `(ÃB)^{(s, y)} = (A^s ⊗ 1) B^y` on the configurations of the
matter and the gauge field. -/
theorem gaugingMap_mulVec_mpv (hL : 1 < L)
    {Z : ∀ g : G, Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g)) ℂ} (hZ : IsZMatrix fd Z)
    (htriv : IsTrivialAssociator fd) {v : Fin (F.bondDim 1) → ℂ} (hv : IsUnitVector fd v)
    (hact : IsExactAction ad) :
    gaugingMap fd v L *ᵥ (fun τ ↦ MPTensor.mpv A τ) = fun p ↦
      MPTensor.mpv (fun q : α × EdgeIndex F ↦ (A q.1 ⊗ₖ (1 : Matrix G G ℂ)) * gaugedBond fd ad q.2)
        p := by
  funext p
  simp only [Matrix.mulVec, dotProduct, gaugingMap_apply hL hZ htriv hv, MPTensor.mpv_eq,
    MPTensor.coeff_eq, MPSTensor.evalWord_ofFn_eq_prod, mul_assoc, ← Finset.mul_sum]
  have hkey : ∀ τ : Fin L → α,
      (List.ofFn fun k ↦ blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2).prod.trace *
        (List.ofFn fun k ↦ A (τ k)).prod.trace =
      (List.ofFn fun k ↦ (blockTensor F ((p k).1, τ k) * edgeTensor fd (p k).2) ⊗ₖ
        A (τ k)).prod.trace := fun τ ↦ by
    rw [← Matrix.trace_kronecker, ← list_prod_ofFn_kronecker]
  simp only [hkey]
  rw [← Matrix.trace_sum, ← List.prod_ofFn_sum fun k s ↦
    (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2) ⊗ₖ A s]
  have hfac : ∀ k, ∑ s, (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2) ⊗ₖ A s =
      actionW ad * ((A (p k).1 ⊗ₖ (1 : Matrix G G ℂ)) * actionV ad *
        (edgeTensor fd (p k).2 ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))) := by
    intro k
    have hs : ∀ s, (blockTensor F ((p k).1, s) * edgeTensor fd (p k).2) ⊗ₖ A s =
        (blockTensor F ((p k).1, s) ⊗ₖ A s) *
          (edgeTensor fd (p k).2 ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) :=
      fun s ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, ← Matrix.sum_mul, sum_blockTensor_kronecker_eq hact,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [hfac]
  rw [trace_list_prod_ofFn_mul_comm, ← smul_eq_mul, ← Matrix.trace_smul, ← list_prod_ofFn_smul]
  congr 3
  funext k
  simp only [gaugedBond, Matrix.mul_smul, Matrix.mul_assoc]

/-! ### The form `Btensor` -/

omit [Fintype G] [DecidableEq G] [DecidableEq α] in
/-- The tree `V^A_{gh} (W⁻¹_{g,h} ⊗ 1)` of `eq:Ldef`, entrywise. -/
theorem fuseV_apply (g h : G) (a : Fin D) (e : Fin (F.bondDim g)) (c : Fin (F.bondDim h))
    (d : Fin D) :
    ad.fuseV fd g h a (finProdFinEquiv (finProdFinEquiv (e, c), d)) =
      ∑ b', ad.V (g * h) a (finProdFinEquiv (b', d)) * fd.V g h b' (finProdFinEquiv (e, c)) := by
  rw [ActionData.fuseV, mul_kronId_apply]

omit [Group G] [Fintype G] [DecidableEq G] [DecidableEq α] in
/-- The tree `V^A_g (1 ⊗ V^A_h)` of `eq:Ldef`, entrywise. -/
theorem actV_apply (g h : G) (a : Fin D) (e : Fin (F.bondDim g)) (c : Fin (F.bondDim h))
    (d : Fin D) :
    ad.actV g h a (finProdFinEquiv (finProdFinEquiv (e, c), d)) =
      ∑ f, ad.V g a (finProdFinEquiv (e, f)) * ad.V h f (finProdFinEquiv (c, d)) := by
  rw [ActionData.actV, mulTensorAssocInvMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, mulTensorAssocEquiv_apply]
  rw [mul_idKron_apply]

omit [DecidableEq α] in
/-- **The gauge-field tensor in the form `Btensor`** (arXiv:2209.07355, line 1220): if
`V^A_{gh} (W⁻¹_{g,h} ⊗ 1) = c_{g,h} V^A_g (1 ⊗ V^A_h)` (`eq:Ldef`, lines 565–572), then
`B^{(x, e)}` maps the copy `h` of `ℂ^D` to the copy `x h` by `|G|⁻¹ c_{x,h} V^A_x(·, (e, ·))`, the
action tensor of `x` with its operator leg fixed to `e`, and has no other blocks. The source writes
the factor `(L_{x,h})⁻¹`, which is `c_{x,h}` for `c = L⁻¹`; see the **Local fix (`Btensor`)** of
the module docstring. -/
theorem gaugedBond_apply {c : G → G → ℂ} (hc : ∀ g h, ad.fuseV fd g h = c g h • ad.actV g h)
    (y : EdgeIndex F) (a b : Fin D) (g h : G) :
    gaugedBond fd ad y (a, g) (b, h) = if y.1 * h = g then
      (Fintype.card G : ℂ)⁻¹ * c y.1 h * ad.V y.1 a (finProdFinEquiv (y.2, b)) else 0 := by
  obtain ⟨x, e⟩ := y
  have hentry : (actionV ad * (edgeTensor fd ⟨x, e⟩ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
      actionW ad) (a, g) (b, h) = ∑ c' : Fin (F.bondDim h), ∑ d, ∑ b',
        ad.V g a (finProdFinEquiv (b', d)) * edgeTensor fd ⟨x, e⟩ ⟨g, b'⟩ ⟨h, c'⟩ *
          ad.W h (finProdFinEquiv (c', d)) b := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, actionV, actionW,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_mul]
  rw [gaugedBond, Matrix.smul_apply, hentry, smul_eq_mul]
  by_cases hxg : x * h = g
  · subst hxg
    simp only [edgeTensor, leftEdge, Matrix.of_apply, dite_true, Fin.cast_eq_self, ite_true]
    have hfuse : ∀ c' d, ∑ b', ad.V (x * h) a (finProdFinEquiv (b', d)) *
        fd.V x h b' (finProdFinEquiv (e, c')) =
        c x h * ∑ f, ad.V x a (finProdFinEquiv (e, f)) * ad.V h f (finProdFinEquiv (c', d)) := by
      intro c' d
      rw [← fuseV_apply, hc, Matrix.smul_apply, actV_apply, smul_eq_mul]
    have hVW : ∀ f, ∑ c', ∑ d, ad.V h f (finProdFinEquiv (c', d)) *
        ad.W h (finProdFinEquiv (c', d)) b = (1 : Matrix (Fin D) (Fin D) ℂ) f b := by
      intro f
      rw [← (ad.isReduction h).mul_eq_one, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type]
    have hV : ad.V x a (finProdFinEquiv (e, b)) = ∑ f, ad.V x a (finProdFinEquiv (e, f)) *
        ∑ c', ∑ d, ad.V h f (finProdFinEquiv (c', d)) * ad.W h (finProdFinEquiv (c', d)) b := by
      simp [hVW, Matrix.one_apply]
    calc _ = (Fintype.card G : ℂ)⁻¹ * ∑ c', ∑ d, (∑ b', ad.V (x * h) a (finProdFinEquiv (b', d)) *
          fd.V x h b' (finProdFinEquiv (e, c'))) * ad.W h (finProdFinEquiv (c', d)) b := by
          simp only [Finset.sum_mul]
      _ = (Fintype.card G : ℂ)⁻¹ * c x h * ∑ f, ad.V x a (finProdFinEquiv (e, f)) *
          ∑ c', ∑ d, ad.V h f (finProdFinEquiv (c', d)) * ad.W h (finProdFinEquiv (c', d)) b := by
          simp only [hfuse, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by rw [← hV]
  · simp [edgeTensor, leftEdge, hxg]

end MPOGauging

end LGT
