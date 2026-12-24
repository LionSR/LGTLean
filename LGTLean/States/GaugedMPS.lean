/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Ring
import LGTLean.States.PEPS.Gauging
import QICLean.Algebra.Matrix.MatrixCyclicPathSum
import TNLean.MPS.Tensor.Defs

/-!
# Gauging a matrix product state with an on-site symmetry

On the ring of `N + 1` sites (`LGT.Ring.ring`, the link `i` from the site `i` to the site `i + 1`),
let the matter at every site be `ℂ[P]` with a gauge action of a finite group `G` by matrices
`u_g = Q(g)`, and let `ψ_A = Σ_σ tr(A^{σ_0} ⋯ A^{σ_N}) |σ⟩` be the matrix product state of a
tensor `A`. Garre-Rubio and Kull show that the gauged state is again a matrix product state, of
matter tensors `Ã` alternating with gauge-field tensors `B` (`eq:gaugedmps`),

`𝒢 ψ_A = ψ_{ÃB}`, `ψ_{ÃB}(σ, τ) = tr(Ã^{σ_0} B^{τ_0} Ã^{σ_1} B^{τ_1} ⋯ Ã^{σ_N} B^{τ_N})`,

the matrix product state of the tensor `(ÃB)^{(s,τ)} = Ã^s B^τ` on the pair alphabet, as in
`LGTLean.States.MatterGaugeSymmetry`. This file proves:

* with no symmetry of `A`, `𝒢 ψ_A = ψ_{ÃB}` for the bond space `ℂ^β ⊗ ℂ[G]` and
  `Ã^s = |G|⁻¹ Σ_g (u_g · A)^s ⊗ |g⟩⟨g|`, `B^τ = 1 ⊗ Σ_{x y⁻¹ = τ} |x⟩⟨y|`
  (`LGT.MPS.gaugingMap_mpv`);
* if `A` has the local form of the symmetry, `u_g · A = V_g A V_g⁻¹` (`eq:onsym`), then
  `𝒢 ψ_A = ψ_{(A ⊗ 1) B'}` with `B'^τ = |G|⁻¹ Σ_{g h⁻¹ = τ} V_g⁻¹ V_h ⊗ |g⟩⟨h|`: the matter
  tensor is `A` augmented with a trivial bond space, and the group structure is in the gauge-field
  tensor (`LGT.MPS.gaugingMap_mpv_of_intertwine`).

The first statement is the projected entangled pair state result `LGT.PEPS.gaugingMap_peps` on
the ring: a vertex tensor of the ring is a matrix-valued tensor `A^s` with the row on the leg at
the incoming link and the column on the leg at the outgoing link (`LGT.MPS.ringVertex`), the
contraction is the trace of the product of the matrices `A^{σ_v} (M_v)ᵀ`
(`LGT.MPS.network_ringVertex`), the gauged vertex tensor is `ringVertex Ã`, and `B^τ` is the
transpose of the gauged link tensor `LGT.PEPS.gaugedLink`. The second follows by the gauge
transformation `X = Σ_g V_g ⊗ |g⟩⟨g|` of the bond space, `Ã^s B^τ = X (A^s ⊗ 1) B'^τ X⁻¹`.

## Conventions

The link `i` lies to the right of the site `i`, and the gauged state has link configuration
`k_i k_{i+1}⁻¹` (`LGT.GroupElement.gaugingMap_eq_sum`), the source's `g_i g_{i+1}⁻¹`
(lines 1123–1158).
The local symmetry `eq:onsym` is read as `u_g · A = V_g A V_g⁻¹`, `V_g` on the left leg; the source
draws `V_g` and `V_g^†` for a unitary `V_g`. The source writes the link tensor (`Btensor`,
line 1220) through the action tensor of the matrix product operator of `g h⁻¹` and the symbols
`L_{g h⁻¹, h}`, which for an on-site symmetry come from the products of the matrices `V`; here it
is written directly as `V_g⁻¹ V_h`, with no use of the group law of `V`. The normalization
`|G|⁻¹` of the counting measure is put in `B'`.

**On-site symmetry.** The source states `eq:gaugedmps` for a matrix product
state symmetric under a non-anomalous symmetry by matrix product operators (lines 1118–1231),
which is `LGTLean.States.MPOGauging.GaugedMPS`;
this file treats an on-site symmetry, the source's reduction of lines 1085–1116, on the ring with
periodic boundary conditions, for a finite group. Recorded in
`docs/paper-gaps/gk22_onsite_scope.tex`. Neither injectivity of `A` nor the group law of `V` is
used.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2: the matrix product state and `eq:onsym`,
lines 409–443; the on-site case, lines 1085–1116; the gauged matrix product state
`eq:gaugedmps` and `Btensor`, lines 1118–1231.

## Main definitions

* `LGT.MPS.ringVertex` — the vertex tensor of the ring of a matrix-valued tensor.
* `LGT.MPS.gaugedSite` — the gauged matter tensor `Ã`.
* `LGT.MPS.gaugedBond` — the gauge-field tensor `B`.
* `LGT.MPS.symmetricBond` — the gauge-field tensor `B'` of a symmetric tensor.

## Main results

* `LGT.MPS.network_ringVertex` — the contraction on the ring is a trace of a matrix product.
* `LGT.MPS.gaugingMap_mpv` — `𝒢 ψ_A = ψ_{ÃB}`.
* `LGT.MPS.gaugingMap_mpv_of_intertwine` — `𝒢 ψ_A = ψ_{(A ⊗ 1) B'}` for a symmetric tensor
  (`eq:gaugedmps`).
-/

open TNLean.Network.DependentBondNetwork
open scoped Kronecker Matrix TensorProduct
open ManyBody

namespace LGT

namespace MPS

open MPTensor

variable {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β] {P : Type*}

/-! ### Matrix product states as networks on the ring -/

/-- The leg of the vertex `v` of the ring at the incoming link `v - 1`. -/
def ringLeft (v : Fin (N + 1)) :
    IncidentEndpoint (Ring.ring N).src (Ring.ring N).dst v :=
  ⟨(v - 1, true), by simp [endpointVertex]⟩

/-- The leg of the vertex `v` of the ring at the outgoing link `v`. -/
def ringRight (v : Fin (N + 1)) :
    IncidentEndpoint (Ring.ring N).src (Ring.ring N).dst v :=
  ⟨(v, false), by simp [endpointVertex]⟩

/-- Every leg of a vertex of the ring is at its incoming or at its outgoing link. -/
theorem eq_ringLeft_or_eq_ringRight {v : Fin (N + 1)}
    (p : IncidentEndpoint (Ring.ring N).src (Ring.ring N).dst v) :
    p = ringLeft v ∨ p = ringRight v := by
  obtain ⟨⟨e, b⟩, hp⟩ := p
  cases b
  · right
    simp only [endpointVertex, Bool.false_eq_true, ite_false, id] at hp
    subst hp
    rfl
  · left
    simp only [endpointVertex, ite_true] at hp
    subst hp
    simp [ringLeft]

/-- **The vertex tensor of the ring of a matrix-valued tensor**: `A_v(η, s) = (A^s)_{η_l η_r}`,
with the row `η_l` on the leg at the incoming link and the column `η_r` on the leg at the outgoing
link. -/
def ringVertex (A : P → Matrix β β ℂ) (v : Fin (N + 1))
    (η : LocalConfig (Ring.ring N).src (Ring.ring N).dst (fun _ ↦ β) v) (s : P) : ℂ :=
  A s (η (ringLeft v)) (η (ringRight v))

/-- The endpoint labels of the ring, as the labels `t` at the targets of the links, read at the
following vertex, and the labels `c` at their sources. -/
def ringEndpointEquiv :
    (Fin (N + 1) → β) × (Fin (N + 1) → β) ≃ EndpointConfig (fun _ : Fin (N + 1) ↦ β) where
  toFun q p := if p.2 then q.1 (p.1 + 1) else q.2 p.1
  invFun b := (fun v ↦ b (v - 1, true), fun v ↦ b (v, false))
  left_inv q := by
    ext v <;> simp
  right_inv b := by
    funext p
    obtain ⟨e, b'⟩ := p
    cases b'
    · rfl
    · exact congrArg (fun e ↦ b (e, true)) (add_sub_cancel_right e 1)

/-- **The contraction of matrix-valued tensors on the ring is a trace**: with the link matrices
`M_e`, `Σ (∏_e M_e) ∏_v A_v = tr(A^{σ_0} M_0ᵀ A^{σ_1} M_1ᵀ ⋯ A^{σ_N} M_Nᵀ)`. -/
theorem network_ringVertex (A : P → Matrix β β ℂ) (M : Fin (N + 1) → Matrix β β ℂ)
    (σ : Fin (N + 1) → P) :
    network (Ring.ring N).src (Ring.ring N).dst (fun _ ↦ β) (ringVertex A) M σ =
      (List.ofFn fun i ↦ A (σ i) * (M i)ᵀ).prod.trace := by
  rw [Matrix.trace_ofFn_prod_eq_sum_cyclic]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.prod_univ_sum]
  unfold network bondWeight
  rw [← ringEndpointEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [ringEndpointEquiv, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false,
    ringVertex, endpointSiteEquiv_apply, ringLeft, ringRight, sub_add_cancel, finRotate_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ mul_comm _ _

/-- A word of a family of matrices evaluates to the product of the list of its letters. -/
theorem evalWord_eq_prod (K : P → Matrix β β ℂ) (w : List P) :
    Kraus.evalWord K w = (w.map K).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Kraus.evalWord_cons, ih, List.map_cons, List.prod_cons]

theorem mpv_eq_trace_prod (A : P → Matrix β β ℂ) (σ : Fin (N + 1) → P) :
    mpv A σ = (List.ofFn fun i ↦ A (σ i)).prod.trace := by
  rw [mpv_eq, coeff_eq, evalWord_eq_prod, List.map_ofFn]
  rfl

/-- **The matrix product state is the network of the ring with identity bonds.** -/
theorem network_ringVertex_one (A : P → Matrix β β ℂ) (σ : Fin (N + 1) → P) :
    network (Ring.ring N).src (Ring.ring N).dst (fun _ ↦ β) (ringVertex A) (fun _ ↦ 1) σ =
      mpv A σ := by
  rw [network_ringVertex, mpv_eq_trace_prod]
  simp

/-! ### The gauged tensors -/

variable [Fintype P] [DecidableEq P] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The gauged matter tensor** `Ã^s = |G|⁻¹ Σ_g (u_g · A)^s ⊗ |g⟩⟨g|`, with
`(u_g · A)^s = Σ_{s'} Q(g)_{s s'} A^{s'}`, on the bond space `ℂ^β ⊗ ℂ[G]`: the block-diagonal
matrix of the blocks `|G|⁻¹ (u_g · A)^s`. It is the gauged vertex tensor
`LGT.PEPS.gaugedVertex` of the ring (`LGT.MPS.gaugedVertex_ringVertex`).
Source: arXiv:2209.07355v2, lines 1118–1130 (the sum over `g_i` of `û_{g_i}` on `ψ_A`). -/
noncomputable def gaugedSite (A : P → Matrix β β ℂ) (Q : G →* Matrix P P ℂ) (s : P) :
    Matrix (β × G) (β × G) ℂ :=
  Matrix.blockDiagonal fun g ↦ (Fintype.card G : ℂ)⁻¹ • ∑ s', Q g s s' • A s'

variable (β G) in
/-- **The gauge-field tensor** `B^τ = 1 ⊗ Σ_{x y⁻¹ = τ} |x⟩⟨y|`, from the label `x` at the site to
the left of the link to the label `y` at the site to its right: the transpose of the gauged link
tensor `LGT.PEPS.gaugedLink`. Source: arXiv:2209.07355v2, `Btensor`, line 1220, in the on-site
case. -/
noncomputable def gaugedBond (τ : G) : Matrix (β × G) (β × G) ℂ :=
  (1 : Matrix β β ℂ) ⊗ₖ (PEPS.linkCopy τ)ᵀ

omit [Fintype β] [Fintype P] [DecidableEq P] [Fintype G] in
theorem gaugedBond_eq_transpose (e : Fin (N + 1)) (τ : G) :
    gaugedBond β G τ = (PEPS.gaugedLink (fun _ : Fin (N + 1) ↦ β) G e τ)ᵀ := by
  rw [PEPS.gaugedLink, gaugedBond, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

omit [Fintype β] [DecidableEq β] in
theorem gaugedSite_apply (A : P → Matrix β β ℂ) (Q : G →* Matrix P P ℂ) (s : P) (a b : β × G) :
    gaugedSite A Q s a b =
      if a.2 = b.2 then (Fintype.card G : ℂ)⁻¹ * ∑ s', Q a.2 s s' * A s' a.1 b.1 else 0 := by
  simp [gaugedSite, Matrix.blockDiagonal_apply, Matrix.sum_apply, Finset.mul_sum]

omit [Fintype β] [DecidableEq β] in
/-- **The gauged vertex tensor of the ring is the vertex tensor of the gauged matter tensor.** -/
theorem gaugedVertex_ringVertex (A : P → Matrix β β ℂ) (Q : G →* Matrix P P ℂ) :
    PEPS.gaugedVertex (Ring.ring N) (fun _ ↦ β) (ringVertex A) (fun _ ↦ Q) =
      ringVertex (gaugedSite A Q) := by
  funext v η s
  rw [ringVertex, gaugedSite_apply]
  simp only [PEPS.gaugedVertex, PEPS.copyProdTensor, ringVertex]
  have key : ∀ x : G, (∀ p, (η p).2 = x) ↔ (η (ringLeft v)).2 = x ∧ (η (ringRight v)).2 = x :=
    fun x ↦ ⟨fun h ↦ ⟨h _, h _⟩, fun h p ↦ by
      rcases eq_ringLeft_or_eq_ringRight p with rfl | rfl
      exacts [h.1, h.2]⟩
  simp only [key]
  split_ifs with h
  · rw [Finset.sum_eq_single (η (ringLeft v)).2]
    · simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [ite_eq_right_iff, and_imp]
    intro h₁ h₂
    exact absurd (h₁.trans h₂.symm) h

/-! ### The gauged matrix product state -/

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}
  (matter : ∀ _ : Fin (N + 1), Matter ρ (Module.End ℂ (P →₀ ℂ)))

/-- **The gauged state of a matrix product state is a matrix product state**, `𝒢 ψ_A = ψ_{ÃB}`:
with the matter `ℂ[P]` at every site of the ring, on which the charges act by the matrices `Q`,
the gauging map sends `ψ_A = Σ_σ tr(A^{σ_0} ⋯ A^{σ_N}) |σ⟩` to the state with coefficients
`tr(Ã^{σ_0} B^{τ_0} ⋯ Ã^{σ_N} B^{τ_N})`, the matrix product state of the pair tensor
`(ÃB)^{(s,τ)} = Ã^s B^τ`. No symmetry of `A` is needed. Source: arXiv:2209.07355v2,
`eq:gaugedmps`, lines 1118–1231, in the on-site case of lines 1085–1116; carries the
**Scope restriction (on-site symmetry)** of the module docstring. -/
theorem gaugingMap_mpv [Invertible (Fintype.card G : ℂ)] (A : P → Matrix β β ℂ)
    (Q : G →* Matrix P P ℂ)
    (hQ : ∀ v g s', ((matter v).charge g : Module.End ℂ (P →₀ ℂ)) (Finsupp.single s' 1) =
      ∑ s, Q g s s' • Finsupp.single s 1) :
    GroupElement.gaugingMap matter (Ring.ring N) (∑ σ, mpv A σ • basisVec ℂ σ) =
      ∑ σ, ∑ τ : Fin (N + 1) → G,
        mpv (fun q : P × G ↦ gaugedSite A Q q.1 * gaugedBond β G q.2) (fun i ↦ (σ i, τ i)) •
          (basisVec ℂ σ ⊗ₜ[ℂ] basisVec ℂ τ) := by
  simp_rw [← network_ringVertex_one A]
  rw [PEPS.gaugingMap_peps (Ring.ring N) (fun _ ↦ β) matter (ringVertex A) (fun _ ↦ Q)
    hQ]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  rw [PEPS.gpeps, gaugedVertex_ringVertex, network_ringVertex, mpv_eq_trace_prod]
  simp only [← gaugedBond_eq_transpose]

/-! ### The symmetric case -/

variable (G) in
/-- **The gauge-field tensor of a symmetric tensor**,
`B'^τ = |G|⁻¹ Σ_{g h⁻¹ = τ} V_g⁻¹ V_h ⊗ |g⟩⟨h|`, for invertible matrices `V_g` on the bond space.
Source: arXiv:2209.07355v2, `Btensor`, line 1220, in the on-site case, where the action tensors
are the matrices `V_g` of `eq:onsym`. -/
noncomputable def symmetricBond (V : G → Matrix.GeneralLinearGroup β ℂ) (τ : G) :
    Matrix (β × G) (β × G) ℂ :=
  Matrix.of fun a b ↦ if a.2 * b.2⁻¹ = τ then
    (Fintype.card G : ℂ)⁻¹ * ((((V a.2)⁻¹ : Matrix.GeneralLinearGroup β ℂ) : Matrix β β ℂ) *
      (V b.2 : Matrix β β ℂ)) a.1 b.1
  else 0

omit [DecidableEq β] [Fintype P] [DecidableEq P] [Group G] in
/-- An entry of a block-diagonal matrix times a matrix. -/
theorem blockDiagonal_mul_apply {ι : Type*} (M : G → Matrix β β ℂ) (C : Matrix (β × G) ι ℂ)
    (a : β) (x : G) (j : ι) :
    (Matrix.blockDiagonal M * C) (a, x) j = ∑ c, M x a c * C (c, x) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq β] [Fintype P] [DecidableEq P] [Group G] in
/-- An entry of a matrix times a block-diagonal matrix. -/
theorem mul_blockDiagonal_apply {ι : Type*} (C : Matrix ι (β × G) ℂ) (M : G → Matrix β β ℂ)
    (i : ι) (b : β) (y : G) :
    (C * Matrix.blockDiagonal M) i (b, y) = ∑ c, C i (c, y) * M y c b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp

omit [Fintype P] [DecidableEq P] in
/-- `B'^τ = |G|⁻¹ X⁻¹ B^τ X` for the gauge transformation `X = Σ_g V_g ⊗ |g⟩⟨g|`. -/
theorem symmetricBond_eq (V : G → Matrix.GeneralLinearGroup β ℂ) (τ : G) :
    symmetricBond G V τ = (Fintype.card G : ℂ)⁻¹ •
      (Matrix.blockDiagonal (fun g ↦ (((V g)⁻¹ : Matrix.GeneralLinearGroup β ℂ) : Matrix β β ℂ)) *
        gaugedBond β G τ * Matrix.blockDiagonal fun g ↦ (V g : Matrix β β ℂ)) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.smul_apply, mul_blockDiagonal_apply]
  simp only [blockDiagonal_mul_apply, symmetricBond, gaugedBond, PEPS.linkCopy, Matrix.of_apply,
    smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]
  by_cases h : x * y⁻¹ = τ
  · simp [h, Matrix.mul_apply]
  · simp [h, Ne.symm h]

/-- **The gauged state of a symmetric matrix product state**, `𝒢 ψ_A = ψ_{(A ⊗ 1) B'}`: if the
on-site symmetry acts on `A` through invertible matrices `V_g` of the bond space,
`u_g · A = V_g A V_g⁻¹` (`eq:onsym`), then the gauged state is the matrix product state of the
matter tensor `A ⊗ 1_G`, `A` with a trivial bond space added, alternating with the gauge-field
tensor `B'^τ = |G|⁻¹ Σ_{g h⁻¹ = τ} V_g⁻¹ V_h ⊗ |g⟩⟨h|`. The pair tensors `Ã B` and `(A ⊗ 1) B'` are
related by the gauge transformation `X = Σ_g V_g ⊗ |g⟩⟨g|`. Neither the group law of `V` nor
injectivity of `A` is used. Source: arXiv:2209.07355v2, `eq:gaugedmps` and `Btensor`,
lines 1118–1231 (`Ã = A ⊗ 1_G`, line 1231), in the on-site case of lines 1085–1116; carries the
**Scope restriction (on-site symmetry)** of the module docstring. -/
theorem gaugingMap_mpv_of_intertwine [Invertible (Fintype.card G : ℂ)] (A : P → Matrix β β ℂ)
    (Q : G →* Matrix P P ℂ)
    (hQ : ∀ v g s', ((matter v).charge g : Module.End ℂ (P →₀ ℂ)) (Finsupp.single s' 1) =
      ∑ s, Q g s s' • Finsupp.single s 1)
    (V : G → Matrix.GeneralLinearGroup β ℂ)
    (hV : ∀ g s, ∑ s', Q g s s' • A s' =
      (V g : Matrix β β ℂ) * A s * (((V g)⁻¹ : Matrix.GeneralLinearGroup β ℂ) : Matrix β β ℂ)) :
    GroupElement.gaugingMap matter (Ring.ring N) (∑ σ, mpv A σ • basisVec ℂ σ) =
      ∑ σ, ∑ τ : Fin (N + 1) → G,
        mpv (fun q : P × G ↦ (A q.1 ⊗ₖ (1 : Matrix G G ℂ)) * symmetricBond G V q.2)
          (fun i ↦ (σ i, τ i)) • (basisVec ℂ σ ⊗ₜ[ℂ] basisVec ℂ τ) := by
  rw [gaugingMap_mpv matter A Q hQ]
  set X : Matrix (β × G) (β × G) ℂ := Matrix.blockDiagonal fun g ↦ (V g : Matrix β β ℂ)
  set Y : Matrix (β × G) (β × G) ℂ :=
    Matrix.blockDiagonal fun g ↦ (((V g)⁻¹ : Matrix.GeneralLinearGroup β ℂ) : Matrix β β ℂ)
  have hXY : X * Y = 1 := by
    simp only [X, Y]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext g
    exact (V g).mul_inv
  have hYX : Y * X = 1 := by
    simp only [X, Y]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext g
    exact (V g).inv_mul
  have hA : ∀ s, A s ⊗ₖ (1 : Matrix G G ℂ) = Matrix.blockDiagonal fun _ ↦ A s := by
    intro s
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [Matrix.blockDiagonal_apply, Matrix.one_apply]
  have hS : ∀ s, gaugedSite A Q s = (Fintype.card G : ℂ)⁻¹ • (X * (A s ⊗ₖ 1) * Y) := by
    intro s
    simp only [X, Y]
    rw [hA, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_smul,
      gaugedSite]
    congr 1
    funext g
    rw [hV, Pi.smul_apply]
  let W : Matrix.GeneralLinearGroup (β × G) ℂ := ⟨X, Y, hXY, hYX⟩
  have hgauge : GaugeEquiv (fun q : P × G ↦ (A q.1 ⊗ₖ (1 : Matrix G G ℂ)) * symmetricBond G V q.2)
      (fun q : P × G ↦ gaugedSite A Q q.1 * gaugedBond β G q.2) := by
    refine ⟨W, fun q ↦ ?_⟩
    change gaugedSite A Q q.1 * gaugedBond β G q.2 =
      X * ((A q.1 ⊗ₖ (1 : Matrix G G ℂ)) * symmetricBond G V q.2) * Y
    have hB : symmetricBond G V q.2 =
        (Fintype.card G : ℂ)⁻¹ • (Y * gaugedBond β G q.2 * X) :=
      symmetricBond_eq V q.2
    rw [hS, hB]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hXY, Matrix.mul_one]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hgauge.sameMPV]

end MPS

end LGT
