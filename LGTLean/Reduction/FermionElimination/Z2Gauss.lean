/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.AuxiliaryZ2
import LGTLean.Reduction.FermionElimination.TorusOrder

/-!
# The transformed dual Gauss law

The enlarged system of arXiv:1805.05347, Sec. 4, carries on every plaquette `𝔭` the dual Gauss
law `∏_{ℓ ∈ 𝔭} Z_ℓ |Ψ⟩ = |Ψ⟩` (`Gauss3`, lines 399–403). The elimination of the fermions with
`P'_ℓ = X_ℓ` (`LGT.GaugeSystem.z2EliminationSetup`) transforms the operators `Z_ℓ`, which
anticommute with `X_ℓ`, by `Urtrans`, like the link variables; on the vacuum of the modes of
type II the string of `Z` along a closed path `p` becomes `c_p ξ_p ∏_{ℓ ∈ p} Z_ℓ`, with the
coefficient `c_p` and the sign factor `ξ_p`, now a product of operators `X`, of the transformed
Wilson loop of `p`. At a plaquette of the square lattice with the order `h, v, h', v'` this is

`Y_a Y_b Z_c Z_d X_e X_f |Ψ̃⟩ = -|Ψ̃⟩`

in the bulk, with the labels of Fig. 2d, and the same law with the missing links `e`, `f` left out
at the left and upper boundary of a rectangle (lines 407–411: "and similarly at the other ones").

The transformed state `|Ψ̃⟩ = 𝒰 |Ψ⟩` stays in the vacuum of the modes of type II, since
`𝒰 f_r f_r† 𝒰† = f_r f_r†` (line 259, `LGT.FermionElimination.Setup.globalConj_ffDag`): the
Majorana mode `ζ_{x,r}` is mapped to `P_r ζ_{x,r}` by the vertex unitary at `x` and fixed by the
others.

## Main definitions

* `LGT.Z2Extension.pauliY` — the Pauli matrix `Y = i X Z`.

## Main results

* `LGT.FermionElimination.Setup.globalConj_zeta` — `𝒰 ζ_{x,r} 𝒰† = P_r ζ_{x,r}`.
* `LGT.FermionElimination.Setup.globalConj_ffDag` — `𝒰 f_r f_r† 𝒰† = f_r f_r†`.
* `LGT.FermionElimination.Setup.globalConj_list_prod_linkList` — `Urtrans` for the product of
  operators on the links of a closed path.
* `LGT.GaugeSystem.z2Extension_globalConj_zString` — the transformed string of `Z` along a
  closed path.
* `LGT.GaugeSystem.z2Extension_gauss3_transformed_iff` — the transformed dual Gauss law along
  any closed path of any lattice.
* `LGT.GaugeSystem.z2Extension_gauss3_rectangle_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_rectangle_bulk_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_torus_iff` — `Y_a Y_b Z_c Z_d X_e X_f = -1` at the
  plaquettes of the rectangle and of the torus.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`. The source states the transformed law at
the bulk plaquettes and says that it holds "similarly" at the others; here it is stated for every
closed path, and on the rectangle at every plaquette, where the missing links `e`, `f` drop out of
the sign factor. The rectangle of the library has no dangling links (scope restriction (closed
links, parity) of the paper-gap note), so its plaquettes at the boundary have four links.

**Local fix (line 404):** the source calls the dual Gauss law a product of "four, three, and two
`X` operators"; the law `Gauss3` is a product of `Z` operators, which is what is formalized
(`docs/paper-gaps/zc18_bulk_sign_factors.tex`, paragraph "Local fix (line 404)").
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionElimination

/-! ### The Majorana modes of type II under `𝒰` -/

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **`𝒰_x ζ 𝒰_x† = P ζ`** for the Majorana mode `ζ` of a link at `x`: the building block of
that link maps `ζ` to `P ζ` (`ctrans`), and the others fix `ζ` and `P`. Source:
arXiv:1805.05347, lines 545–556. -/
theorem vertexConj_zeta {c ζ P : R} {B A : List (R × R)} (h : VertexRel c (B ++ (ζ, P) :: A)) :
    vertexConj c (B ++ (ζ, P) :: A) ζ = P * ζ := by
  have hB : VertexRel c B := h.sublist (List.sublist_append_left _ _)
  have hrA : VertexRel c ((ζ, P) :: A) := h.sublist (List.sublist_append_right _ _)
  have hA : VertexRel c A := hrA.tail
  have hmem : (ζ, P) ∈ (ζ, P) :: A := List.mem_cons_self
  have hζc : ζ * c = -(c * ζ) := by rw [hrA.c_ζ _ hmem, neg_neg]
  have hζB : ∀ q ∈ B, Commute ζ (cOp c q.1) ∧ Commute ζ q.2 := fun q hq ↦ by
    have hqζ := (List.pairwise_append.1 h.ζ_ζ).2.2 q hq (ζ, P) hmem
    refine ⟨commute_cOp_of_anticomm hζc (by rw [hqζ, neg_neg]), ?_⟩
    exact (h.P_ζ q (List.mem_append_left _ hq) (ζ, P) (List.mem_append_right _ hmem)).symm
  have hζA : ∀ q ∈ A, Commute ζ (cOp c q.1) ∧ Commute ζ q.2 := fun q hq ↦
    ⟨commute_cOp_of_anticomm hζc ((List.pairwise_cons.1 hrA.ζ_ζ).1 q hq),
      (hrA.P_ζ q (List.mem_cons_of_mem _ hq) (ζ, P) hmem).symm⟩
  have hPA : ∀ q ∈ A, Commute P (cOp c q.1) ∧ Commute P q.2 := fun q hq ↦
    ⟨commute_P_cOp (hrA.P_c _ hmem) (hrA.P_ζ _ hmem q (List.mem_cons_of_mem _ hq)),
      hrA.P_P _ hmem q (List.mem_cons_of_mem _ hq)⟩
  have hζC : ζ * cOp c ζ = -(cOp c ζ * ζ) := by
    rw [cOp, mul_smul_comm, smul_mul_assoc, ← smul_neg, ← mul_assoc, hζc, neg_mul]
  rw [vertexConj_append, vertexConj_of_commute hB hζB, vertexConj_cons, vConj,
    vOp_conj_anticomm_C (hrA.cOp_sq hmem) (hrA.commute_cOp_P hmem) hζC
      (hrA.P_ζ _ hmem _ hmem).symm,
    vertexConj_mul hA, vertexConj_of_commute hA hPA, vertexConj_of_commute hA hζA]

namespace Setup

variable {V E : Type*} {Λ : Lattice V E} {O : LinkOrder Λ} (S : Setup O R) [Fintype V]

/-- **`𝒰 ζ_{x,r} 𝒰† = P_r ζ_{x,r}`** for the Majorana mode of type II at the end `x` of the link
`r`. Source: arXiv:1805.05347, lines 545–556. -/
theorem globalConj_zeta {x : V} {r : E} (hr : r ∈ O.links x) :
    S.globalConj (S.ζ x r) = S.P r * S.ζ x r := by
  classical
  have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute S.vertexUnit) :=
    fun _ _ _ _ h ↦ S.commute_vertexUnit h
  have h1 := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ x) S.vertexUnit hcomm
  obtain ⟨B, A, hBA⟩ := List.append_of_mem hr
  have hbx : S.blocks x = (B.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ')) ++
      (S.ζ x r, S.P r) :: A.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ') := by
    rw [blocks, hBA, List.map_append, List.map_cons]
  have hrx := S.vertexRel x
  rw [hbx] at hrx
  rw [globalConj, globalUnit, ← h1, conjAlgEquiv_mul, conjAlgEquiv_vertexUnit, hbx,
    vertexConj_zeta hrx]
  refine conjAlgEquiv_apply_of_commute
    (S.commute_noncommProd _ fun z hz ↦ S.commute_vertexUnit_of fun ℓ' hℓ' ↦ ?_).symm
  have hzx : z ≠ x := (Finset.mem_erase.1 hz).1
  have hζc : S.ζ x r * S.c z = -(S.c z * S.ζ x r) := by
    rw [S.c_anticomm_ζ z x r hr, neg_neg]
  have hζζ := S.ζ_anticomm_ζ x r hr z ℓ' hℓ' fun h ↦ hzx (Prod.ext_iff.1 h).1.symm
  exact ⟨(S.commute_P_C r z ℓ').mul_left (commute_cOp_of_anticomm hζc hζζ),
    (S.parity.commute r ℓ').mul_left (S.P_ζ ℓ' x r).symm⟩

/-- **`𝒰 f_r f_r† 𝒰† = f_r f_r†`**: the projection onto the vacuum of the mode of type II of a
link is fixed by the transformation. Source: arXiv:1805.05347, line 259, and lines 556–560. -/
theorem globalConj_ffDag (r : E) : S.globalConj (S.ffDag r) = S.ffDag r := by
  have hζ : S.globalConj (S.ζ (Λ.src r) r * S.ζ (Λ.dst r) r) =
      S.ζ (Λ.src r) r * S.ζ (Λ.dst r) r := by
    rw [map_mul, S.globalConj_zeta (O.src_mem r), S.globalConj_zeta (O.dst_mem r), mul_assoc,
      ← mul_assoc (S.ζ _ r), ← (S.P_ζ r _ r).eq, mul_assoc, ← mul_assoc,
      S.parity.mul_self, one_mul]
  rw [ffDag, map_smul, map_add, map_one, map_smul, hζ]

/-- `Φ(Y) 𝒰 Ψ = 𝒰 Y Ψ`. -/
theorem globalConj_mul_globalUnit_mul (Y Ψ : R) :
    S.globalConj Y * ((S.globalUnit : R) * Ψ) = S.globalUnit * (Y * Ψ) := by
  rw [globalConj_apply]
  simp [mul_assoc]

/-- **The transformed state stays in the vacuum of the modes of type II**: if
`f_r f_r† Ψ = Ψ`, then `f_r f_r† 𝒰 Ψ = 𝒰 Ψ`. Source: arXiv:1805.05347, lines 258–264,
consequence (i). -/
theorem ffDag_mul_globalUnit_mul {r : E} {Ψ : R} (h : S.ffDag r * Ψ = Ψ) :
    S.ffDag r * ((S.globalUnit : R) * Ψ) = S.globalUnit * Ψ := by
  conv_lhs => rw [← S.globalConj_ffDag r]
  rw [globalConj_mul_globalUnit_mul, h]

/-! ### Products of operators on the links of a closed path -/

omit [Algebra ℂ R] in
theorem list_prod_unit_apply (l : List (Matrix Unit Unit R)) :
    l.prod default default = (l.map fun M ↦ M default default).prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.prod_cons, Matrix.mul_apply, Fintype.sum_unique, List.map_cons, List.prod_cons, ih]

variable [DecidableEq E]

/-- **`Urtrans` for the product of operators on the links of a closed path**: for operators `w e`
on the links `e` that commute with the Majorana modes, such as the operators `Z_e` of the
auxiliary field, on the vacuum `Ω` of the modes of type II
`Φ(∏_{e ∈ p} w_e) Ω = c_p ξ_p (∏_{e ∈ p} w_e) Ω`, with the coefficient `c_p` and the sign factor
`ξ_p` of the transformed Wilson loop of `p`. Source: arXiv:1805.05347, `Urtrans`
(lines 244–255), lines 407–411, and appendix B, lines 591–615. -/
theorem globalConj_list_prod_linkList {x : V} (p : Λ.Path x x) {w : E → R}
    (hw : ∀ e, IsLinkOp S.P e (w e) ∧ S.CommutesWithModes (w e)) {Ω : R}
    (hΩ : ∀ r, S.ffDag r * Ω = Ω) :
    S.globalConj (p.linkList.map w).prod * Ω =
      O.pathCoeff p • (S.pathXi p * (p.linkList.map w).prod * Ω) := by
  have h := S.globalConj_trace_path p (n := Unit) (U := fun e ↦ Matrix.of fun _ _ ↦ w e)
    (Urev := fun e ↦ Matrix.of fun _ _ ↦ w e) (fun e _ _ ↦ hw e) (fun e _ _ ↦ hw e) hΩ
  have ht : trace (p.steps.map fun s ↦ if s.2 then Matrix.of (fun _ _ ↦ w s.1 : Unit → Unit → R)
      else Matrix.of fun _ _ ↦ w s.1).prod = (p.linkList.map w).prod := by
    simp only [ite_self, trace, Fintype.sum_unique, diag_apply, list_prod_unit_apply,
      List.map_map, Lattice.Path.linkList, Function.comp_def, Matrix.of_apply]
  rw [ht] at h
  exact h

end Setup

/-! ### Plaquettes for any order -/

namespace LinkOrder

variable {V E : Type*} {Λ : Lattice V E} (O : LinkOrder Λ) [DecidableEq E]

omit [DecidableEq E] in
/-- The links `a`, `b` of a plaquette are distinct, and none of `a`, `b`, `c`, `d` lies among the
links `M₃` between `c` and `d` at the upper left corner, under the hypotheses of
`LGT.FermionElimination.LinkOrder.plaquette_xiLinks`. -/
theorem plaquette_notMem {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d])) :
    a ≠ b ∧ a ∉ M₃ ∧ b ∉ M₃ ∧ c ∉ M₃ ∧ d ∉ M₃ := by
  classical
  obtain ⟨-, -, -, ⟨aM, bM, dM⟩, ⟨hab, -⟩⟩ := O.plaquette_xiLinks ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ h₃
  have nd₃ := O.nodup_links x₃
  rw [h₃] at nd₃
  exact ⟨hab, aM, bM, fun h ↦ (List.nodup_cons.1 nd₃).1 (List.mem_append_left _ h), dM⟩

end LinkOrder

end FermionElimination

/-! ### The Pauli matrix `Y` -/

namespace Z2Extension

/-- The Pauli matrix `Y = i X Z`. -/
def pauliY : Qubit :=
  !![0, -Complex.I; Complex.I, 0]

theorem pauliY_eq : pauliY = Complex.I • (pauliX * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

variable {E Q : Type*} [Ring Q] [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
include hq

/-- **The transformed plaquette operator in the qubits**: for distinct links `a`, `b` and a list
`M` of further links, `X_a X_b (∏_M X) Z_a Z_b Z_c Z_d = -Y_a Y_b Z_c Z_d ∏_M X`. With `M = [e, f]`
this is the operator `Y_a Y_b Z_c Z_d X_e X_f` of arXiv:1805.05347, lines 407–411. -/
theorem pauliX_pauliZ_plaquette {a b c d : E} {M : List E} (hab : a ≠ b) (ha : a ∉ M)
    (hb : b ∉ M) (hc : c ∉ M) (hd : d ∉ M) :
    q a pauliX * q b pauliX * (M.map fun e ↦ q e pauliX).prod *
        (q a pauliZ * (q b pauliZ * (q c pauliZ * q d pauliZ))) =
      -(q a pauliY * q b pauliY * q c pauliZ * q d pauliZ *
        (M.map fun e ↦ q e pauliX).prod) := by
  set XM := (M.map fun e ↦ q e pauliX).prod
  have hXM : ∀ e ∉ M, Commute XM (q e pauliZ) := fun e he ↦
    Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
      exact hq (fun h ↦ he (by subst h; exact he')) _ _
  have hZ : Commute XM (q a pauliZ * (q b pauliZ * (q c pauliZ * q d pauliZ))) :=
    (hXM a ha).mul_right ((hXM b hb).mul_right ((hXM c hc).mul_right (hXM d hd)))
  have hba : q b pauliX * q a pauliZ = q a pauliZ * q b pauliX := hq (Ne.symm hab) _ _
  rw [pauliY_eq, map_smul, map_smul, map_mul, map_mul, mul_assoc _ XM, hZ.eq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, mul_assoc]
  rw [← mul_assoc (q b pauliX), hba]
  simp only [neg_mul, neg_neg, mul_assoc]

end Z2Extension

/-! ### The transformed dual Gauss law -/

namespace GaugeSystem

open FermionElimination Z2Extension

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}
  (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q] [Algebra ℂ Q]
  (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **`Z_ℓ` is an operator on the link `ℓ`**: it anticommutes with `P'_ℓ = X_ℓ`, commutes with
the other operators `P'`, and commutes with the auxiliary Majorana modes. Source:
arXiv:1805.05347, lines 404–408. -/
theorem z2EliminationSetup_pauliZ (O : LinkOrder Λ) (e : E) :
    IsLinkOp (GS.z2EliminationSetup hJW q hq O).P e
        (physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ q e pauliZ)) ∧
      (GS.z2EliminationSetup hJW q hq O).CommutesWithModes
        (physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ q e pauliZ)) := by
  have h := (GS.z2Extension hJW q hq).eliminationSetup_linkOp τ ((1 : G), (-1 : ℤˣ))
    (O := O) (hτ := fun v ↦ (hJW v).mul_self) (hz := one_neg_one_mul_self)
    (e := e) (a := (1 : AL e) ⊗ₜ pauliZ) (by
      change ((GS.link e).z2Extension.left (1, -1) : AL e ⊗[ℂ] Qubit) * _ =
        -(_ * ((GS.link e).z2Extension.left (1, -1) : AL e ⊗[ℂ] Qubit))
      rw [GaugeLink.z2Extension_left_one_neg_one, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, pauliX_mul_pauliZ, TensorProduct.tmul_neg])
  rwa [z2Extension_linkEmb_tmul, map_one] at h

omit [DecidableEq V] [DecidableEq E] in
/-- The string of `Z` along a path, in the extended algebra, is the product of the operators
`Z_ℓ` over the links of the path. -/
theorem physEmb_tmul_zString {x y : V} (p : Λ.Path x y) :
    physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) =
      (p.linkList.map fun e ↦ physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ q e pauliZ)).prod := by
  have h := map_list_prod ((physEmb (𝒜 ⊗[ℂ] Q) V E).comp
    (Algebra.TensorProduct.includeRight : Q →ₐ[ℂ] 𝒜 ⊗[ℂ] Q))
    (p.linkList.map fun e ↦ q e pauliZ)
  simpa [zString_eq_list_prod, List.map_map, Function.comp_def] using h

/-- **The transformed string of `Z` along a closed path**: on the vacuum `Ω` of the modes of
type II, `𝒰 (∏_{ℓ ∈ p} Z_ℓ) 𝒰† Ω = c_p ξ_p (∏_{ℓ ∈ p} Z_ℓ) Ω`, with the coefficient `c_p` and the
sign factor `ξ_p` (a product of operators `X`) of the transformed Wilson loop of `p`. Source:
arXiv:1805.05347, lines 407–411, proven "in the same way as the transformation rule of the
magnetic Hamiltonian" (appendix B, lines 591–615). -/
theorem z2Extension_globalConj_zString (O : LinkOrder Λ) {x : V} (p : Λ.Path x x)
    {Ω : AuxAlgebra (𝒜 ⊗[ℂ] Q) V E}
    (hΩ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq O).ffDag ℓ * Ω = Ω) :
    (GS.z2EliminationSetup hJW q hq O).globalConj (physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p)) *
        Ω =
      O.pathCoeff p • ((GS.z2EliminationSetup hJW q hq O).pathXi p *
        physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) * Ω) := by
  rw [physEmb_tmul_zString]
  exact (GS.z2EliminationSetup hJW q hq O).globalConj_list_prod_linkList p
    (GS.z2EliminationSetup_pauliZ hJW q hq O) hΩ

/-- **The transformed dual Gauss law along a closed path**: for `Ψ` in the vacuum of the modes of
type II, the dual Gauss law `(∏_{ℓ ∈ p} Z_ℓ) Ψ = Ψ` holds if and only if the transformed state
`Ψ̃ = 𝒰 Ψ` satisfies `c_p ξ_p (∏_{ℓ ∈ p} Z_ℓ) Ψ̃ = Ψ̃`. For a plaquette `p` of the square lattice
this is `Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃` (`LGT.GaugeSystem.z2Extension_gauss3_rectangle_iff`,
`LGT.GaugeSystem.z2Extension_gauss3_torus_iff`). Source: arXiv:1805.05347, `Gauss3`
(lines 399–403) and lines 407–411. -/
theorem z2Extension_gauss3_transformed_iff (O : LinkOrder Λ) {x : V} (p : Λ.Path x x)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) V E}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq O).ffDag ℓ * Ψ = Ψ) :
    O.pathCoeff p • ((GS.z2EliminationSetup hJW q hq O).pathXi p *
        physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) *
          ((GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ)) =
        (GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) * Ψ = Ψ := by
  set S := GS.z2EliminationSetup hJW q hq O
  rw [← GS.z2Extension_globalConj_zString hJW q hq O p fun ℓ ↦ S.ffDag_mul_globalUnit_mul (hΨ ℓ),
    S.globalConj_mul_globalUnit_mul]
  exact ⟨fun h ↦ (Units.mul_right_inj S.globalUnit).1 h,
    fun h ↦ by rw [h]⟩

/-! ### Plaquettes of the square lattice -/

section Square

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {Q : Type*} [Ring Q] [Algebra ℂ Q]

/-- The qubit operators of the extended algebra, `b ↦ 1 ⊗ b`. -/
private abbrev auxQ (𝒜 Q V E : Type*) [Ring 𝒜] [Algebra ℂ 𝒜] [Ring Q] [Algebra ℂ Q] [Fintype V]
    [Fintype E] : Q →ₐ[ℂ] AuxAlgebra (𝒜 ⊗[ℂ] Q) V E :=
  (physEmb (𝒜 ⊗[ℂ] Q) V E).comp Algebra.TensorProduct.includeRight

/-- The transformed plaquette operator from the coefficient `1` and the sign factor
`ξ_p = X_a X_b ∏_M X` of a plaquette. -/
private theorem smul_pathXi_mul_zString {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {Λ : Lattice V E}
    {O : LinkOrder Λ} (S : Setup O (AuxAlgebra (𝒜 ⊗[ℂ] Q) V E)) (q : E → Qubit →ₐ[ℂ] Q)
    (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
    (hP : ∀ ℓ, S.P ℓ = physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ q ℓ pauliX)) {a b c d : E} {M : List E}
    (hab : a ≠ b) (ha : a ∉ M) (hb : b ∉ M) (hc : c ∉ M) (hd : d ∉ M) {x : V}
    (p : Λ.Path x x) (hc1 : O.pathCoeff p = 1)
    (hξ : S.pathXi p = S.P a * S.P b * (M.map S.P).prod)
    (hz : zString q p = q a pauliZ * (q b pauliZ * (q c pauliZ * q d pauliZ)))
    (Φ : AuxAlgebra (𝒜 ⊗[ℂ] Q) V E) :
    O.pathCoeff p • (S.pathXi p * physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) * Φ) =
      -(physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ (q a pauliY * q b pauliY * q c pauliZ * q d pauliZ *
        (M.map fun e ↦ q e pauliX).prod)) * Φ) := by
  have hP' : ∀ ℓ, S.P ℓ = auxQ 𝒜 Q V E (q ℓ pauliX) := hP
  have hM : (M.map S.P).prod = auxQ 𝒜 Q V E (M.map fun e ↦ q e pauliX).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ ↦ hP' e)
  change _ • (_ * auxQ 𝒜 Q V E (zString q p) * Φ) = -(auxQ 𝒜 Q V E _ * Φ)
  rw [hc1, one_smul, hξ, hM, hP', hP', ← map_mul, ← map_mul, ← map_mul, hz,
    pauliX_pauliZ_plaquette q hq hab ha hb hc hd, map_neg, neg_mul]

section Rectangle

variable {m l : ℕ} {AL : (Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l) → Type*}
  {AM : Fin (m + 1) × Fin (l + 1) → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] (GS : GaugeSystem (squareRectangle m l) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v))
  (q : (Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l) → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- **The transformed dual Gauss law at a plaquette of the rectangle**: for the plaquette with
lower left corner `(i, j)`, links `a` from `(i, j)` to `(i + 1, j)`, `b` from `(i + 1, j)` to
`(i + 1, j + 1)`, `c` from `(i, j + 1)` to `(i + 1, j + 1)` and `d` from `(i, j)` to `(i, j + 1)`,
and `Ψ` in the vacuum of the modes of type II, `Z_a Z_b Z_c Z_d Ψ = Ψ` holds if and only if
`Y_a Y_b Z_c Z_d (∏_M X) Ψ̃ = -Ψ̃` for `Ψ̃ = 𝒰 Ψ`, with `M` the upper and left links at
`(i, j + 1)` that exist: `M = [e, f]` in the bulk
(`LGT.GaugeSystem.z2Extension_gauss3_rectangle_bulk_iff`), fewer at the left and upper
boundary. Source: arXiv:1805.05347, `Gauss3` (lines 399–403), lines 407–411 and Fig. 2d; the
plaquettes at the boundary are the source's "similarly at the other ones". -/
theorem z2Extension_gauss3_rectangle_iff (p : Fin m × Fin l)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1))
      ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (squareOrder m l)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1)) ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))
        (1 ⊗ₜ (q (.inl (p.1, p.2.castSucc)) pauliY *
        q (.inr (p.1.succ, p.2)) pauliY * q (.inl (p.1, p.2.succ)) pauliZ *
        q (.inr (p.1.castSucc, p.2)) pauliZ * ((squarePlaquetteM p).map fun e ↦ q e pauliX).prod)) *
        (↑(GS.z2EliminationSetup hJW q hq (squareOrder m l)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (squareOrder m l)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1)) ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))
        (1 ⊗ₜ zString q (rectanglePlaquette p)) * Ψ = Ψ := by
  set S := GS.z2EliminationSetup hJW q hq (squareOrder m l)
  obtain ⟨h₀, h₁, h₂, h₃⟩ := squareOrder_links_plaquette p
  obtain ⟨h₀₂, h₁₃⟩ := squarePlaquette_corners_ne p
  obtain ⟨hab, ha, hb, hc, hd⟩ := (squareOrder m l).plaquette_notMem
    (a := .inl (p.1, p.2.castSucc)) (b := .inr (p.1.succ, p.2)) (c := .inl (p.1, p.2.succ))
    (d := .inr (p.1.castSucc, p.2)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [← GS.z2Extension_gauss3_transformed_iff hJW q hq _ _ hΨ,
    smul_pathXi_mul_zString S q hq (GS.z2EliminationSetup_P hJW q hq _) hab ha hb hc hd _
      (squareOrder_pathCoeff_rectanglePlaquette p) (S.pathXi_rectanglePlaquette p)
      (by simp [rectanglePlaquette]), neg_eq_iff_eq_neg]

/-- **`Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃` at a plaquette of the bulk of the rectangle**: in the
notation of `LGT.GaugeSystem.z2Extension_gauss3_rectangle_iff`, with `e` the link from
`(i, j + 1)` to `(i, j + 2)` and `f` the link from `(i - 1, j + 1)` to `(i, j + 1)` (Fig. 2d),
`Z_a Z_b Z_c Z_d Ψ = Ψ` holds if and only if `Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃`. Source:
arXiv:1805.05347, lines 407–411. -/
theorem z2Extension_gauss3_rectangle_bulk_iff [NeZero m] [NeZero l] (p : Fin m × Fin l)
    (hi : 0 < (p.1 : ℕ)) (hj : (p.2 : ℕ) + 1 < l)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1))
      ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (squareOrder m l)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1)) ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))
        (1 ⊗ₜ (q (.inl (p.1, p.2.castSucc)) pauliY *
        q (.inr (p.1.succ, p.2)) pauliY * q (.inl (p.1, p.2.succ)) pauliZ *
        q (.inr (p.1.castSucc, p.2)) pauliZ * q (rectangleVert m l p.1 (p.2 + 1)) pauliX *
        q (rectangleHor m l (p.1 - 1) (p.2 + 1)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (squareOrder m l)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (squareOrder m l)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Fin (m + 1) × Fin (l + 1)) ((Fin m × Fin (l + 1)) ⊕ (Fin (m + 1) × Fin l))
        (1 ⊗ₜ zString q (rectanglePlaquette p)) * Ψ = Ψ := by
  rw [← GS.z2Extension_gauss3_rectangle_iff hJW q hq p hΨ, Setup.squarePlaquetteM_bulk hi hj]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

end Rectangle

section Torus

variable {L : ℕ} [Fact (1 < L)] {AL : (ZMod L × ZMod L) × Bool → Type*}
  {AM : ZMod L × ZMod L → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] (GS : GaugeSystem (squareTorus L) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v))
  (q : (ZMod L × ZMod L) × Bool → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- **`Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃` at every plaquette of the torus**: for the plaquette at
`v`, with links `a` from `v` to `v + (1, 0)`, `b` from `v + (1, 0)` to `v + (1, 1)`, `c` from
`v + (0, 1)` to `v + (1, 1)`, `d` from `v` to `v + (0, 1)`, and `e`, `f` the upper and left links
at `v + (0, 1)` (Fig. 2d), and `Ψ` in the vacuum of the modes of type II, `Z_a Z_b Z_c Z_d Ψ = Ψ`
holds if and only if `Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃` for `Ψ̃ = 𝒰 Ψ`. Every plaquette of the torus
is a bulk plaquette. Source: arXiv:1805.05347, `Gauss3` (lines 399–403) and lines 407–411; the
torus is an extension of the source. -/
theorem z2Extension_gauss3_torus_iff (v : ZMod L × ZMod L)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (torusOrder L)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
        (1 ⊗ₜ (q (v, false) pauliY * q ((v.1 + 1, v.2), true) pauliY *
        q ((v.1, v.2 + 1), false) pauliZ * q (v, true) pauliZ *
        q (torusUp (v.1, v.2 + 1)) pauliX * q (torusLeft (v.1, v.2 + 1)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (torusOrder L)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (torusOrder L)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
        (1 ⊗ₜ zString q (squarePlaquette v)) * Ψ = Ψ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := torusOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := torusPlaquette_corners_ne v
  obtain ⟨hab, ha, hb, hc, hd⟩ := (torusOrder L).plaquette_notMem
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [← GS.z2Extension_gauss3_transformed_iff hJW q hq _ _ hΨ,
    smul_pathXi_mul_zString _ q hq (GS.z2EliminationSetup_P hJW q hq _) hab ha hb hc hd _
      (torusOrder_pathCoeff_squarePlaquette v) (Setup.pathXi_squarePlaquette _ v)
      (by simp [squarePlaquette]), neg_eq_iff_eq_neg]
  simp only [torusPlaquetteM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc]

end Torus

end Square

end GaugeSystem

end LGT

end
