/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Conj
import LGTLean.Gauge.Lattice
import LGTLean.Reduction.FermionElimination.SignFactor

/-!
# Elimination of fermionic matter: the global transformation

Zohar and Cirac define the transformation as a product of commuting local unitaries,
`𝒰 = ∏_x 𝒰_x` with `𝒰_x = V_{x,k} ⋯ V_{x,1}` (`Ulocdef`), one building block
`V_i = P_i^{(1 - C_i)/2}`, `C_i = i c_x ζ_i`, for every link at `x` in a fixed order of the links.
This file assembles `𝒰` on a finite lattice and derives the transformation `Urtrans` of every
link operator from the vertex conjugations of `LGT.FermionElimination.conj_link`.

The data are a lattice whose links join two different vertices, an order of the links at every
vertex (`LGT.FermionElimination.LinkOrder`), and, in a complex algebra, a Majorana mode `c_x` at
every vertex, a Majorana mode `ζ_{x,ℓ}` at every end of every link and the operators
`P_ℓ = e^{iπE_ℓ}` (`LGT.FermionElimination.Setup`). All the Majorana modes square to one and
anticommute with each other; the operators `P` commute with each other and with the Majorana
modes and square to one.

The vertex unitaries at two different vertices commute, since the operators `C_i` are even in
the Majorana modes (line 239 of the source), so `𝒰` is a product over the finite set of vertices
in no particular order (`Finset.noncommProd`). The conjugation by `𝒰` is an algebra
automorphism `Φ`. On an operator `w` on the link `ℓ` from `x` to `y` that commutes with the
Majorana modes it acts by `Urtrans`,
`Φ(w) = i ξ_ℓ (1 - 2 f_ℓ f_ℓ†) c_x w c_y`, where `ξ_ℓ` is the product of the operators `P` of the
links after `ℓ` in the order at `x` and of those after `ℓ` in the order at `y`, and
`f_ℓ f_ℓ† = ½(1 + i ζ_{x,ℓ} ζ_{y,ℓ})`. For the order `h, v, h', v'` of the square lattice this is
the sign factor `ξ_h` or `ξ_v` of `sgnfactors`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 210–255 (`Ulocdef`, `VVdef`, `Urtrans`,
`sgnfactors`), and the appendix, lines 543–566.

## Main definitions

* `LGT.FermionElimination.LinkOrder` — an order of the links at every vertex.
* `LGT.FermionElimination.Setup` — the Majorana modes and the operators `P` of the
  transformation.
* `LGT.FermionElimination.Setup.vertexUnit` — the vertex unitary `𝒰_x = V_{x,k} ⋯ V_{x,1}`.
* `LGT.FermionElimination.Setup.globalUnit` — `𝒰 = ∏_x 𝒰_x`.
* `LGT.FermionElimination.Setup.globalConj` — the conjugation `Φ(X) = 𝒰 X 𝒰⁻¹`, an algebra
  automorphism.
* `LGT.FermionElimination.Setup.linkF` — `1 - 2 f_ℓ f_ℓ†`.

## Main results

* `LGT.FermionElimination.Setup.commute_vertexUnit` — `[𝒰_x, 𝒰_y] = 0` for `x ≠ y`.
* `LGT.FermionElimination.Setup.globalConj_apply_of_commute` — `Φ` fixes the operators that
  commute with every `C_i` and every `P`, such as the physical fermions.
* `LGT.FermionElimination.Setup.globalConj_linkOp` — `Urtrans` for an operator on a link.
* `LGT.FermionElimination.Setup.urtrans_hor`, `LGT.FermionElimination.Setup.urtrans_vert` —
  `Urtrans` with the sign factors `ξ_h`, `ξ_v` of `sgnfactors`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

section Involutions

variable {M : Type*} [Monoid M]

/-- The reversed product of a list of involutions inverts its product. -/
theorem list_reverse_prod_mul_prod (l : List M) (h : ∀ v ∈ l, v * v = 1) :
    l.reverse.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      show l.reverse.prod * v * (v * l.prod) = l.reverse.prod * (v * v) * l.prod by
        simp only [mul_assoc],
      h v List.mem_cons_self, mul_one, ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]

/-- The product of a list of involutions inverts its reversed product. -/
theorem list_prod_mul_reverse_prod (l : List M) (h : ∀ v ∈ l, v * v = 1) :
    l.prod * l.reverse.prod = 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      show v * l.prod * (l.reverse.prod * v) = v * (l.prod * l.reverse.prod) * v by
        simp only [mul_assoc],
      ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw), mul_one, h v List.mem_cons_self]

end Involutions

section VertexProduct

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `V = ½(1 + C) + ½(1 - C) P` commutes with every element commuting with `C` and `P`. -/
theorem commute_vOp {C P X : R} (hC : Commute X C) (hP : Commute X P) : Commute X (vOp C P) :=
  (commute_projPlus hC).add_right ((commute_projMinus hC).mul_right hP)

/-- **The conjugation by `𝒰_x` is the conjugation by the product of its building blocks**:
`vertexConj` applies `V_1` first, so it is `X ↦ (V_k ⋯ V_1) X (V_1 ⋯ V_k)`. Source:
arXiv:1805.05347, `Ulocdef`, line 229. -/
theorem vertexConj_eq_mul (c : R) (Ls : List (R × R)) (Y : R) :
    vertexConj c Ls Y = (Ls.map fun p ↦ vOp (cOp c p.1) p.2).reverse.prod * Y *
      (Ls.map fun p ↦ vOp (cOp c p.1) p.2).prod := by
  induction Ls generalizing Y with
  | nil => simp
  | cons p Ls ih =>
    rw [vertexConj_cons, ih, vConj]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc]

end VertexProduct

section Lattice

variable {V E : Type*}

/-- **An order of the links at every vertex** of a lattice whose links join two different
vertices: `links x` lists the links at `x`, each once, in the order of the building blocks of
`𝒰_x`. On the square lattice the order of the source is right, up, left, down (`h, v, h', v'`,
Fig. 2a). Source: arXiv:1805.05347, `Ulocdef` and `VVdef`, lines 226–236. -/
structure LinkOrder (Λ : Lattice V E) where
  /-- The links at a vertex, in the order of the building blocks of `𝒰_x`. -/
  links : V → List E
  mem_links_iff : ∀ x ℓ, ℓ ∈ links x ↔ Λ.src ℓ = x ∨ Λ.dst ℓ = x
  nodup_links : ∀ x, (links x).Nodup
  src_ne_dst : ∀ ℓ, Λ.src ℓ ≠ Λ.dst ℓ

namespace LinkOrder

variable {Λ : Lattice V E} (O : LinkOrder Λ)

theorem src_mem (ℓ : E) : ℓ ∈ O.links (Λ.src ℓ) :=
  (O.mem_links_iff _ ℓ).2 (Or.inl rfl)

theorem dst_mem (ℓ : E) : ℓ ∈ O.links (Λ.dst ℓ) :=
  (O.mem_links_iff _ ℓ).2 (Or.inr rfl)

/-- A link is at no vertex other than its two ends. -/
theorem notMem_links {ℓ : E} {z : V} (hx : z ≠ Λ.src ℓ) (hy : z ≠ Λ.dst ℓ) :
    ℓ ∉ O.links z := fun h ↦ by
  rcases (O.mem_links_iff z ℓ).1 h with h | h
  exacts [hx h.symm, hy h.symm]

omit O in
/-- A link occurs once in a list without repetitions. -/
theorem notMem_of_eq_append {l B A : List E} {ℓ : E} (hnd : l.Nodup) (h : l = B ++ ℓ :: A) :
    ℓ ∉ B ++ A := by
  subst h
  exact (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1

end LinkOrder

/-- **The operators of the transformation** in a complex algebra `R`, for a lattice with an
order of the links at every vertex: a Majorana mode `c x` of type I at every vertex, a Majorana
mode `ζ x ℓ` of type II at the end at `x` of every link `ℓ` at `x`, and the operators
`P ℓ = e^{iπE_ℓ}` (`PU`). All the Majorana modes square to one and anticommute with each other,
and the operators `P` commute with each other and with the Majorana modes and square to one. The
values `ζ x ℓ` for `ℓ` not at `x` are not used. Source: arXiv:1805.05347, lines 210–220 (the
Majorana modes, "all the majorana operators anticommute with each other and square to the
identity operator"), lines 143–151 (`PU`, `PE`) and line 239. -/
structure Setup {Λ : Lattice V E} (O : LinkOrder Λ) (R : Type*) [Ring R] where
  /-- The Majorana mode `c_x` of type I at a vertex. -/
  c : V → R
  /-- The Majorana mode `ζ_{x,ℓ}` of type II at the end at `x` of the link `ℓ`. -/
  ζ : V → E → R
  /-- The operator `P_ℓ = e^{iπE_ℓ}` of a link. -/
  P : E → R
  c_mul_self : ∀ x, c x * c x = 1
  ζ_mul_self : ∀ x, ∀ ℓ ∈ O.links x, ζ x ℓ * ζ x ℓ = 1
  c_anticomm_c : ∀ x y, x ≠ y → c x * c y = -(c y * c x)
  c_anticomm_ζ : ∀ x y, ∀ ℓ ∈ O.links y, c x * ζ y ℓ = -(ζ y ℓ * c x)
  ζ_anticomm_ζ : ∀ x, ∀ ℓ ∈ O.links x, ∀ y, ∀ ℓ' ∈ O.links y, (x, ℓ) ≠ (y, ℓ') →
    ζ x ℓ * ζ y ℓ' = -(ζ y ℓ' * ζ x ℓ)
  parity : IsParityFamily P
  P_c : ∀ ℓ x, Commute (P ℓ) (c x)
  P_ζ : ∀ ℓ x ℓ', Commute (P ℓ) (ζ x ℓ')

namespace Setup

variable {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R)

/-- `C_{x,ℓ} = i c_x ζ_{x,ℓ}`. Source: arXiv:1805.05347, line 523. -/
def C (x : V) (ℓ : E) : R :=
  cOp (S.c x) (S.ζ x ℓ)

/-- The pairs `(ζ_{x,ℓ}, P_ℓ)` of the links at `x`, in order. -/
def blocks (x : V) : List (R × R) :=
  (O.links x).map fun ℓ ↦ (S.ζ x ℓ, S.P ℓ)

/-- The building blocks `V_1, …, V_k` at `x`, in order. Source: arXiv:1805.05347, `VVdef`,
lines 232–236, and `VVV`, line 532. -/
def vFactors (x : V) : List R :=
  (S.blocks x).map fun p ↦ vOp (cOp (S.c x) p.1) p.2

omit [Algebra ℂ R] in
/-- The relations of `LGT.FermionElimination.VertexRel` hold at every vertex. -/
theorem vertexRel (x : V) : VertexRel (S.c x) (S.blocks x) where
  c_sq := S.c_mul_self x
  ζ_sq p hp := by
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hp
    exact S.ζ_mul_self x ℓ hℓ
  c_ζ p hp := by
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hp
    exact S.c_anticomm_ζ x x ℓ hℓ
  ζ_ζ := List.pairwise_map.2 <| (O.nodup_links x).imp_of_mem fun hℓ hℓ' hne ↦
    S.ζ_anticomm_ζ x _ hℓ x _ hℓ' fun h ↦ hne (Prod.ext_iff.1 h).2
  P_sq p hp := by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hp
    exact S.parity.mul_self ℓ
  P_c p hp := by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hp
    exact S.P_c ℓ x
  P_ζ p hp q hq := by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨ℓ', -, rfl⟩ := List.mem_map.1 hq
    exact S.P_ζ ℓ x ℓ'
  P_P p hp q hq := by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨ℓ', -, rfl⟩ := List.mem_map.1 hq
    exact S.parity.commute ℓ ℓ'

theorem mem_vFactors {x : V} {v : R} (hv : v ∈ S.vFactors x) :
    ∃ ℓ ∈ O.links x, v = vOp (S.C x ℓ) (S.P ℓ) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hp
  exact ⟨ℓ, hℓ, rfl⟩

/-- Every building block is an involution, `V_i² = 1`. Source: arXiv:1805.05347, line 239. -/
theorem vFactor_mul_self (x : V) : ∀ v ∈ S.vFactors x, v * v = 1 := fun v hv ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact vOp_mul_self ((S.vertexRel x).cOp_sq hp) ((S.vertexRel x).P_sq p hp)
    ((S.vertexRel x).commute_cOp_P hp)

/-- **The vertex unitary** `𝒰_x = V_{x,k} ⋯ V_{x,1}`, with inverse `V_{x,1} ⋯ V_{x,k}`. Source:
arXiv:1805.05347, `Ulocdef`, line 229, and line 239. -/
def vertexUnit (x : V) : Rˣ where
  val := (S.vFactors x).reverse.prod
  inv := (S.vFactors x).prod
  val_inv := list_reverse_prod_mul_prod _ (S.vFactor_mul_self x)
  inv_val := list_prod_mul_reverse_prod _ (S.vFactor_mul_self x)

/-- The conjugation by `𝒰_x` is the conjugation `vertexConj` of the building blocks at `x`. -/
theorem conjAlgEquiv_vertexUnit (x : V) (Y : R) :
    conjAlgEquiv ℂ (S.vertexUnit x) Y = vertexConj (S.c x) (S.blocks x) Y := by
  rw [vertexConj_eq_mul]
  rfl

/-- Operators at different vertices: `C_{x,ℓ}` commutes with `C_{y,ℓ'}` for `x ≠ y`, since the
four Majorana modes are distinct. -/
theorem commute_C_C {x y : V} (hxy : x ≠ y) {ℓ ℓ' : E} (hℓ : ℓ ∈ O.links x)
    (hℓ' : ℓ' ∈ O.links y) : Commute (S.C x ℓ) (S.C y ℓ') := by
  have hne : (x, ℓ) ≠ (y, ℓ') := fun h ↦ hxy (Prod.ext_iff.1 h).1
  refine ((commute_cOp_of_anticomm (S.c_anticomm_c x y hxy) (S.c_anticomm_ζ x y ℓ' hℓ')).mul_left
    (commute_cOp_of_anticomm ?_ (S.ζ_anticomm_ζ x ℓ hℓ y ℓ' hℓ' hne))).smul_left _
  rw [S.c_anticomm_ζ y x ℓ hℓ, neg_neg]

theorem commute_P_C (ℓ : E) (x : V) (ℓ' : E) : Commute (S.P ℓ) (S.C x ℓ') :=
  commute_P_cOp (S.P_c ℓ x) (S.P_ζ ℓ x ℓ')

/-- A product of operators `P` commutes with every `C`. -/
theorem commute_prod_P_C (l : List E) (x : V) (ℓ' : E) :
    Commute (l.map S.P).prod (S.C x ℓ') :=
  Commute.list_prod_left _ _ fun v hv ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hv
    exact S.commute_P_C ℓ x ℓ'

omit [Algebra ℂ R] in
theorem commute_prod_P_P (l : List E) (ℓ' : E) : Commute (l.map S.P).prod (S.P ℓ') :=
  Commute.list_prod_left _ _ fun v hv ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hv
    exact S.parity.commute ℓ ℓ'

/-- An element commuting with every `C_{x,ℓ}` and `P_ℓ` at `x` commutes with `𝒰_x`. -/
theorem commute_vertexUnit_of {x : V} {Y : R}
    (hY : ∀ ℓ ∈ O.links x, Commute Y (S.C x ℓ) ∧ Commute Y (S.P ℓ)) :
    Commute Y (S.vertexUnit x : R) :=
  Commute.list_prod_right _ _ fun v hv ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := S.mem_vFactors (List.mem_reverse.1 hv)
    exact commute_vOp (hY ℓ hℓ).1 (hY ℓ hℓ).2

/-- **The vertex unitaries at different vertices commute**, `[𝒰_x, 𝒰_y] = 0`: the operators
`C` are even in the Majorana modes and the operators `P` commute. Source: arXiv:1805.05347,
line 239. -/
theorem commute_vertexUnit {x y : V} (hxy : x ≠ y) :
    Commute (S.vertexUnit x) (S.vertexUnit y) :=
  Commute.units_val_iff.1 <| Commute.list_prod_left _ _ fun v hv ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := S.mem_vFactors (List.mem_reverse.1 hv)
    refine S.commute_vertexUnit_of fun ℓ' hℓ' ↦ ⟨?_, ?_⟩
    · exact (commute_vOp (S.commute_C_C hxy hℓ hℓ').symm (S.commute_P_C ℓ y ℓ').symm).symm
    · exact (commute_vOp (S.commute_P_C ℓ' x ℓ) (S.parity.commute ℓ' ℓ)).symm

/-- `w` commutes with all the Majorana modes, as the operators of the gauge field do. -/
def CommutesWithModes (w : R) : Prop :=
  (∀ x, Commute w (S.c x)) ∧ ∀ x, ∀ ℓ ∈ O.links x, Commute w (S.ζ x ℓ)

/-- `w` anticommutes with all the Majorana modes, as a physical fermion does. -/
def AnticommutesWithModes (w : R) : Prop :=
  (∀ x, w * S.c x = -(S.c x * w)) ∧ ∀ x, ∀ ℓ ∈ O.links x, w * S.ζ x ℓ = -(S.ζ x ℓ * w)

theorem CommutesWithModes.commute_C {S : Setup O R} {w : R} (h : S.CommutesWithModes w)
    {x : V} {ℓ : E} (hℓ : ℓ ∈ O.links x) : Commute w (S.C x ℓ) :=
  ((h.1 x).mul_right (h.2 x ℓ hℓ)).smul_right _

/-- `f_ℓ f_ℓ† = ½(1 + i ζ_{x,ℓ} ζ_{y,ℓ})` for the link `ℓ` from `x` to `y`, with
`f_ℓ = ½(ζ_{x,ℓ} - i ζ_{y,ℓ})`. Source: arXiv:1805.05347, line 212 (`f_h = ½(α_h - iγ_h)`) and
line 564. -/
def ffDag (ℓ : E) : R :=
  (1 / 2 : ℂ) • (1 + Complex.I • (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ))

/-- `1 - 2 f_ℓ f_ℓ†`, the factor of type II in `Urtrans`. Source: arXiv:1805.05347, `Urtrans`,
line 246. -/
def linkF (ℓ : E) : R :=
  1 - 2 * S.ffDag ℓ

theorem linkF_eq (ℓ : E) :
    S.linkF ℓ = (-Complex.I) • (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) := by
  rw [linkF, ffDag, mul_smul_comm, two_mul, smul_add, ← add_smul]
  norm_num

/-- `1 - 2 f f†` gives `-1` on the vacuum of the modes of type II. -/
theorem linkF_mul_of_ffDag {ℓ : E} {Ω : R} (h : S.ffDag ℓ * Ω = Ω) : S.linkF ℓ * Ω = -Ω := by
  rw [linkF, sub_mul, one_mul, mul_assoc, h, two_mul]
  abel

variable [Fintype V]

/-- **The transformation** `𝒰 = ∏_x 𝒰_x`, a product of commuting units over the vertices.
Source: arXiv:1805.05347, lines 222–224 and line 239 ("the operator `𝒰` does not depend on the
order in which we multiply the `𝒰_x`"). -/
def globalUnit : Rˣ :=
  Finset.univ.noncommProd S.vertexUnit fun _ _ _ _ h ↦ S.commute_vertexUnit h

/-- **The conjugation by `𝒰`**, `Φ(X) = 𝒰 X 𝒰⁻¹`, an algebra automorphism. Source:
arXiv:1805.05347, lines 199 and 241–243. -/
def globalConj : R ≃ₐ[ℂ] R :=
  conjAlgEquiv ℂ S.globalUnit

theorem globalConj_apply (Y : R) :
    S.globalConj Y = (S.globalUnit : R) * Y * ↑S.globalUnit⁻¹ :=
  rfl

omit [Fintype V] in
/-- An element commuting with the vertex unitaries of a set of vertices commutes with their
product. -/
theorem commute_noncommProd {s : Finset V}
    (comm : (s : Set V).Pairwise (Function.onFun Commute S.vertexUnit)) {Y : R}
    (hY : ∀ x ∈ s, Commute Y (S.vertexUnit x : R)) :
    Commute Y ((s.noncommProd S.vertexUnit comm : Rˣ) : R) := by
  rw [← Units.coeHom_apply, Finset.map_noncommProd]
  exact Finset.noncommProd_commute _ _ _ _ hY

/-- **`Φ` fixes the operators that commute with every `C` and every `P`**, such as the physical
fermions, which are even in the auxiliary modes, and the electric operators. Source:
arXiv:1805.05347, line 243 ("the operators `ψ` and `L_α` and `R_α` commute with `𝒰`"). -/
theorem globalConj_apply_of_commute {Y : R}
    (hY : ∀ x, ∀ ℓ ∈ O.links x, Commute Y (S.C x ℓ) ∧ Commute Y (S.P ℓ)) :
    S.globalConj Y = Y :=
  conjAlgEquiv_apply_of_commute
    (S.commute_noncommProd _ fun x _ ↦ S.commute_vertexUnit_of (hY x)).symm

/-- **A physical fermion is fixed by `Φ`**: it anticommutes with the Majorana modes and commutes
with the operators `P`. Source: arXiv:1805.05347, line 243. -/
theorem globalConj_apply_of_anticomm {w : R} (hw : S.AnticommutesWithModes w)
    (hP : ∀ ℓ, Commute w (S.P ℓ)) : S.globalConj w = w :=
  S.globalConj_apply_of_commute fun x ℓ hℓ ↦
    ⟨commute_cOp_of_anticomm (hw.1 x) (hw.2 x ℓ hℓ), hP ℓ⟩

/-- **`Urtrans` for an operator on a link.** Let `w` be an operator on the link `ℓ` from `x` to
`y` (it anticommutes with `P_ℓ` and commutes with the other operators `P`) that commutes with the
Majorana modes, and let `ℓ` stand between the links `Bx` and `Ax` in the order at `x` and
between `By` and `Ay` in the order at `y`. Then
`Φ(w) = i ξ (1 - 2 f_ℓ f_ℓ†) c_x w c_y` with `ξ = (∏_{Ax} P)(∏_{Ay} P)`. Source:
arXiv:1805.05347, `Urtrans`, lines 244–255, and lines 543–551. -/
theorem globalConj_linkOp {ℓ : E} {w : R} (hw : IsLinkOp S.P ℓ w)
    (hwm : S.CommutesWithModes w) {Bx Ax By Ay : List E}
    (hx : O.links (Λ.src ℓ) = Bx ++ ℓ :: Ax) (hy : O.links (Λ.dst ℓ) = By ++ ℓ :: Ay) :
    S.globalConj w = Complex.I • ((Ax.map S.P).prod * (Ay.map S.P).prod * S.linkF ℓ *
      S.c (Λ.src ℓ) * w * S.c (Λ.dst ℓ)) := by
  classical
  set x := Λ.src ℓ with hxdef
  set y := Λ.dst ℓ with hydef
  have hxy : x ≠ y := O.src_ne_dst ℓ
  have hℓx : ℓ ∈ O.links x := O.src_mem ℓ
  have hℓy : ℓ ∈ O.links y := O.dst_mem ℓ
  -- the operator commutes with the blocks of the other links
  have hwq : ∀ z, ∀ ℓ' ∈ O.links z, ℓ' ≠ ℓ → Commute w (S.C z ℓ') ∧ Commute w (S.P ℓ') :=
    fun z ℓ' hℓ' hne ↦ ⟨hwm.commute_C hℓ', (hw.commute ℓ' hne).symm⟩
  -- split `𝒰 = 𝒰_rest 𝒰_y 𝒰_x`
  have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute S.vertexUnit) :=
    fun _ _ _ _ h ↦ S.commute_vertexUnit h
  have h1 := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ x) S.vertexUnit hcomm
  have h2 := Finset.noncommProd_erase_mul (Finset.univ.erase x)
    (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩) S.vertexUnit
    (fun _ ha _ hb h ↦ hcomm (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h)
  rw [globalConj, globalUnit, ← h1, ← h2, conjAlgEquiv_mul, conjAlgEquiv_mul,
    conjAlgEquiv_vertexUnit, conjAlgEquiv_vertexUnit]
  -- the vertex conjugations at `x` and at `y`
  have hbx : S.blocks x = (Bx.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ')) ++
      (S.ζ x ℓ, S.P ℓ) :: Ax.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ') := by
    rw [blocks, hx, List.map_append, List.map_cons]
  have hby : S.blocks y = (By.map fun ℓ' ↦ (S.ζ y ℓ', S.P ℓ')) ++
      (S.ζ y ℓ, S.P ℓ) :: Ay.map fun ℓ' ↦ (S.ζ y ℓ', S.P ℓ') := by
    rw [blocks, hy, List.map_append, List.map_cons]
  have hrx := S.vertexRel x
  have hry := S.vertexRel y
  have hnx := LinkOrder.notMem_of_eq_append (O.nodup_links x) hx
  have hny := LinkOrder.notMem_of_eq_append (O.nodup_links y) hy
  have hsnd : ∀ (z : V) (A : List E),
      ((A.map fun ℓ' ↦ (S.ζ z ℓ', S.P ℓ')).map Prod.snd) = A.map S.P := fun z A ↦ by
    simp [List.map_map, Function.comp_def]
  -- the factor produced at `x` is fixed by the blocks at `y`
  have hfix : ∀ q ∈ S.blocks y, Commute ((Ax.map S.P).prod * S.C x ℓ) (cOp (S.c y) q.1) ∧
      Commute ((Ax.map S.P).prod * S.C x ℓ) q.2 := fun q hq ↦ by
    obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.1 hq
    exact ⟨(S.commute_prod_P_C Ax y ℓ').mul_left (S.commute_C_C hxy hℓx hℓ'),
      (S.commute_prod_P_P Ax ℓ').mul_left (S.commute_P_C ℓ' x ℓ).symm⟩
  have hmemx : ∀ p ∈ (Bx.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ')) ++
      Ax.map fun ℓ' ↦ (S.ζ x ℓ', S.P ℓ'), Commute w (cOp (S.c x) p.1) ∧ Commute w p.2 :=
    fun p hp ↦ by
      rw [← List.map_append] at hp
      obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.1 hp
      exact hwq x ℓ' (hx ▸ List.mem_append.2 ((List.mem_append.1 hℓ').imp id
        (List.mem_cons_of_mem _))) fun h ↦ hnx (h ▸ hℓ')
  have hmemy : ∀ p ∈ (By.map fun ℓ' ↦ (S.ζ y ℓ', S.P ℓ')) ++
      Ay.map fun ℓ' ↦ (S.ζ y ℓ', S.P ℓ'), Commute w (cOp (S.c y) p.1) ∧ Commute w p.2 :=
    fun p hp ↦ by
      rw [← List.map_append] at hp
      obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.1 hp
      exact hwq y ℓ' (hy ▸ List.mem_append.2 ((List.mem_append.1 hℓ').imp id
        (List.mem_cons_of_mem _))) fun h ↦ hny (h ▸ hℓ')
  rw [hbx] at hrx ⊢
  rw [hby] at hry hfix ⊢
  have hcl := conj_link hrx hry hmemx hmemy (hwm.commute_C hℓx) (hwm.commute_C hℓy) hw.anticomm
    (by rwa [hsnd])
  rw [hsnd, hsnd] at hcl
  rw [hcl]
  -- the vertices other than `x` and `y` fix the result
  rw [conjAlgEquiv_apply_of_commute]
  · have hζxcy : S.ζ x ℓ * S.c y = -(S.c y * S.ζ x ℓ) := by
      rw [S.c_anticomm_ζ y x ℓ hℓx, neg_neg]
    exact conj_link_eq_urtrans (S.commute_prod_P_C Ay x ℓ) (S.c_anticomm_ζ x y ℓ hℓy) hζxcy
      (S.c_anticomm_ζ y y ℓ hℓy) (S.c_anticomm_ζ x x ℓ hℓx) (hwm.1 y)
  refine (S.commute_noncommProd _ fun z hz ↦ S.commute_vertexUnit_of fun ℓ' hℓ' ↦ ?_).symm
  have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
  have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
  have hne : ℓ' ≠ ℓ := fun h ↦ O.notMem_links hzx hzy (h ▸ hℓ')
  have hC : ∀ v ∈ [x, y], Commute (S.C v ℓ) (S.C z ℓ') := fun v hv ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [S.commute_C_C hzx.symm hℓx hℓ', S.commute_C_C hzy.symm hℓy hℓ']
  refine ⟨?_, ?_⟩
  · exact ((S.commute_prod_P_C Ax z ℓ').mul_left (hC x (by simp))).mul_left
      (((S.commute_prod_P_C Ay z ℓ').mul_left (hC y (by simp))).mul_left
        (hwq z ℓ' hℓ' hne).1)
  · exact ((S.commute_prod_P_P Ax ℓ').mul_left (S.commute_P_C ℓ' x ℓ).symm).mul_left
      (((S.commute_prod_P_P Ay ℓ').mul_left (S.commute_P_C ℓ' y ℓ).symm).mul_left
        (hwq z ℓ' hℓ' hne).2)

section Matrices

variable {n : Type*}

/-- **`Urtrans` for a link variable**: a matrix whose entries are operators on the link `ℓ` that
commute with the Majorana modes transforms by `Urtrans`, with the sign factor
`ξ = (∏_{Ax} P)(∏_{Ay} P)` of the links after `ℓ` at its two ends. Source: arXiv:1805.05347,
`Urtrans`, lines 244–255. -/
theorem urtrans {ℓ : E} {U : Matrix n n R}
    (hU : ∀ i j, IsLinkOp S.P ℓ (U i j) ∧ S.CommutesWithModes (U i j)) {Bx Ax By Ay : List E}
    (hx : O.links (Λ.src ℓ) = Bx ++ ℓ :: Ax) (hy : O.links (Λ.dst ℓ) = By ++ ℓ :: Ay) :
    Urtrans (S.globalConj : R →+* R) ((Ax.map S.P).prod * (Ay.map S.P).prod) (S.linkF ℓ)
      (S.c (Λ.src ℓ)) (S.c (Λ.dst ℓ)) U :=
  fun i j ↦ S.globalConj_linkOp (hU i j).1 (hU i j).2 hx hy

/-- **`Urtrans` for a horizontal link** with the sign factor `ξ_h` of `sgnfactors`: in the order
`h, v, h', v'`, the horizontal link `ℓ` from `x` to `y` is followed at `x` by the upper, left and
lower links `x₂, x₃, x₄`, and at `y` by the lower link `y₄`, so
`ξ_h = P_{x₂} P_{x₃} P_{x₄} P_{y₄}`. Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`,
lines 244–255, and Fig. 2a, 2c. -/
theorem urtrans_hor {ℓ x₂ x₃ x₄ y₄ : E} {U : Matrix n n R}
    (hU : ∀ i j, IsLinkOp S.P ℓ (U i j) ∧ S.CommutesWithModes (U i j)) {Bx By : List E}
    (hx : O.links (Λ.src ℓ) = Bx ++ [ℓ, x₂, x₃, x₄]) (hy : O.links (Λ.dst ℓ) = By ++ [ℓ, y₄]) :
    Urtrans (S.globalConj : R →+* R) (xiHor S.P x₂ x₃ x₄ y₄) (S.linkF ℓ) (S.c (Λ.src ℓ))
      (S.c (Λ.dst ℓ)) U := by
  have h := S.urtrans hU hx hy
  rwa [show ([x₂, x₃, x₄].map S.P).prod * ([y₄].map S.P).prod = xiHor S.P x₂ x₃ x₄ y₄ by
    simp [xiHor_eq, mul_assoc]] at h

/-- **`Urtrans` for a vertical link** with the sign factor `ξ_v` of `sgnfactors`: in the order
`h, v, h', v'`, the vertical link `ℓ` from `x` to `y` is followed at `x` by the left and lower
links `x₃, x₄`, and is the last link at `y`, so `ξ_v = P_{x₃} P_{x₄}`. Source:
arXiv:1805.05347, `Urtrans` and `sgnfactors`, lines 244–255, and Fig. 2a, 2c. -/
theorem urtrans_vert {ℓ x₃ x₄ : E} {U : Matrix n n R}
    (hU : ∀ i j, IsLinkOp S.P ℓ (U i j) ∧ S.CommutesWithModes (U i j)) {Bx By : List E}
    (hx : O.links (Λ.src ℓ) = Bx ++ [ℓ, x₃, x₄]) (hy : O.links (Λ.dst ℓ) = By ++ [ℓ]) :
    Urtrans (S.globalConj : R →+* R) (xiVert S.P x₃ x₄) (S.linkF ℓ) (S.c (Λ.src ℓ))
      (S.c (Λ.dst ℓ)) U := by
  have h := S.urtrans hU hx hy
  rwa [show ([x₃, x₄].map S.P).prod * (([] : List E).map S.P).prod = xiVert S.P x₃ x₄ by
    simp [xiVert_eq]] at h

end Matrices

end Setup

end Lattice

end FermionElimination

end LGT

end
