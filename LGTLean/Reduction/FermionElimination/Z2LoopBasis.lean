/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenRectanglePlaquettes
import LGTLean.Reduction.FermionElimination.Z2OpenLattice
import LGTLean.Reduction.FermionElimination.Z2Sectors
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The loop basis of the auxiliary field

The auxiliary `ℤ₂` gauge field of arXiv:1805.05347, section 4, puts a qubit on every link, on the
state space `⨂_ℓ ℂ²` (`LGT.Z2Extension.QubitSpace`). Its configurations `z : E → ℤˣ`, with `1`
for `|0⟩` and `-1` for `|1⟩`, label the product basis (`LGT.Z2Extension.configBasis`), on which
`Z_ℓ` acts by `z_ℓ` and `X_ℓ` flips `z_ℓ`. The space `ℋ_aux` of the states obeying the dual Gauss
law `Gauss3` is spanned by the loop patterns, the configurations with an even number of `|1⟩` at
every plaquette, and every loop pattern is `A_L |L = 0⟩` for a product `A_L` of the operators
`A_x = X_h X_v X_{h'} X_{v'}`; there are `2^{N_v}` of them, so `dim ℋ_aux = 2^{N_v}` (lines
414–425).

Here the statement is proved on any finite connected lattice and in the sector of any
configuration `c` of the auxiliary field (`LGT.Z2Extension.auxSpace`): the states with
`(∏_{ℓ ∈ p} Z_ℓ) ψ = c(p) ψ` around every closed path `p`, `c(p)` the holonomy of `c`; the
sector of the source is `c = 1`, the reference state `|c⟩` being then `|L = 0⟩`. For a function
`t : V → ℤˣ` the operator `A_t = ∏_ℓ X_ℓ^{t(src ℓ) t(dst ℓ)}` (`LGT.Z2Extension.vertexFlip`) is the
product of the `A_x` over the vertices with `t_x = -1`, the operator `A_L` of the source. The
states `A_t |c⟩`, for the `t` with `t_o = 1` at a chosen vertex `o`, form a basis of the sector
(`LGT.Z2Extension.loopBasis`): they are distinct configurations, since `t ↦ t(src) t(dst)` is
injective on these `t` for a connected lattice, and every configuration `z` in the sector is one
of them, since `z c` has trivial holonomy around every closed path and is therefore the
coboundary of its holonomy from `o`. With an outside vertex `o`, at which no Gauss law is imposed,
the `t` with `t_o = 1` are the `2^{N_v}` operators `A_L` of the source; on the open rectangle,
whose sector is defined by the law at its bulk, boundary and corner plaquettes
(`LGT.Z2Extension.mem_auxSpace_openRectangle_iff`), the dimension is `2^{N_v}` for the
`N_v = (m + 1)(k + 1)` vertices of the rectangle (`LGT.Z2Extension.finrank_auxSpace_openRectangle`,
line 418).

## Main definitions

* `LGT.Z2Extension.qubitBasis` — the basis `|0⟩, |1⟩` of a qubit, labelled by `1, -1`.
* `LGT.Z2Extension.configBasis` — the product basis of `⨂_ℓ ℂ²`, labelled by configurations.
* `LGT.Z2Extension.vertexFlip` — the operator `A_t = ∏_ℓ X_ℓ^{t(src ℓ) t(dst ℓ)}`.
* `LGT.Z2Extension.auxSpace` — the states of the sector `c`, obeying the dual Gauss law.
* `LGT.Z2Extension.loopBasis` — the basis `A_t |c⟩` of the sector.

## Main results

* `LGT.Z2Extension.zString_qubitSite_configBasis` — a string of `Z` acts on a configuration by
  its holonomy.
* `LGT.Z2Extension.vertexFlip_configBasis` — `A_t |z⟩ = |t(src) t(dst) z⟩`.
* `LGT.Z2Extension.mem_auxSpace_iff` — a state lies in the sector exactly when all the
  configurations of its expansion have the holonomies of `c`.
* `LGT.Z2Extension.linearIndependent_vertexFlip_configBasis`,
  `LGT.Z2Extension.span_vertexFlip_configBasis` — the states `A_t |c⟩` are linearly
  independent and span the sector.
* `LGT.Z2Extension.finrank_auxSpace` — the sector has dimension the number of `t` with
  `t_o = 1`.
* `LGT.Z2Extension.mem_auxSpace_openRectangle_iff`,
  `LGT.Z2Extension.finrank_auxSpace_openRectangle` — on the open rectangle the sector is defined
  by the plaquettes of Fig. 3a and has dimension `2^{N_v}`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace Z2Extension

open GaugeSystem Matrix

/-! ### The product basis -/

/-- The labelling of the basis states of a qubit by signs, `|0⟩` by `1` and `|1⟩` by `-1`, the
eigenvalues of `Z` (arXiv:1805.05347, line 380). -/
def signEquiv : ℤˣ ≃ Fin 2 where
  toFun u := if u = 1 then 0 else 1
  invFun i := if i = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv i := by fin_cases i <;> decide

/-- **The basis of a qubit labelled by signs**: `|0⟩` for `1` and `|1⟩` for `-1`, with
`Z|0⟩ = |0⟩` and `X|0⟩ = |1⟩` (arXiv:1805.05347, line 380). -/
def qubitBasis : Module.Basis ℤˣ ℂ (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).reindex signEquiv.symm

theorem qubitBasis_apply (u : ℤˣ) : qubitBasis u = Pi.single (signEquiv u) 1 := by
  simp [qubitBasis]

/-- `Z |u⟩ = u |u⟩` (arXiv:1805.05347, line 380). -/
theorem pauliZ_mulVec_qubitBasis (u : ℤˣ) :
    pauliZ *ᵥ qubitBasis u = unitSign u • qubitBasis u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    ext j <;> fin_cases j <;> simp [qubitBasis_apply, signEquiv, pauliZ, unitSign]

/-- `X^s |u⟩ = |s u⟩`: the operator `X` flips the qubit (arXiv:1805.05347, line 380). -/
theorem flip_mulVec_qubitBasis (s u : ℤˣ) :
    (flip s : Qubit) *ᵥ qubitBasis u = qubitBasis (s * u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [signHom_neg_one]
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      ext j <;> fin_cases j <;> simp [qubitBasis_apply, signEquiv, pauliXUnit, pauliX]

variable {E : Type*} [Fintype E] [DecidableEq E]

variable (E) in
/-- **The configuration basis of the auxiliary field**: the product states
`|z⟩ = ⨂_ℓ |z_ℓ⟩` of `⨂_ℓ ℂ²`, labelled by the configurations `z : E → ℤˣ` (arXiv:1805.05347,
lines 380 and 414–418). -/
def configBasis : Module.Basis (E → ℤˣ) ℂ (QubitSpace E) :=
  Basis.piTensorProduct fun _ ↦ qubitBasis

omit [DecidableEq E] in
theorem configBasis_apply (z : E → ℤˣ) :
    configBasis E z = PiTensorProduct.tprod ℂ fun e ↦ qubitBasis (z e) :=
  Basis.piTensorProduct_apply _ z

omit [Fintype E] in
/-- The qubit of the link `e` acts on the factor of `e` of a product state. -/
theorem qubitSite_tprod (e : E) (a : Qubit) (v : E → Fin 2 → ℂ) :
    qubitSite E e a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v e (a *ᵥ v e)) := by
  simp only [qubitSite, AlgHom.comp_apply, ManyBody.siteEnd_tprod]
  rfl

/-- `Z_ℓ |z⟩ = z_ℓ |z⟩` (arXiv:1805.05347, line 380). -/
theorem qubitSite_pauliZ_configBasis (e : E) (z : E → ℤˣ) :
    qubitSite E e pauliZ (configBasis E z) = unitSign (z e) • configBasis E z := by
  rw [configBasis_apply, qubitSite_tprod, pauliZ_mulVec_qubitBasis,
    MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self]

/-- `X_ℓ^s |z⟩ = |z'⟩` with `z'_ℓ = s z_ℓ` and `z'` equal to `z` at the other links
(arXiv:1805.05347, line 380). -/
theorem qubitSite_flip_configBasis (e : E) (s : ℤˣ) (z : E → ℤˣ) :
    qubitSite E e (flip s) (configBasis E z) = configBasis E (Function.update z e (s * z e)) := by
  rw [configBasis_apply, configBasis_apply, qubitSite_tprod, flip_mulVec_qubitBasis]
  congr 1
  funext e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [h]

variable {V : Type*} {Λ : Lattice V E}

/-- **A string of `Z` acts on a configuration by its holonomy**: `(∏_{ℓ ∈ p} Z_ℓ) |z⟩ = z(p) |z⟩`,
the operator of the dual Gauss law `Gauss3` (arXiv:1805.05347, lines 399–403). -/
theorem zString_qubitSite_configBasis (z : E → ℤˣ) :
    ∀ {x y : V} (p : Λ.Path x y),
      zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p (configBasis E z) =
        unitSign (p.holonomy z) • configBasis E z
  | _, _, .nil _ => by simp [unitSign]
  | _, _, .forward e p => by
    rw [zString_forward, mul_apply_eq_comp, zString_qubitSite_configBasis z p, map_smul,
      qubitSite_pauliZ_configBasis, smul_smul, Lattice.Path.holonomy_forward, unitSign_mul,
          mul_comm]
  | _, _, .backward e p => by
    rw [zString_backward, mul_apply_eq_comp, zString_qubitSite_configBasis z p, map_smul,
      qubitSite_pauliZ_configBasis, smul_smul, Lattice.Path.holonomy_backward, unitSign_mul,
          unitSign_inv,
      mul_comm]

/-! ### The operators `A_L` -/

variable (Λ) in
/-- **The operator `A_t`** of a function `t : V → ℤˣ`: `X_ℓ^{t(src ℓ) t(dst ℓ)}` on every link,
the product of the operators `A_x = X_h X_v X_{h'} X_{v'}` of the vertices with `t_x = -1`, each
link flipped once for every end at such a vertex. These are the operators `A_L` of
arXiv:1805.05347, lines 394–398 and 418–425. -/
def vertexFlip (t : V → ℤˣ) : Module.End ℂ (QubitSpace E) :=
  PiTensorProduct.map fun e ↦ Matrix.toLin' (flip (t (Λ.src e) * t (Λ.dst e)) : Qubit)

omit [DecidableEq E] in
/-- **`A_t |z⟩ = |t(src) t(dst) z⟩`**: the operator `A_t` multiplies a configuration by the
coboundary of `t` (arXiv:1805.05347, lines 418–425). -/
theorem vertexFlip_configBasis (t : V → ℤˣ) (z : E → ℤˣ) :
    vertexFlip Λ t (configBasis E z) =
      configBasis E ((fun e ↦ t (Λ.src e) * t (Λ.dst e)) * z) := by
  rw [configBasis_apply, configBasis_apply, vertexFlip, PiTensorProduct.map_tprod]
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, flip_mulVec_qubitBasis, Pi.mul_apply]

/-! ### The sector of a configuration -/

variable (Λ) in
/-- **The auxiliary space of the sector `c`**: the states `ψ` of `⨂_ℓ ℂ²` with
`(∏_{ℓ ∈ p} Z_ℓ) ψ = c(p) ψ` around every closed path `p`, for the holonomy `c(p)` of a
configuration `c`. For `c = 1` this is the space `ℋ_aux` of the states obeying the dual Gauss law
`Gauss3` of arXiv:1805.05347, lines 399–403 and 414–418, imposed on every closed path. -/
def auxSpace (c : E → ℤˣ) : Submodule ℂ (QubitSpace E) :=
  ⨅ (x : V) (p : Λ.Path x x),
    Module.End.eigenspace (zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p)
      (unitSign (p.holonomy c))

omit [Fintype E] in
theorem mem_auxSpace {c : E → ℤˣ} {ψ : QubitSpace E} :
    ψ ∈ auxSpace Λ c ↔ ∀ (x : V) (p : Λ.Path x x),
      zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p ψ =
        unitSign (p.holonomy c) • ψ := by
  simp [auxSpace, Submodule.mem_iInf]

/-- The sign `±1 ∈ ℂ` determines the element of `ℤˣ`. -/
theorem unitSign_injective : Function.Injective unitSign := fun _ _ h ↦
  Units.ext (Int.cast_injective h)

/-- The coefficient of `|z⟩` in `(∏_{ℓ ∈ p} Z_ℓ) ψ` is `z(p)` times that in `ψ`
(arXiv:1805.05347, lines 399–403). -/
theorem configBasis_repr_zString (z : E → ℤˣ) {x y : V} (p : Λ.Path x y) (ψ : QubitSpace E) :
    (configBasis E).repr (zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p ψ) z =
      unitSign (p.holonomy z) * (configBasis E).repr ψ z := by
  have h : ((configBasis E).coord z).comp
      (zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p) =
      unitSign (p.holonomy z) • (configBasis E).coord z := (configBasis E).ext fun w ↦ by
    rcases eq_or_ne w z with rfl | hwz
    · simp [zString_qubitSite_configBasis]
    · simp [zString_qubitSite_configBasis, hwz]
  exact LinearMap.congr_fun h ψ

/-- If `(∏_{ℓ ∈ p} Z_ℓ) ψ = u ψ`, every configuration `z` in the expansion of `ψ` has holonomy
`z(p) = u` (arXiv:1805.05347, lines 399–403 and 414–418). -/
theorem holonomy_eq_of_configBasis_repr_ne_zero {ψ : QubitSpace E} {x : V} {p : Λ.Path x x}
    {u : ℤˣ} (h : zString (Q := Module.End ℂ (QubitSpace E)) (qubitSite E) p ψ = unitSign u • ψ)
    {z : E → ℤˣ} (hz : (configBasis E).repr ψ z ≠ 0) : p.holonomy z = u := by
  have h' := congrArg (fun φ ↦ (configBasis E).repr φ z) h
  simp only [configBasis_repr_zString, map_smul, Finsupp.smul_apply, smul_eq_mul] at h'
  exact unitSign_injective (mul_right_cancel₀ hz h')

/-- **The sector in the configuration basis**: a state lies in the sector `c` exactly when every
configuration `z` of its expansion has the holonomies of `c` around all closed paths. For
`c = 1` these are the loop patterns of arXiv:1805.05347, lines 414–418. -/
theorem mem_auxSpace_iff {c : E → ℤˣ} {ψ : QubitSpace E} :
    ψ ∈ auxSpace Λ c ↔ ∀ z, (configBasis E).repr ψ z ≠ 0 →
      ∀ (x : V) (p : Λ.Path x x), p.holonomy z = p.holonomy c := by
  refine ⟨fun h z hz x p ↦ holonomy_eq_of_configBasis_repr_ne_zero (mem_auxSpace.1 h x p) hz,
    fun h ↦ mem_auxSpace.2 fun x p ↦ ?_⟩
  conv_lhs => rw [← (configBasis E).sum_repr ψ]
  conv_rhs => rw [← (configBasis E).sum_repr ψ]
  simp only [map_sum, map_smul, zString_qubitSite_configBasis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : (configBasis E).repr ψ z = 0
  · simp [hz]
  · rw [h z hz x p, smul_comm]

omit [Fintype E] [DecidableEq E] in
/-- Two functions on the vertices of a connected lattice with the same coboundary and the same
value at `o` are equal. -/
theorem eq_of_coboundary_eq (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V)
    {t t' : V → ℤˣ} (ho : t o = t' o)
    (h : ∀ e, t (Λ.src e) * t (Λ.dst e) = t' (Λ.src e) * t' (Λ.dst e)) : t = t' := by
  have key : ∀ a b c d : ℤˣ, a * b = c * d → a * c = b * d := by
    intro a b c d
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;>
        rcases Int.units_eq_one_or d with rfl | rfl <;> decide
  have hs := fun x ↦ Lattice.Path.eq_of_forall_src_eq_dst (s := t * t')
    (fun e ↦ key _ _ _ _ (h e)) (hconn o x).some
  funext x
  have hx := hs x
  simp only [Pi.mul_apply, ho, Int.units_mul_self] at hx
  rw [eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hx
  exact hx

/-- **The states `A_t |c⟩` lie in the sector `c`**: the coboundary of `t` has trivial holonomy
around every closed path (arXiv:1805.05347, lines 418–425). -/
theorem vertexFlip_configBasis_mem_auxSpace (c : E → ℤˣ) (t : V → ℤˣ) :
    vertexFlip Λ t (configBasis E c) ∈ auxSpace Λ c := by
  refine mem_auxSpace.2 fun x p ↦ ?_
  rw [vertexFlip_configBasis, zString_qubitSite_configBasis, Lattice.Path.holonomy_mul,
    Lattice.Path.holonomy_coboundary, Int.units_mul_self, one_mul]

omit [DecidableEq E] in
/-- **The states `A_t |c⟩` with `t_o = 1` are linearly independent** on a connected lattice
(arXiv:1805.05347, lines 418–425). -/
theorem linearIndependent_vertexFlip_configBasis (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (o : V) (c : E → ℤˣ) :
    LinearIndependent ℂ fun t : {t : V → ℤˣ // t o = 1} ↦
      vertexFlip Λ t.val (configBasis E c) := by
  simp only [vertexFlip_configBasis]
  refine (configBasis E).linearIndependent.comp _ fun t t' htt ↦ Subtype.ext ?_
  refine eq_of_coboundary_eq hconn o (t.property.trans t'.property.symm) fun e ↦ ?_
  exact congrFun (mul_right_cancel htt) e

/-- **The states `A_t |c⟩` with `t_o = 1` span the sector `c`** on a connected lattice: every
configuration `z` with the holonomies of `c` is `A_t |c⟩`, for `t` the holonomy of `z c` from
`o`. Source: arXiv:1805.05347, lines 414–425. -/
theorem span_vertexFlip_configBasis (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V)
    (c : E → ℤˣ) :
    Submodule.span ℂ (Set.range fun t : {t : V → ℤˣ // t o = 1} ↦
      vertexFlip Λ t.val (configBasis E c)) = auxSpace Λ c := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun ψ hψ ↦ ?_
  · rintro _ ⟨t, rfl⟩
    exact vertexFlip_configBasis_mem_auxSpace c t.val
  rw [← (configBasis E).sum_repr ψ]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  by_cases hz : (configBasis E).repr ψ z = 0
  · simp [hz]
  have hzc := mem_auxSpace_iff.1 hψ z hz
  have hg : ∀ p : Λ.Path o o, p.holonomy (z * c) = 1 := fun p ↦ by
    rw [Lattice.Path.holonomy_mul, hzc o p, Int.units_mul_self]
  let π := fun v ↦ (hconn o v).some
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨fun v ↦ (π v).holonomy (z * c),
    hg _⟩, ?_⟩)
  dsimp only
  rw [vertexFlip_configBasis]
  congr 1
  funext e
  have h := Lattice.Path.holonomy_mul_eq_of_forall_holonomy_eq_one π (z * c) hg e
  simp only [Pi.mul_apply] at h ⊢
  rw [← h, ← mul_assoc, Int.units_mul_self, one_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- **The loop basis of the sector `c`**: on a connected lattice the states `A_t |c⟩`, for the
functions `t : V → ℤˣ` with `t_o = 1`, form a basis of the states obeying the dual Gauss law of
the sector. For `c = 1` it is the basis `|L⟩ = A_L |L = 0⟩` of `ℋ_aux` of arXiv:1805.05347,
lines 414–425. -/
def loopBasis (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) (c : E → ℤˣ) :
    Module.Basis {t : V → ℤˣ // t o = 1} ℂ (auxSpace Λ c) :=
  (Module.Basis.span (linearIndependent_vertexFlip_configBasis hconn o c)).map
    (LinearEquiv.ofEq _ _ (span_vertexFlip_configBasis hconn o c))

theorem loopBasis_apply (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) (c : E → ℤˣ)
    (t : {t : V → ℤˣ // t o = 1}) :
    (loopBasis hconn o c t : QubitSpace E) = vertexFlip Λ t.val (configBasis E c) := by
  simp [loopBasis, Module.Basis.span_apply]

omit [Fintype E] in
/-- **The dimension of the sector `c`** is the number of functions `t : V → ℤˣ` with `t_o = 1`,
`2^{N_v - 1}` on a connected lattice of `N_v` vertices (arXiv:1805.05347, line 418). -/
theorem finrank_auxSpace [Finite E] [Fintype V] [DecidableEq V]
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) (c : E → ℤˣ) :
    Module.finrank ℂ (auxSpace Λ c) = Fintype.card {t : V → ℤˣ // t o = 1} := by
  have := Fintype.ofFinite E
  exact Module.finrank_eq_card_basis (loopBasis hconn o c)

/-! ### The open rectangle -/

/-- **The sector of the open rectangle is defined by its plaquettes**: a state obeys
`(∏_{ℓ ∈ p} Z_ℓ) ψ = c(p) ψ` around every closed path exactly when it does so at the bulk,
boundary and corner plaquettes of arXiv:1805.05347, Fig. 3a (lines 399–405); for `c = 1` this is
the space `ℋ_aux` of the source, defined by `Gauss3` at its plaquettes. -/
theorem mem_auxSpace_openRectangle_iff {m k : ℕ} {c : OpenRectangleLink m k → ℤˣ}
    {ψ : QubitSpace (OpenRectangleLink m k)} :
    ψ ∈ auxSpace (openRectangle m k) c ↔ ∀ i,
      zString (Q := Module.End ℂ (QubitSpace _)) (qubitSite _) (openRectanglePlaquette i).2 ψ =
        unitSign ((openRectanglePlaquette i).2.holonomy c) • ψ := by
  refine ⟨fun h i ↦ mem_auxSpace.1 h _ _, fun h ↦ mem_auxSpace_iff.2 fun z hz _ p ↦ ?_⟩
  exact holonomy_eq_of_openRectanglePlaquette
    (fun i ↦ holonomy_eq_of_configBasis_repr_ne_zero (h i) hz) p

/-- The functions on the vertices of the lattice with an outside vertex that are `1` there are
the functions on the other vertices. -/
theorem card_subtype_apply_none_eq_one {W : Type*} [Fintype W] [DecidableEq W] :
    Fintype.card {t : Option W → ℤˣ // t none = 1} = 2 ^ Fintype.card W := by
  rw [Fintype.card_subtype, ← card_fixingSet_none]
  congr 1
  ext t
  simp [mem_fixingSet]

/-- **The auxiliary space of the open rectangle has dimension `2^{N_v}`**: the states obeying the
dual Gauss law of the sector `c` at the bulk, boundary and corner plaquettes of Fig. 3a have the
basis `A_L |c⟩`, for the `2^{N_v}` products `A_L` of the operators `A_x` at the
`N_v = (m + 1)(k + 1)` vertices of the rectangle. For `c = 1` this is `dim ℋ_aux = 2^{N_v}` of
arXiv:1805.05347, line 418. -/
theorem finrank_auxSpace_openRectangle (m k : ℕ) (c : OpenRectangleLink m k → ℤˣ) :
    Module.finrank ℂ (auxSpace (openRectangle m k) c) = 2 ^ ((m + 1) * (k + 1)) := by
  rw [finrank_auxSpace (openRectangle_connected m k) none c, card_subtype_apply_none_eq_one]
  simp

end Z2Extension

end LGT
