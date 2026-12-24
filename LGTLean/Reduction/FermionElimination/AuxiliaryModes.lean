/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CentralParity
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Reduction.FermionElimination.PathTerms
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Elimination of fermionic matter for a gauge system: the auxiliary modes

The transformation `𝒰` of Zohar and Cirac acts on the physical Hilbert space of a lattice gauge
theory with fermionic matter together with auxiliary Majorana modes: a mode `c_x` of type I at
every vertex and a mode `ζ_{x,ℓ}` of type II at every end of every link, all of them fermions
that anticommute with each other and with the physical fermions (lines 210–220 of the source).
`LGT.FermionElimination.Setup` axiomatizes these modes in an abstract algebra. This file
constructs them for any gauge system with fermionic matter and puts the gauge system and the
transformation in one algebra, so that the statements of
`LGTLean.Reduction.FermionElimination.PathTerms` apply to its Hamiltonian.

**The algebra.** For a gauge system with observables in `𝒜` and Jordan–Wigner string elements
`τ_v` at the vertices, the auxiliary modes are the generators `γ_k` of the complex Clifford algebra
of the form `Σ_k x_k²` on `ℂ^K`, `K = V ⊕ V × E`. The physical observables are `a ⊗ 1` in
`𝒜 ⊗ Cl`, and the auxiliary modes are `Γ ⊗ γ_k`, with `Γ = ∏_v τ_v` the total parity of the
matter (a Klein factor). They square to one and anticommute with each other, commute with the link
operators and with the even matter operators, and anticommute with the global fermions
`ψ_y = (∏_{l<y} τ_l) ψ^{loc}_y`, since these anticommute with `Γ`. This realizes the
anticommutation of the physical and auxiliary fermions with an ordinary tensor product.

**The operators `P`.** For an element `z` of order two with `D(z) = -1` the operator
`P_ℓ = Θᴸ_z` on the link `ℓ` squares to one and anticommutes with the link variable and its
reverse (`LGTLean.Gauge.CentralParity`); it commutes with the electric terms, which are
invariant under every left translation. With these data
`LGT.GaugeSystem.eliminationSetup` is a `LGT.FermionElimination.Setup`.

**The vacuum of the modes of type II.** For every `Setup` the operators `f_ℓ f_ℓ†` are commuting
projections, and their product `LGT.FermionElimination.Setup.vacuum` satisfies
`f_ℓ f_ℓ† Ω = Ω` for every link: right multiplication by it projects onto the vacuum of the modes
of type II, `f_ℓ Ω_{II} = 0` (lines 258–262 of the source).

**The transformed Hamiltonian.** For the fermionic Kogut–Susskind Hamiltonian
`H = Σ_e E_e + Σ_v M_v + Σ_p β_p Tr W(p) + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}` of a gauge system,
`LGT.GaugeSystem.globalConj_fermionicHamiltonian` computes `𝒰 H 𝒰† Ω` for every `Ω` in the vacuum
of the modes of type II: the electric and mass terms are fixed (the mass terms must commute with
`τ`), every Wilson loop is multiplied by its sign factor `ξ` and the coefficient
`(-1)^k (-i)^N (-1)^r` of `LGT.FermionElimination.Setup.globalConj_trace_path`, and every
hopping term becomes `(-1)^k (-i)^N (-1)^r ξ η†_x W(p) η_y` with `η = c ψ` (`etadef`). This is
`H̃ = H̃_M + H̃_E + H̃_B + H̃_I` of the source (lines 278–302) for the gauge system; the source
states it for the square lattice with the order `h, v, h', v'`, which is one choice of the link
order here.

The vacuum projection is nonzero for a nontrivial algebra of observables
(`LGT.GaugeSystem.eliminationSetup_vacuum_ne_zero` in
`LGTLean.Reduction.FermionElimination.MajoranaVacuum`). The order `h, v, h', v'` of the square
lattice of the source is `LGT.FermionElimination.squareOrder`
(`LGTLean.Reduction.FermionElimination.SquareOrder`).

Source: Zohar and Cirac, arXiv:1805.05347, lines 201–220 (the auxiliary modes, "all the majorana
operators anticommute with each other and square to the identity operator"), `Ulocdef` (lines
222–239), `Urtrans` (lines 244–255), lines 258–262 (the vacuum of the modes of type II), `etadef`
(line 267), the transformed Hamiltonian (lines 278–302), and appendix A, lines 466–514 (the
operator `P` from a central element).

## Main definitions

* `LGT.FermionElimination.majorana` — the generators of the Clifford algebra of `Σ_k x_k²`.
* `LGT.FermionElimination.Setup.vacuum` — the projection onto the vacuum of the modes of type II.
* `LGT.FermionElimination.LinkOrder.pathCoeff`, `LGT.FermionElimination.Setup.pathXi` — the
  coefficient and the sign factor of the transformed Wilson line of a path.
* `LGT.GaugeSystem.auxMode` — the auxiliary mode `Γ ⊗ γ_k`.
* `LGT.GaugeSystem.eliminationSetup` — the `Setup` of a gauge system.
* `LGT.GaugeSystem.etaHopping` — the transformed hopping term `η†_x W(p) η_y`.

## Main results

* `LGT.FermionElimination.Setup.ffDag_mul_vacuum` — `f_ℓ f_ℓ† Ω = Ω` for the vacuum projection.
* `LGT.GaugeSystem.globalConj_wilsonLoop`, `LGT.GaugeSystem.globalConj_fermionHopping` — the
  transformed Wilson loops and fermionic hopping terms of the gauge system.
* `LGT.GaugeSystem.globalConj_fermionicHamiltonian` — the transformed fermionic Kogut–Susskind
  Hamiltonian.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionElimination

/-! ### Majorana modes -/

section Majorana

variable (K : Type*) [Fintype K] [DecidableEq K]

/-- The quadratic form `Σ_k x_k²` on `ℂ^K`. -/
abbrev majoranaForm : QuadraticForm ℂ (K → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (1 : K → ℂ)

/-- The algebra of the Majorana modes indexed by `K`: the complex Clifford algebra of
`Σ_k x_k²`. -/
abbrev MajoranaAlgebra : Type _ :=
  CliffordAlgebra (majoranaForm K)

variable {K}

/-- The Majorana mode `γ_k`, the generator of the Clifford algebra for the basis vector `e_k`. -/
def majorana (k : K) : MajoranaAlgebra K :=
  CliffordAlgebra.ι (majoranaForm K) (Pi.single k 1)

theorem majoranaForm_single (k : K) : majoranaForm K (Pi.single k 1) = 1 := by
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

/-- **`γ_k² = 1`.** -/
theorem majorana_mul_self (k : K) : majorana k * majorana k = 1 := by
  rw [majorana, CliffordAlgebra.ι_sq_scalar, majoranaForm_single, map_one]

/-- **Different Majorana modes anticommute.** -/
theorem majorana_anticomm {j k : K} (h : j ≠ k) :
    majorana j * majorana k = -(majorana k * majorana j) := by
  have hp : QuadraticMap.polar (majoranaForm K) (Pi.single j 1) (Pi.single k 1) = 0 := by
    have hjk : majoranaForm K (Pi.single j 1 + Pi.single k 1) = 2 := by
      simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, Pi.single_apply,
        Pi.one_apply, one_smul]
      rw [Fintype.sum_eq_add j k h fun i hi ↦ by simp [hi.1, hi.2]]
      simp [h, Ne.symm h]
      norm_num
    rw [QuadraticMap.polar, hjk, majoranaForm_single, majoranaForm_single]
    norm_num
  have := CliffordAlgebra.ι_mul_ι_add_swap (Q := majoranaForm K) (Pi.single j 1)
    (Pi.single k 1)
  rw [hp, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

end Majorana

/-! ### Products in a tensor product -/

section Tensor

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem commute_tmul {a b : A} {u v : B} (h : Commute a b) (h' : Commute u v) :
    Commute (a ⊗ₜ[ℂ] u) (b ⊗ₜ[ℂ] v) := by
  change _ * _ = _ * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h.eq, h'.eq]

theorem tmul_mul_tmul_of_anticomm_left {a b : A} {u v : B} (h : a * b = -(b * a))
    (h' : Commute u v) : a ⊗ₜ[ℂ] u * b ⊗ₜ[ℂ] v = -(b ⊗ₜ[ℂ] v * a ⊗ₜ[ℂ] u) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h, h'.eq,
    TensorProduct.neg_tmul]

theorem tmul_mul_tmul_of_anticomm_right {a b : A} {u v : B} (h : Commute a b)
    (h' : u * v = -(v * u)) : a ⊗ₜ[ℂ] u * b ⊗ₜ[ℂ] v = -(b ⊗ₜ[ℂ] v * a ⊗ₜ[ℂ] u) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h.eq, h',
    TensorProduct.tmul_neg]

end Tensor

/-! ### The vacuum of the modes of type II -/

namespace Setup

variable {V E : Type*} {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R)

/-- `i ζ_{x,ℓ} ζ_{y,ℓ}` squares to one, for the link `ℓ` from `x` to `y`. -/
theorem modePair_mul_self (ℓ : E) :
    Complex.I • (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) *
      Complex.I • (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) = 1 := by
  have hne : (Λ.src ℓ, ℓ) ≠ (Λ.dst ℓ, ℓ) := fun h ↦ O.src_ne_dst ℓ (Prod.ext_iff.1 h).1
  have hab := S.ζ_anticomm_ζ _ ℓ (O.src_mem ℓ) _ ℓ (O.dst_mem ℓ) hne
  have ha := S.ζ_mul_self _ ℓ (O.src_mem ℓ)
  have hb := S.ζ_mul_self _ ℓ (O.dst_mem ℓ)
  rw [smul_mul_smul_comm, Complex.I_mul_I,
    show S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ * (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) =
      -(S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.src ℓ) ℓ * (S.ζ (Λ.dst ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ)) by
      rw [show S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ * (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) =
        S.ζ (Λ.src ℓ) ℓ * (S.ζ (Λ.dst ℓ) ℓ * S.ζ (Λ.src ℓ) ℓ) * S.ζ (Λ.dst ℓ) ℓ by noncomm_ring,
        show S.ζ (Λ.dst ℓ) ℓ * S.ζ (Λ.src ℓ) ℓ = -(S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ) by
          rw [hab, neg_neg]]
      noncomm_ring,
    ha, hb, mul_one, neg_smul, one_smul, neg_neg]

/-- **`f_ℓ f_ℓ†` is a projection.** -/
theorem ffDag_mul_self (ℓ : E) : S.ffDag ℓ * S.ffDag ℓ = S.ffDag ℓ :=
  projPlus_mul_self (S.modePair_mul_self ℓ)

/-- The projections `f_ℓ f_ℓ†` of different links commute: they are even in disjoint sets of
Majorana modes. -/
theorem commute_ffDag (ℓ ℓ' : E) : Commute (S.ffDag ℓ) (S.ffDag ℓ') := by
  by_cases h : ℓ = ℓ'
  · subst h; exact Commute.refl _
  have hz : ∀ x, ∀ y, Λ.src ℓ = x ∨ Λ.dst ℓ = x → Λ.src ℓ' = y ∨ Λ.dst ℓ' = y →
      S.ζ x ℓ * S.ζ y ℓ' = -(S.ζ y ℓ' * S.ζ x ℓ) := fun x y hx hy ↦
    S.ζ_anticomm_ζ x ℓ ((O.mem_links_iff x ℓ).2 hx) y ℓ' ((O.mem_links_iff y ℓ').2 hy)
      fun e ↦ h (Prod.ext_iff.1 e).2
  have hab : Commute (S.ζ (Λ.src ℓ) ℓ * S.ζ (Λ.dst ℓ) ℓ)
      (S.ζ (Λ.src ℓ') ℓ' * S.ζ (Λ.dst ℓ') ℓ') :=
    (commute_mul_of_anticomm (hz _ _ (Or.inl rfl) (Or.inl rfl))
      (hz _ _ (Or.inl rfl) (Or.inr rfl))).mul_left
      (commute_mul_of_anticomm (hz _ _ (Or.inr rfl) (Or.inl rfl))
        (hz _ _ (Or.inr rfl) (Or.inr rfl)))
  have hX := (hab.smul_left Complex.I).smul_right Complex.I
  exact commute_projPlus (commute_projPlus hX.symm).symm

variable [Fintype E]

/-- **The projection onto the vacuum of the modes of type II**, `Ω = ∏_ℓ f_ℓ f_ℓ†`, the product
of the commuting projections of the links. Source: arXiv:1805.05347, lines 258–262
(`f_r 𝒰(ℋ_phys ⊗ |Ω_I⟩ ⊗ |Ω_II⟩) = 0`). -/
def vacuum : R :=
  Finset.univ.noncommProd S.ffDag fun ℓ _ ℓ' _ _ ↦ S.commute_ffDag ℓ ℓ'

/-- **`f_ℓ f_ℓ† Ω = Ω`**: the vacuum projection lies in the vacuum of every mode of type II. -/
theorem ffDag_mul_vacuum (ℓ : E) : S.ffDag ℓ * S.vacuum = S.vacuum := by
  classical
  have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ ℓ) S.ffDag
    fun ℓ _ ℓ' _ _ ↦ S.commute_ffDag ℓ ℓ'
  rw [vacuum, ← h, ← mul_assoc, S.ffDag_mul_self]

end Setup

/-! ### The coefficient and the sign factor of a path -/

section Path

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq E]

/-- **The coefficient of a transformed Wilson line**, `(-1)^k (-i)^N (-1)^r`: `k` the crossings
of the sign factors, `N` the length of the path and `r` the number of steps taken backwards.
Source: arXiv:1805.05347, `Urtrans` (lines 244–255) and lines 609–615. -/
def LinkOrder.pathCoeff (O : LinkOrder Λ) {x y : V} (p : Λ.Path x y) : ℂ :=
  (-1) ^ listCrossings O.xiLinks p.linkList * (-Complex.I) ^ p.length * (-1) ^ p.backwardCount

/-- **The sign factor of a transformed Wilson line**: the product of the operators `P` over the
lists `xiLinks` of the links of the path. Source: arXiv:1805.05347, `Urtrans` and
`sgnfactors` (lines 244–255) and lines 609–615. -/
def Setup.pathXi {O : LinkOrder Λ} {R : Type*} [Ring R] (S : Setup O R) {x y : V}
    (p : Λ.Path x y) : R :=
  ((p.linkList.flatMap O.xiLinks).map S.P).prod

/-- The coefficient of one step forward along a link is `-i`. -/
@[simp] theorem LinkOrder.pathCoeff_forward (O : LinkOrder Λ) (e : E) :
    O.pathCoeff (.forward e (.nil (Λ.dst e))) = -Complex.I := by
  simp [LinkOrder.pathCoeff, listCrossings, Lattice.Path.linkList, Lattice.Path.length,
    Lattice.Path.backwardCount]

/-- The coefficient of one step backward along a link is `i`. -/
@[simp] theorem LinkOrder.pathCoeff_backward (O : LinkOrder Λ) (e : E) :
    O.pathCoeff (.backward e (.nil (Λ.src e))) = Complex.I := by
  simp [LinkOrder.pathCoeff, listCrossings, Lattice.Path.linkList, Lattice.Path.length,
    Lattice.Path.backwardCount]

/-- The sign factor of one step forward along a link `e` is the product of `P` over
`xiLinks e`. -/
@[simp] theorem Setup.pathXi_forward {O : LinkOrder Λ} {R : Type*} [Ring R] (S : Setup O R)
    (e : E) : S.pathXi (.forward e (.nil (Λ.dst e))) = ((O.xiLinks e).map S.P).prod := by
  simp [Setup.pathXi, Lattice.Path.linkList]

/-- The sign factor of one step backward along a link `e` is the product of `P` over
`xiLinks e`. -/
@[simp] theorem Setup.pathXi_backward {O : LinkOrder Λ} {R : Type*} [Ring R] (S : Setup O R)
    (e : E) : S.pathXi (.backward e (.nil (Λ.src e))) = ((O.xiLinks e).map S.P).prod := by
  simp [Setup.pathXi, Lattice.Path.linkList]

end Path

/-! ### The extended algebra -/

/-- The observables with the auxiliary Majorana modes adjoined: `𝒜 ⊗ Cl`, with a mode `c_x` for
every vertex `x` and a mode `ζ_{x,ℓ}` for every pair of a vertex and a link. -/
abbrev AuxAlgebra (𝒜 V E : Type*) [Ring 𝒜] [Algebra ℂ 𝒜] [Fintype V] [Fintype E] : Type _ :=
  𝒜 ⊗[ℂ] MajoranaAlgebra (V ⊕ V × E)

/-- The physical observables in the extended algebra, `a ↦ a ⊗ 1`. -/
abbrev physEmb (𝒜 V E : Type*) [Ring 𝒜] [Algebra ℂ 𝒜] [Fintype V] [Fintype E] :
    𝒜 →ₐ[ℂ] AuxAlgebra 𝒜 V E :=
  Algebra.TensorProduct.includeLeft

end FermionElimination

namespace GaugeSystem

open FermionElimination

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) (z : G)
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The auxiliary Majorana mode** `Γ ⊗ γ_k`, with the Klein factor `Γ = ∏_v τ_v`, the total
parity of the matter, so that it anticommutes with the physical fermions. Source:
arXiv:1805.05347, lines 210–220. -/
def auxMode (k : V ⊕ V × E) : AuxAlgebra 𝒜 V E :=
  GS.jwStringOn τ Finset.univ ⊗ₜ majorana k

theorem auxMode_mul_self (hτ : ∀ v, τ v * τ v = 1) (k : V ⊕ V × E) :
    GS.auxMode τ k * GS.auxMode τ k = 1 := by
  rw [auxMode, Algebra.TensorProduct.tmul_mul_tmul, GS.jwStringOn_mul_self τ hτ,
    majorana_mul_self, Algebra.TensorProduct.one_def]

theorem auxMode_anticomm {j k : V ⊕ V × E} (h : j ≠ k) :
    GS.auxMode τ j * GS.auxMode τ k = -(GS.auxMode τ k * GS.auxMode τ j) :=
  tmul_mul_tmul_of_anticomm_right (Commute.refl _) (majorana_anticomm h)

/-- A physical observable that commutes with the total parity commutes with the auxiliary
modes. -/
theorem commute_physEmb_auxMode {a : 𝒜} (h : Commute a (GS.jwStringOn τ Finset.univ))
    (k : V ⊕ V × E) : Commute (physEmb 𝒜 V E a) (GS.auxMode τ k) :=
  commute_tmul h (Commute.one_left _)

/-- A physical observable that anticommutes with the total parity anticommutes with the
auxiliary modes. -/
theorem physEmb_mul_auxMode {a : 𝒜}
    (h : a * GS.jwStringOn τ Finset.univ = -(GS.jwStringOn τ Finset.univ * a))
    (k : V ⊕ V × E) :
    physEmb 𝒜 V E a * GS.auxMode τ k = -(GS.auxMode τ k * physEmb 𝒜 V E a) :=
  tmul_mul_tmul_of_anticomm_left h (Commute.one_left _)

/-- The operator `P_ℓ = Θᴸ_z ⊗ 1` of a link. Source: arXiv:1805.05347, line 144 (`PU`) and
appendix A, lines 466–514. -/
abbrev linkParity (ℓ : E) : AuxAlgebra 𝒜 V E :=
  physEmb 𝒜 V E (GS.linkEmb ℓ ((GS.link ℓ).left z))

/-- **The fermion elimination for a gauge system**: the auxiliary modes `c_x = Γ ⊗ γ_x` and
`ζ_{x,ℓ} = Γ ⊗ γ_{x,ℓ}` and the operators `P_ℓ = Θᴸ_z ⊗ 1`, for string elements `τ_v` with
`τ_v² = 1` and an element `z` with `z² = 1`. Source: arXiv:1805.05347, lines 201–220 and
line 144. -/
def eliminationSetup (O : LinkOrder Λ) (hτ : ∀ v, τ v * τ v = 1) (hz : z * z = 1) :
    Setup O (AuxAlgebra 𝒜 V E) where
  c x := GS.auxMode τ (.inl x)
  ζ x ℓ := GS.auxMode τ (.inr (x, ℓ))
  P := GS.linkParity z
  c_mul_self x := GS.auxMode_mul_self τ hτ _
  ζ_mul_self x ℓ _ := GS.auxMode_mul_self τ hτ _
  c_anticomm_c x y h := GS.auxMode_anticomm τ (Sum.inl_injective.ne h)
  c_anticomm_ζ x y ℓ _ := GS.auxMode_anticomm τ Sum.inl_ne_inr
  ζ_anticomm_ζ x ℓ _ y ℓ' _ h := GS.auxMode_anticomm τ fun e ↦ h (Sum.inr_injective e)
  parity :=
    { commute ℓ ℓ' := by
        by_cases h : ℓ = ℓ'
        · subst h; exact Commute.refl _
        · exact (GS.link_commute h _ _).map _
      mul_self ℓ := by
        rw [← map_mul, ← map_mul, (GS.link ℓ).left_mul_self_of_sq_eq_one hz, map_one,
          map_one] }
  P_c ℓ x := GS.commute_physEmb_auxMode τ (GS.commute_linkEmb_jwStringOn ℓ _ _) _
  P_ζ ℓ x ℓ' := GS.commute_physEmb_auxMode τ (GS.commute_linkEmb_jwStringOn ℓ _ _) _

variable {O : LinkOrder Λ} {hτ : ∀ v, τ v * τ v = 1} {hz : z * z = 1}

/-- A link operator commuting with nothing but the parity of its own link is an operator on the
link in the sense of the transformation, and commutes with the auxiliary modes. -/
theorem eliminationSetup_linkOp {e : E} {a : AL e}
    (ha : ((GS.link e).left z : AL e) * a = -(a * (GS.link e).left z)) :
    IsLinkOp (GS.eliminationSetup τ z O hτ hz).P e (physEmb 𝒜 V E (GS.linkEmb e a)) ∧
      (GS.eliminationSetup τ z O hτ hz).CommutesWithModes (physEmb 𝒜 V E (GS.linkEmb e a)) := by
  have hm : ∀ k, Commute (physEmb 𝒜 V E (GS.linkEmb e a)) (GS.auxMode τ k) :=
    GS.commute_physEmb_auxMode τ (GS.commute_linkEmb_jwStringOn e a _)
  refine ⟨⟨?_, fun ℓ' h ↦ (GS.link_commute h _ _).map _⟩, fun x ↦ hm _, fun x ℓ _ ↦ hm _⟩
  change physEmb 𝒜 V E _ * physEmb 𝒜 V E _ = -(physEmb 𝒜 V E _ * physEmb 𝒜 V E _)
  rw [← map_mul, ← map_mul, ← map_mul, ha, map_neg, map_neg, map_mul]

/-- **The link variables are operators on their links** for `D(z) = -1`, and commute with the
auxiliary modes. Source: arXiv:1805.05347, `PU`, line 144. -/
theorem eliminationSetup_U (hD : D z = -1) (e : E) (i j : n) :
    IsLinkOp (GS.eliminationSetup τ z O hτ hz).P e ((physEmb 𝒜 V E).mapMatrix (GS.U e) i j) ∧
      (GS.eliminationSetup τ z O hτ hz).CommutesWithModes
        ((physEmb 𝒜 V E).mapMatrix (GS.U e) i j) :=
  GS.eliminationSetup_linkOp τ z ((GS.link e).left_mul_U_of_eq_neg_one hD i j)

/-- **The reverse link variables are operators on their links** for `D(z) = -1`, and commute
with the auxiliary modes. Source: arXiv:1805.05347, `PU`, line 144. -/
theorem eliminationSetup_Urev (hD : D z = -1) (e : E) (i j : n) :
    IsLinkOp (GS.eliminationSetup τ z O hτ hz).P e
        ((physEmb 𝒜 V E).mapMatrix (GS.Urev e) i j) ∧
      (GS.eliminationSetup τ z O hτ hz).CommutesWithModes
        ((physEmb 𝒜 V E).mapMatrix (GS.Urev e) i j) :=
  GS.eliminationSetup_linkOp τ z ((GS.link e).left_mul_Urev_of_eq_neg_one hD i j)

/-- **`Φ` fixes the physical observables that commute with the total parity and with the
operators `P`**, such as the electric and the even mass terms. Source: arXiv:1805.05347,
line 243. -/
theorem globalConj_physEmb_of_commute {a : 𝒜} (hΓ : Commute a (GS.jwStringOn τ Finset.univ))
    (hP : ∀ ℓ, Commute a (GS.linkEmb ℓ ((GS.link ℓ).left z))) :
    (GS.eliminationSetup τ z O hτ hz).globalConj (physEmb 𝒜 V E a) = physEmb 𝒜 V E a := by
  have hm : (GS.eliminationSetup τ z O hτ hz).CommutesWithModes (physEmb 𝒜 V E a) :=
    ⟨fun x ↦ GS.commute_physEmb_auxMode τ hΓ _, fun x ℓ _ ↦ GS.commute_physEmb_auxMode τ hΓ _⟩
  exact Setup.globalConj_apply_of_commute _ fun x ℓ hℓ ↦
    ⟨hm.commute_C hℓ, (hP ℓ).map (physEmb 𝒜 V E)⟩

/-- **The electric terms are fixed by `Φ`**: an invariant link operator commutes with the
total parity and with `P`. Source: arXiv:1805.05347, line 243 and `PE` (line 150). -/
theorem globalConj_electric {e : E} {a : AL e} (ha : a ∈ (GS.link e).invariants) :
    (GS.eliminationSetup τ z O hτ hz).globalConj (physEmb 𝒜 V E (GS.linkEmb e a)) =
      physEmb 𝒜 V E (GS.linkEmb e a) := by
  refine GS.globalConj_physEmb_of_commute τ z (GS.commute_linkEmb_jwStringOn e a _) fun ℓ ↦ ?_
  by_cases h : ℓ = e
  · subst h
    exact (((GaugeLink.mem_invariants_iff _).1 ha).1 z).symm.map _
  · exact GS.link_commute (Ne.symm h) _ _

/-- **The mass terms are fixed by `Φ`** when they commute with the string element of their
vertex. Source: arXiv:1805.05347, line 243. -/
theorem globalConj_mass {v : V} {a : AM v} (ha : Commute (τ v) a) :
    (GS.eliminationSetup τ z O hτ hz).globalConj (physEmb 𝒜 V E (GS.matterEmb v a)) =
      physEmb 𝒜 V E (GS.matterEmb v a) :=
  GS.globalConj_physEmb_of_commute τ z (GS.commute_jwStringOn_univ_matterEmb ha).symm
    fun ℓ ↦ (GS.link_matter_commute ℓ v _ a).symm

omit [DecidableEq V] [DecidableEq E] in
/-- The image of a Wilson line in the extended algebra is the product over the steps of the
images of the link variables. -/
theorem mapMatrix_physEmb_wilsonLine {x y : V} (p : Λ.Path x y) :
    (physEmb 𝒜 V E).mapMatrix (GS.wilsonLine p) =
      (p.steps.map fun s ↦ if s.2 then (physEmb 𝒜 V E).mapMatrix (GS.Urev s.1)
        else (physEmb 𝒜 V E).mapMatrix (GS.U s.1)).prod := by
  rw [GS.wilsonLine_eq_prod_steps, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- **The transformed Wilson loop of a gauge system**: for `D(z) = -1`, every closed path `p`
and every `Ω` in the vacuum of the modes of type II,
`Φ(Tr W(p)) Ω = (-1)^k (-i)^N (-1)^r ξ Tr W(p) Ω`. For the plaquettes of the square lattice
this is `HBtr`. Source: arXiv:1805.05347, `HBtr` (lines 294–302), line 304, and appendix B,
lines 584–615; an extension of the source beyond the plaquette. -/
theorem globalConj_wilsonLoop (hD : D z = -1) {x : V} (p : Λ.Path x x) {Ω : AuxAlgebra 𝒜 V E}
    (hΩ : ∀ ℓ, (GS.eliminationSetup τ z O hτ hz).ffDag ℓ * Ω = Ω) :
    (GS.eliminationSetup τ z O hτ hz).globalConj (physEmb 𝒜 V E (GS.wilsonLoop p)) * Ω =
      O.pathCoeff p • ((GS.eliminationSetup τ z O hτ hz).pathXi p *
        physEmb 𝒜 V E (GS.wilsonLoop p) * Ω) := by
  have hW : physEmb 𝒜 V E (GS.wilsonLoop p) =
      trace ((physEmb 𝒜 V E).mapMatrix (GS.wilsonLine p)) := by
    rw [wilsonLoop, trace, trace, map_sum]
    rfl
  rw [hW, GS.mapMatrix_physEmb_wilsonLine]
  exact (GS.eliminationSetup τ z O hτ hz).globalConj_trace_path p
    (GS.eliminationSetup_U τ z hD) (GS.eliminationSetup_Urev τ z hD) hΩ

variable [LinearOrder V]

/-- **The transformed hopping term** `η†_x W(p) η_y`, with `η†_x = ψ†_x c_x` and
`η_y = c_y ψ_y` (`etadef`) for the global fermions `ψ` and the auxiliary modes `c` of type I.
Source: arXiv:1805.05347, `etadef`, line 267. -/
def etaHopping {x y : V} (p : Λ.Path x y) : AuxAlgebra 𝒜 V E :=
  (fun m ↦ physEmb 𝒜 V E (GS.jwCreation τ x m) * GS.auxMode τ (.inl x)) ⬝ᵥ
    ((physEmb 𝒜 V E).mapMatrix (GS.wilsonLine p) *ᵥ
      fun m ↦ GS.auxMode τ (.inl y) * physEmb 𝒜 V E (GS.jwAnnihilation τ y m))

/-- The global fermions anticommute with the auxiliary modes and commute with the operators
`P`. -/
theorem eliminationSetup_fermion (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (x y : V) (m : n) :
    (GS.eliminationSetup τ z O hτ hz).AnticommutesWithModes
        (physEmb 𝒜 V E (GS.jwCreation τ x m)) ∧
      (GS.eliminationSetup τ z O hτ hz).AnticommutesWithModes
        (physEmb 𝒜 V E (GS.jwAnnihilation τ y m)) ∧
      ∀ ℓ, Commute (physEmb 𝒜 V E (GS.jwCreation τ x m))
          ((GS.eliminationSetup τ z O hτ hz).P ℓ) ∧
        Commute (physEmb 𝒜 V E (GS.jwAnnihilation τ y m))
          ((GS.eliminationSetup τ z O hτ hz).P ℓ) := by
  have hc : ∀ k, physEmb 𝒜 V E (GS.jwCreation τ x m) * GS.auxMode τ k =
      -(GS.auxMode τ k * physEmb 𝒜 V E (GS.jwCreation τ x m)) :=
    GS.physEmb_mul_auxMode τ (by rw [GS.jwStringOn_univ_mul_jwCreation hJW, neg_neg])
  have ha : ∀ k, physEmb 𝒜 V E (GS.jwAnnihilation τ y m) * GS.auxMode τ k =
      -(GS.auxMode τ k * physEmb 𝒜 V E (GS.jwAnnihilation τ y m)) :=
    GS.physEmb_mul_auxMode τ (by rw [GS.jwStringOn_univ_mul_jwAnnihilation hJW, neg_neg])
  exact ⟨⟨fun _ ↦ hc _, fun _ _ _ ↦ hc _⟩, ⟨fun _ ↦ ha _, fun _ _ _ ↦ ha _⟩, fun ℓ ↦
    ⟨((GS.commute_linkEmb_jwCreation ℓ _ x m).map (physEmb 𝒜 V E)).symm,
      ((GS.commute_linkEmb_jwAnnihilation ℓ _ y m).map (physEmb 𝒜 V E)).symm⟩⟩

/-- **The transformed fermionic hopping term of a gauge system**: for `D(z) = -1`, every path
`p` from `x` to `y` and every `Ω` in the vacuum of the modes of type II,
`Φ(ψ†_x W(p) ψ_y) Ω = (-1)^k (-i)^N (-1)^r ξ η†_x W(p) η_y Ω`. For a single link this is the
transformed `H_hor`, `H_vert` of the source, and for the horizontal string `mestr`. Source:
arXiv:1805.05347, `Urtrans` (lines 244–255), `etadef` (line 267), lines 280–291 and `mestr`
(lines 303–316). -/
theorem globalConj_fermionHopping (hD : D z = -1) (hJW : ∀ v, (GS.matter v).IsJWString (τ v))
    {x y : V} (p : Λ.Path x y) {Ω : AuxAlgebra 𝒜 V E}
    (hΩ : ∀ ℓ, (GS.eliminationSetup τ z O hτ hz).ffDag ℓ * Ω = Ω) :
    (GS.eliminationSetup τ z O hτ hz).globalConj (physEmb 𝒜 V E (GS.fermionHopping τ p)) * Ω =
      O.pathCoeff p • ((GS.eliminationSetup τ z O hτ hz).pathXi p * GS.etaHopping τ p * Ω) := by
  have hH : physEmb 𝒜 V E (GS.fermionHopping τ p) =
      (fun m ↦ physEmb 𝒜 V E (GS.jwCreation τ x m)) ⬝ᵥ
        ((physEmb 𝒜 V E).mapMatrix (GS.wilsonLine p) *ᵥ
          fun m ↦ physEmb 𝒜 V E (GS.jwAnnihilation τ y m)) := by
    change (physEmb 𝒜 V E : 𝒜 →+* AuxAlgebra 𝒜 V E) _ = _
    rw [fermionHopping, RingHom.map_dotProduct]
    congr 1
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    rfl
  rw [hH, etaHopping, GS.mapMatrix_physEmb_wilsonLine]
  exact (GS.eliminationSetup τ z O hτ hz).globalConj_string_path p
    (GS.eliminationSetup_U τ z hD) (GS.eliminationSetup_Urev τ z hD)
    (GS.eliminationSetup_fermion τ z hJW x y) hΩ

variable {P H : Type*} [Fintype P] [Fintype H]

/-- **The transformed fermionic Kogut–Susskind Hamiltonian.** For a gauge system with
Jordan–Wigner string elements `τ_v`, an element `z` with `z² = 1` and `D(z) = -1`, couplings
`K` whose mass terms commute with `τ`, and every `Ω` in the vacuum of the modes of type II,
`Φ(H) Ω = H̃ Ω` with
`H̃ = Σ_e E_e + Σ_v M_v + Σ_p β_p c_p ξ_p Tr W(p) + Σ_h t_h c_h ξ_h η†_{x_h} W(p_h) η_{y_h}`,
where `c_p`, `c_h` are the coefficients `(-1)^k (-i)^N (-1)^r` of the paths and `ξ_p`, `ξ_h` their
sign factors. The electric and mass terms are unchanged, the matter enters only through the
hard-core bosons `η = c ψ`, and the link variables are dressed by the sign factors.

The source states this for the square lattice in the order `h, v, h', v'`, with the plaquettes
and the hopping terms along single links: `H̃_E = H_E`, `H̃_M` with `η` in place of `ψ`,
`H̃_hor = -iε Σ_h ξ_h η†_x U_h η_y + h.c.` and likewise for `H̃_vert`, and `H̃_B` (`HBtr`).
Here the lattice, the link order and the paths are arbitrary. Source: arXiv:1805.05347,
lines 278–302. -/
theorem globalConj_fermionicHamiltonian (hD : D z = -1)
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (K : GS.KogutSusskind P H)
    (hmass : ∀ v, Commute (τ v) (K.mass v)) {Ω : AuxAlgebra 𝒜 V E}
    (hΩ : ∀ ℓ, (GS.eliminationSetup τ z O hτ hz).ffDag ℓ * Ω = Ω) :
    (GS.eliminationSetup τ z O hτ hz).globalConj
        (physEmb 𝒜 V E (K.fermionicHamiltonian τ)) * Ω =
      (∑ e, physEmb 𝒜 V E (GS.linkEmb e (K.electric e)) +
        (∑ v, physEmb 𝒜 V E (GS.matterEmb v (K.mass v)) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((GS.eliminationSetup τ z O hτ hz).pathXi (K.plaquette p).2 *
                physEmb 𝒜 V E (GS.wilsonLoop (K.plaquette p).2)) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((GS.eliminationSetup τ z O hτ hz).pathXi (K.hop h).2.2 *
                GS.etaHopping τ (K.hop h).2.2)))) * Ω := by
  rw [KogutSusskind.fermionicHamiltonian_eq]
  simp only [map_add, map_sum, map_smul, add_mul, Finset.sum_mul, smul_mul_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦ by rw [GS.globalConj_electric τ z (K.electric_mem e)]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [GS.globalConj_mass τ z (hmass v)]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [GS.globalConj_wilsonLoop τ z hD _ hΩ, smul_smul, mul_assoc]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [GS.globalConj_fermionHopping τ z hD hJW _ hΩ, smul_smul, mul_assoc]

end GaugeSystem

end LGT

end
