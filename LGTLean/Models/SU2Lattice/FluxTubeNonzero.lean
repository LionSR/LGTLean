/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorFunctional
import LGTLean.Models.SU2Lattice.FluxTube
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The strong-coupling flux tubes of untruncated `SU(2)` are nonzero

`LGTLean/Models/SU2Lattice/FluxTube.lean` proves the eigenvalue equations of the strong-coupling
states of untruncated `SU(2)`: the state `|Ω_φ⟩` without flux, the flux tube `W(p)_{ij} |Ω_φ⟩`,
the excited loop `Tr W(p) |Ω_φ⟩` and the string `ψ†_x W(p) ψ_y |Ω_φ⟩`. This file shows that
these states are nonzero, so that they are eigenvectors (`Module.End.HasEigenvector`).

A vector is nonzero once one linear functional does not vanish on it. The functionals used are
the product functionals of `LGTLean/Gauge/TensorFunctional.lean`, a functional `g_v` on every
site and `f_e` on every link. On a Wilson line applied to a product state such a functional is
the ordered product along the path of the `2 × 2` matrices `f_e(U_{ab} |0⟩)` and
`f_e(U'_{ab} |0⟩)` (`LGT.GaugeSystem.tensorFunctional_wilsonLine`). For the link functional
`f_X(Ψ) = Ψ_{0,00} + Tr (X Ψ_1)` these matrices are `(1/√2) Xᵀ` and `(1/√2) ε X εᵀ`:

* with `X = 1` on every link, the product is `(1/√2)^{|p|} · 1`, which gives the diagonal entries
  of the flux tube and the loop, whose trace is `2 (1/√2)^{|p|}`;
* with `X = 1` on every link but one link `e₀` of the path, and the matrix of ones on `e₀`, every
  entry of the product is nonzero, which gives the off-diagonal entries of the flux tube of a
  path of positive length.

For the string, the functional at `x` and at `y` reads the singly occupied component of colour
`0` and `1`, and the condition `ψ†_x … ψ_y` with `x` empty and `y` doubly occupied leaves the one
term `a = b = 0` of the sum over colours.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1086–1157: the strong-coupling vacuum,
the excited loop (lines 1131–1132), the flux tube `|R_{0,mm'}⟩ = (Π U)_{mm'} |Ω⟩` (lines
1131–1140) and the string `ψ†_n Π U ψ_{n+R}` of footnote lines 1141–1145. The review does not
state that these states are nonzero; it takes them as the eigenstates of the strong-coupling limit.

The link variable is that of `LGT.SU2Irreps.normCoupling`, as in `FluxTube.lean`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.linkFunctional` — the link functional
  `Ψ ↦ Ψ_{0,00} + Tr (X Ψ_1)`.

## Main results

* `LGT.SU2Lattice.Untruncated.wilsonLine_vacuum_ne_zero`,
  `LGT.SU2Lattice.Untruncated.wilsonLine_vacuum_self_ne_zero` — the flux tube is nonzero.
* `LGT.SU2Lattice.Untruncated.wilsonLoop_vacuum_ne_zero` — the excited loop is nonzero.
* `LGT.SU2Lattice.Untruncated.fermionHopping_vacuum_ne_zero` — the string with fermions is
  nonzero.
* `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_vacuum`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_wilsonLine_vacuum`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_wilsonLoop_vacuum`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_rectanglePlaquette_vacuum`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_strongCoupling_fermionHopping_vacuum` — the
  strong-coupling states are eigenvectors.
-/

open scoped Matrix TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps
open SU2Fermion (siteBasis)

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-! ### One link -/

theorem pairWeight_zero_ne_zero : pairWeight 0 ≠ 0 := by
  intro h
  have h' := pairWeight_mul_self 0
  rw [h, zero_mul] at h'
  norm_num at h'

/-- **One quantum of flux**: the link variable sends the singlet `|0⟩` to the matrix unit
`E_{ab}` of the block of spin `½`, with the weight `1/√2` of the normalized coupling. -/
theorem U_linkVacuum (a b : Fin 2) :
    (normCoupling D hD).U a b linkVacuum =
      DFinsupp.single 1 (pairWeight 0 • Matrix.single a b (1 : ℂ)) := by
  have h := coupling_U_single_zero hD a b
  rw [RepBasis.Coupling.U, RepBasis.blockOp_single_apply,
    ite_eq_left (by simp [coupling])] at h
  refine DFinsupp.ext fun K ↦ ?_
  rw [linkVacuum, LGT.RepBasis.linkVacuum, RepBasis.Coupling.U,
    RepBasis.blockOp_single_apply, normCoupling_nbr]
  rcases K with _ | _ | K
  · simp [normCoupling_φ_zero_zero]
  · rw [ite_eq_left (by simp), normCoupling_φ, normCoupling_ψ, DFinsupp.single_eq_same,
      Matrix.smul_mul, Matrix.smul_mul]
    simp only [weight, zero_add, ite_true]
    exact congrArg (pairWeight 0 • ·) h
  · rw [ite_eq_right (by simp), DFinsupp.single_eq_of_ne (by omega)]

/-- The reverse link variable on the singlet, through `U'_{ab} = Σ_{jl} ε_{bj} ε_{al} U_{jl}`. -/
theorem Urev_linkVacuum (a b : Fin 2) :
    (normCoupling D hD).Urev a b linkVacuum =
      ∑ j, ∑ l, (eps b j * eps a l) •
        DFinsupp.single 1 (pairWeight 0 • Matrix.single j l (1 : ℂ)) := by
  rw [normCoupling_Urev, LinearMap.sum_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, U_linkVacuum]

/-- The functional `Ψ ↦ Ψ_{0,00} + Tr(X Ψ_1)` of a link: the coefficient of the singlet plus
the pairing of the block of spin `½` with a matrix `X`. -/
def linkFunctional (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.Dual ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) where
  toFun Ψ := Ψ 0 0 0 + (X * Ψ 1).trace
  map_add' Ψ Ψ' := by
    simp only [DFinsupp.add_apply, Matrix.add_apply, Matrix.mul_add, Matrix.trace_add]
    ring
  map_smul' z Ψ := by
    simp only [DFinsupp.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul,
      Matrix.trace_smul, RingHom.id_apply]
    ring

theorem linkFunctional_linkVacuum (X : Matrix (Fin 2) (Fin 2) ℂ) :
    linkFunctional X linkVacuum = 1 := by
  simp [linkFunctional, LGT.RepBasis.linkVacuum]

theorem linkFunctional_single_one (X : Matrix (Fin 2) (Fin 2) ℂ) (j l : Fin 2) :
    linkFunctional X (DFinsupp.single 1 (pairWeight 0 • Matrix.single j l (1 : ℂ))) =
      pairWeight 0 * X l j := by
  change (DFinsupp.single 1 (pairWeight 0 • Matrix.single j l (1 : ℂ)) :
      LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) 0 0 0 +
    (X * (DFinsupp.single 1 (pairWeight 0 • Matrix.single j l (1 : ℂ)) :
      LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) 1).trace = _
  rw [DFinsupp.single_eq_of_ne (by decide), DFinsupp.single_eq_same, Matrix.smul_single,
    Matrix.trace_mul_single]
  simp [mul_comm]

theorem linkVacuum_ne_zero : linkVacuum ≠ 0 := by
  intro h
  have h' := congrArg (linkFunctional 1) h
  rw [linkFunctional_linkVacuum, map_zero] at h'
  exact one_ne_zero h'

/-- The value of the link functional on one quantum of flux created by the link variable. -/
theorem of_linkFunctional_U (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun a b ↦ linkFunctional X ((normCoupling D hD).U a b linkVacuum)) =
      pairWeight 0 • Xᵀ := by
  ext a b
  rw [Matrix.of_apply, U_linkVacuum, linkFunctional_single_one, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]

/-- The value of the link functional on one quantum of flux created by the reverse link
variable: `ε X εᵀ`. -/
theorem of_linkFunctional_Urev (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun a b ↦ linkFunctional X ((normCoupling D hD).Urev a b linkVacuum)) =
      pairWeight 0 • (eps * X * epsᵀ) := by
  ext a b
  simp only [Matrix.of_apply, Urev_linkVacuum, map_sum, map_smul, linkFunctional_single_one,
    smul_eq_mul]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    smul_eq_mul]
  ring

theorem eps_mul_one_mul_transpose : eps * 1 * epsᵀ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one,
      eps_apply_one_zero, eps_apply_one_one]

/-- The matrix with every entry `1`. -/
def allOnes : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnes_transpose_apply_ne_zero (a b : Fin 2) : allOnesᵀ a b ≠ 0 := by
  simp [allOnes]

theorem eps_mul_allOnes_mul_transpose_apply_ne_zero (a b : Fin 2) :
    (eps * allOnes * epsᵀ) a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [allOnes, Matrix.mul_apply, Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one,
      eps_apply_one_zero, eps_apply_one_one]

/-! ### The lattice -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- The product functional on a Wilson line applied to the state without flux, with the link
functional `Ψ ↦ Ψ_{0,00} + Tr Ψ_1` on every link: `Π_v g_v(φ_v) · (1/√2)^{|p|} · δ_{ij}`. -/
theorem tensorFunctional_wilsonLine_vacuum (g : V → Module.Dual ℂ SU2Fermion.Site)
    (φ : V → SU2Fermion.Site) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length)
    (i j : Fin 2) :
    tensorFunctional g (fun _ : E ↦ linkFunctional 1)
        ((RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ)) =
      (∏ v, g v (φ v)) * pairWeight 0 ^ p.length * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [vacuum, LGT.RepBasis.vacuum, RepBasis.system,
    GaugeSystem.tensorFunctional_wilsonLine _ _ _ g φ _ p hp,
    Lattice.Path.transport_eq_pow (c := pairWeight 0 • 1) p fun e _ ↦ ?_]
  · simp [linkFunctional_linkVacuum, smul_pow, mul_assoc]
  · simp only [RepBasis.Coupling.gaugeLink, Matrix.of_apply]
    exact ⟨by rw [of_linkFunctional_U, Matrix.transpose_one],
      by rw [of_linkFunctional_Urev, eps_mul_one_mul_transpose]⟩

omit [Fintype V] [Fintype E] in
/-- **The diagonal entries of the flux tube are nonzero**: for a path that follows no link twice
and a matter state with nonzero factors, `W(p)_{ii} |Ω_φ⟩ ≠ 0`. -/
theorem wilsonLine_vacuum_self_ne_zero [Finite V] [Finite E] {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (i : Fin 2) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i i (vacuum φ) ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  choose g hg using fun v ↦ Module.Projective.exists_dual_ne_zero ℂ (hφ v)
  intro h
  have h' := congrArg (tensorFunctional g (fun _ : E ↦ linkFunctional 1)) h
  rw [tensorFunctional_wilsonLine_vacuum D hD Λ g φ p hp, map_zero, Matrix.one_apply_eq,
    mul_one] at h'
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg v)
    (pow_ne_zero _ pairWeight_zero_ne_zero) h'

omit [Fintype V] [Fintype E] in
/-- **The flux tube is nonzero.** For a path of positive length that follows no link twice, in
either direction, and a matter state with nonzero factors, every entry `W(p)_{ij} |Ω_φ⟩` of the
Wilson line applied to the state without flux is nonzero. The product functional that sees it is
`Ψ ↦ Ψ_{0,00} + Tr Ψ_1` on every link but one link `e₀` of the path, and
`Ψ ↦ Ψ_{0,00} + Σ_{ab} (Ψ_1)_{ab}` on `e₀`. Source: arXiv:1503.02312v2, lines 1131–1140, the flux
tube `|R_{0,mm'}⟩ = (Π U)_{mm'} |Ω⟩`. -/
theorem wilsonLine_vacuum_ne_zero [Finite V] [Finite E] {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (hlen : p.length ≠ 0) (i j : Fin 2) {φ : V → SU2Fermion.Site}
    (hφ : ∀ v, φ v ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ) ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  obtain ⟨e₀, he₀⟩ : p.links.Nonempty := Finset.card_ne_zero.mp (hp ▸ hlen)
  choose g hg using fun v ↦ Module.Projective.exists_dual_ne_zero ℂ (hφ v)
  let f : E → Module.Dual ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
    fun e ↦ linkFunctional (if e = e₀ then allOnes else 1)
  intro h
  have h' := congrArg (tensorFunctional g f) h
  rw [vacuum, LGT.RepBasis.vacuum, RepBasis.system,
    GaugeSystem.tensorFunctional_wilsonLine _ _ _ g φ _ p hp,
    map_zero] at h'
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg v)
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ by simp [f, linkFunctional_linkVacuum]))
    (Lattice.Path.transport_apply_ne_zero pairWeight_zero_ne_zero (e₀ := e₀) (fun e he ↦ ?_)
      (fun a b ↦ ?_) (fun a b ↦ ?_) p hp he₀ i j) h'
  · simp only [f, ite_eq_right he, RepBasis.Coupling.gaugeLink, Matrix.of_apply]
    exact ⟨by rw [of_linkFunctional_U, Matrix.transpose_one],
      by rw [of_linkFunctional_Urev, eps_mul_one_mul_transpose]⟩
  · have hU := congrFun (congrFun (of_linkFunctional_U D hD allOnes) a) b
    simp only [f, ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (allOnes_transpose_apply_ne_zero a b)
  · have hU := congrFun (congrFun (of_linkFunctional_Urev D hD allOnes) a) b
    simp only [f, ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (eps_mul_allOnes_mul_transpose_apply_ne_zero a b)

omit [Fintype V] [Fintype E] in
/-- **The excited loop is nonzero.** For a closed path that follows no link twice and a matter
state with nonzero factors, the Wilson loop applied to the state without flux is nonzero.
Source: arXiv:1503.02312v2, lines 1131–1132. -/
theorem wilsonLoop_vacuum_ne_zero [Finite V] [Finite E] {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ) ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  choose g hg using fun v ↦ Module.Projective.exists_dual_ne_zero ℂ (hφ v)
  intro h
  have h' := congrArg (tensorFunctional g (fun _ : E ↦ linkFunctional 1)) h
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    tensorFunctional_wilsonLine_vacuum D hD Λ g φ p hp, Matrix.one_apply_eq, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_zero, nsmul_eq_mul] at h'
  exact mul_ne_zero two_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg v)
    (pow_ne_zero _ pairWeight_zero_ne_zero)) (by exact_mod_cast h')

/-! ### Eigenvectors -/

omit [Fintype V] in
/-- **The strong-coupling vacuum is an eigenvector of `H_E`** with eigenvalue `0`, for a matter
state with nonzero factors. Source: arXiv:1503.02312v2, lines 1095–1104. -/
theorem hasEigenvector_electric_vacuum [Finite V] (g2 : ℂ) {φ : V → SU2Fermion.Site}
    (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
      (fun _ ↦ LGT.RepBasis.electric (casimir g2))) 0 (vacuum φ) := by
  have := Fintype.ofFinite V
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by
      rw [zero_smul]
      exact LGT.RepBasis.electric_vacuum (normCoupling D hD) Λ (fun _ ↦ FermionFock.matter D)
        (casimir_zero g2) φ),
    tprod_tmul_tprod_ne_zero hφ fun _ ↦ linkVacuum_ne_zero⟩

omit [Fintype V] in
/-- **The flux tube is an eigenvector of `H_E`.** For a path that follows no link twice, in
either direction, and a matter state with nonzero factors, every entry `W(p)_{ij} |Ω_φ⟩` with
`i = j` or `p` nonempty is a nonzero eigenvector of the electric term with eigenvalue
`(g²/2) · (3/4) · |p|`. Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem hasEigenvector_electric_wilsonLine_vacuum [Finite V] (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) {i j : Fin 2} (hij : i = j ∨ p.length ≠ 0)
    {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * p.length)
      ((RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j (vacuum φ)) := by
  have := Fintype.ofFinite V
  refine ⟨Module.End.mem_eigenspace_iff.mpr (electric_wilsonLine_vacuum D hD Λ g2 p hp i j φ),
    ?_⟩
  rcases hij with rfl | hlen
  · exact wilsonLine_vacuum_self_ne_zero D hD Λ p hp i hφ
  · exact wilsonLine_vacuum_ne_zero D hD Λ p hp hlen i j hφ

omit [Fintype V] in
/-- **The excited loop is an eigenvector of `H_E`.** For a closed path that follows no link
twice and a matter state with nonzero factors, the Wilson loop applied to the state without flux
is a nonzero eigenvector of the electric term with eigenvalue `(g²/2) · (3/4) · |p|`. Source:
arXiv:1503.02312v2, lines 1131–1132. -/
theorem hasEigenvector_electric_wilsonLoop_vacuum [Finite V] (g2 : ℂ) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * p.length)
      ((RepBasis.system D (normCoupling D hD) Λ).wilsonLoop p (vacuum φ)) := by
  have := Fintype.ofFinite V
  exact ⟨Module.End.mem_eigenspace_iff.mpr (electric_wilsonLoop_vacuum D hD Λ g2 p hp φ),
    wilsonLoop_vacuum_ne_zero D hD Λ p hp hφ⟩

/-- **The excited plaquette is an eigenvector of `H_E`.** On the square lattice of a rectangle,
for a matter state with nonzero factors, the Wilson loop of a plaquette applied to the state
without flux is a nonzero eigenvector of the electric term with eigenvalue
`4 · (g²/2) · (3/4)`. Source: arXiv:1503.02312v2, lines 1131–1132. -/
theorem hasEigenvector_electric_rectanglePlaquette_vacuum (g2 : ℂ) {m n : ℕ}
    (q : Fin m × Fin n) {φ : Fin (m + 1) × Fin (n + 1) → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0) :
    Module.End.HasEigenvector
      ((RepBasis.system D (normCoupling D hD) (squareRectangle m n)).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))) (4 * (g2 / 2 * (3 / 4)))
      ((RepBasis.system D (normCoupling D hD) (squareRectangle m n)).wilsonLoop
        (rectanglePlaquette q) (vacuum φ)) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (electric_rectanglePlaquette_vacuum D hD g2 q φ),
    wilsonLoop_vacuum_ne_zero D hD _ _ (card_links_rectanglePlaquette q) hφ⟩

/-! ### The string with fermions -/

/-- The coefficient of the singly occupied state `ψ†_a |0⟩` of a two-colour site. -/
def singleCoord (a : Fin 2) : Module.Dual ℂ SU2Fermion.Site :=
  siteBasis.coord (.inr (.inl a))

theorem singleCoord_cdag (a b : Fin 2) (p : SU2Fermion.Site) :
    singleCoord a (FermionFock.cdag b p) = if a = b then siteBasis.repr p (.inl ()) else 0 := by
  have h : (singleCoord a).comp (FermionFock.cdag b) =
      if a = b then siteBasis.coord (.inl ()) else 0 := by
    refine siteBasis.ext fun x ↦ ?_
    rcases x with _ | x | _ <;> split_ifs with hab <;>
      simp [singleCoord, hab]
  have h' := LinearMap.congr_fun h p
  rw [LinearMap.comp_apply] at h'
  rw [h']
  split_ifs <;> rfl

theorem singleCoord_c (a b : Fin 2) (p : SU2Fermion.Site) :
    singleCoord a (FermionFock.c b p) = SU2Half.ε b a * siteBasis.repr p (.inr (.inr ())) := by
  have h : (singleCoord a).comp (FermionFock.c b) =
      SU2Half.ε b a • siteBasis.coord (.inr (.inr ())) := by
    refine siteBasis.ext fun x ↦ ?_
    rcases x with _ | x | _
    · simp [singleCoord]
    · simp only [LinearMap.comp_apply, SU2Fermion.c_siteBasis_single]
      split_ifs <;> simp [singleCoord]
    · fin_cases a <;> simp [singleCoord]
  exact LinearMap.congr_fun h p

variable [LinearOrder V]

omit [Fintype E] in
/-- The global annihilation operator on the state without flux, when every matter factor is
even: it annihilates at `y` and leaves the other factors, the Jordan–Wigner string acting
trivially on even factors. -/
theorem jwAnnihilation_vacuum {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, FermionFock.parity (φ v) = φ v) (y : V) (b : Fin 2) :
    (RepBasis.system D (normCoupling D hD) Λ).jwAnnihilation τ y b (vacuum φ) =
      vacuum (Function.update φ y (FermionFock.c b (φ y))) := by
  rw [GaugeSystem.jwAnnihilation, mul_apply_eq_comp, GaugeSystem.annihilation,
    Function.comp_apply, vacuum, vacuum, LGT.RepBasis.vacuum, LGT.RepBasis.vacuum,
    RepBasis.system, GaugeSystem.tensor_matterEmb_tprod,
    GaugeSystem.jwString, GaugeSystem.jwStringOn]
  erw [GaugeSystem.tensor_noncommProd_matterEmb_tprod]
  congr 2
  funext v
  by_cases hv : v < y
  · have hne : v ≠ y := ne_of_lt hv
    simp only [Finset.mem_filter, Finset.mem_univ, hv, and_self, ite_true,
      Function.update_of_ne hne]
    exact hpar v
  · simp [hv]
    rfl

/-- The global creation operator moves into the product functional: the functional of every
vertex before `x` is composed with the parity, and that of `x` with `ψ†_a`. -/
theorem tensorFunctional_jwCreation (g : V → Module.Dual ℂ SU2Fermion.Site)
    (f : E → Module.Dual ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (x : V) (a : Fin 2)
    (z : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    tensorFunctional g f ((RepBasis.system D (normCoupling D hD) Λ).jwCreation τ x a z) =
      tensorFunctional (Function.update (fun v ↦ if v < x then (g v).comp FermionFock.parity
        else g v) x ((g x).comp (FermionFock.cdag a))) f z := by
  rw [GaugeSystem.jwCreation, mul_apply_eq_comp, GaugeSystem.creation, Function.comp_apply,
    GaugeSystem.jwString, RepBasis.system, GaugeSystem.tensorFunctional_jwStringOn,
    GaugeSystem.tensorFunctional_matterEmb]
  congr 2
  funext v
  by_cases hv : v = x
  · subst hv
    simp
    rfl
  · simp [Function.update_of_ne hv]

omit [Fintype E] in
/-- **The string with fermions is nonzero.** Let every matter factor `φ_v` be nonzero and even
(no singly occupied component, as for the empty and doubly occupied sites of the Dirac sea), with
a nonzero empty component at `x` and a nonzero doubly occupied component at `y ≠ x`. For a path
from `x` to `y` that follows no link twice, the gauge-invariant string `ψ†_x W(p) ψ_y |Ω_φ⟩` is
nonzero. Source: arXiv:1503.02312v2, footnote lines 1141–1145; for the Dirac sea, lines
973–978. -/
theorem fermionHopping_vacuum_ne_zero [Finite E] {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (hxy : x ≠ y) {φ : V → SU2Fermion.Site} (hφ : ∀ v, φ v ≠ 0)
    (hpar : ∀ v, FermionFock.parity (φ v) = φ v) (hx : siteBasis.repr (φ x) (.inl ()) ≠ 0)
    (hy : siteBasis.repr (φ y) (.inr (.inr ())) ≠ 0) :
    (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) ≠ 0 := by
  have := Fintype.ofFinite E
  choose g₀ hg₀ using fun v ↦ Module.Projective.exists_dual_ne_zero ℂ (hφ v)
  let g : V → Module.Dual ℂ SU2Fermion.Site := fun v ↦
    if v = x then singleCoord 0 else if v = y then singleCoord 1 else g₀ v
  intro h
  have h' := congrArg (tensorFunctional g (fun _ : E ↦ linkFunctional 1)) h
  simp only [GaugeSystem.fermionHopping, dotProduct, Matrix.mulVec, LinearMap.sum_apply,
    mul_apply_eq_comp, map_sum, map_zero, tensorFunctional_jwCreation,
    jwAnnihilation_vacuum D hD Λ hpar, tensorFunctional_wilsonLine_vacuum D hD Λ _ _ p hp,
    Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h'
  rw [Fin.sum_univ_two, Fintype.prod_eq_mul_prod_compl x, Fintype.prod_eq_mul_prod_compl x]
    at h'
  simp only [Function.update_self, Function.update_of_ne hxy, LinearMap.comp_apply, g,
    ite_true, singleCoord_cdag, show (0 : Fin 2) ≠ 1 by decide, ite_false, zero_mul,
    mul_one, add_zero] at h'
  refine mul_ne_zero (mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_))
    (pow_ne_zero _ pairWeight_zero_ne_zero) h'
  have hvx : v ≠ x := by simpa using hv
  rw [Function.update_of_ne hvx]
  by_cases hvy : v = y
  · subst hvy
    simp only [Function.update_self, ite_eq_right hvx, ite_true]
    have hc : FermionFock.parity (FermionFock.c 0 (φ v)) = -FermionFock.c 0 (φ v) := by
      rw [← neg_eq_iff_eq_neg, ← FermionFock.c_parity, hpar]
    split_ifs <;> simp [singleCoord_c, SU2Half.ε, hy, hc]
  · rw [Function.update_of_ne hvy]
    simp only [ite_eq_right hvx, ite_eq_right hvy]
    split_ifs
    · rw [LinearMap.comp_apply, hpar]
      exact hg₀ v
    · exact hg₀ v

/-- **The string with fermions is an eigenvector** of the mass and electric terms. Let every
matter factor be a nonzero even eigenvector of the fermion number, `n φ_v = k_v φ_v`, empty at
`x` and doubly occupied at `y ≠ x`, as in the Dirac sea. For a path from `x` to `y` that follows
distinct links forwards, `ψ†_x W(p) ψ_y |Ω_φ⟩` is a nonzero eigenvector of `Σ_v m_v n_v + H_E`
with eigenvalue `Σ_v m_v k_v + (m_x - m_y) + (g²/2) · (3/4) · |p|`. Source: arXiv:1503.02312v2,
footnote lines 1141–1145, lines 1150–1157 and 973–978. -/
theorem hasEigenvector_strongCoupling_fermionHopping_vacuum (g2 : ℂ) (m : V → ℂ) {x y : V}
    (p : Λ.Path x y) (hp : p.IsForwardSimple) (hxy : x ≠ y) {φ : V → SU2Fermion.Site}
    {k : V → ℂ} (hk : ∀ v, siteNumber (φ v) = k v • φ v) (hφ : ∀ v, φ v ≠ 0)
    (hpar : ∀ v, FermionFock.parity (φ v) = φ v) (hx : siteBasis.repr (φ x) (.inl ()) ≠ 0)
    (hy : siteBasis.repr (φ y) (.inr (.inr ())) ≠ 0) :
    Module.End.HasEigenvector
      ((∑ v, m v • (RepBasis.system D (normCoupling D hD) Λ).matterEmb v siteNumber) +
        (RepBasis.system D (normCoupling D hD) Λ).electric
          (fun _ ↦ LGT.RepBasis.electric (casimir g2)))
      ((∑ v, m v * k v) + (m x - m y) + g2 / 2 * (3 / 4) * p.length)
      ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) :=
  ⟨Module.End.mem_eigenspace_iff.mpr
      (strongCoupling_fermionHopping_vacuum D hD Λ g2 m p hp hk),
    fermionHopping_vacuum_ne_zero D hD Λ p hp.card_links hxy hφ hpar hx hy⟩

end Untruncated

end SU2Lattice

end LGT

end
