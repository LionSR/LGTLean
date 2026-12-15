/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpinGauge
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.NaiveFermion
import LGTLean.Realization.SpinSU2Fermion

/-!
# Example: naive fermions coupled to an abelian gauge field

On an arbitrary finite lattice every vertex carries the naive fermion site of
`LGT.NaiveFermion.matter`, two species `ψ = (c, d)` with the charge `Q = N^C + N^D - 1`, and
every link an abelian gauge link of the character `χ` (for instance the spin-gauge link
`LGT.SpinGauge.link` of the source), acting on the two species by the identity matrix
(`LGT.AbelianFlux.diagonalLink`). The fermions are made global by Jordan–Wigner strings of the
site parities `(-1)^{N^C + N^D}` for an order of the vertices.

The naive Hamiltonian has on every link `e` a hopping term `t_e ψ†_{src e} Γ_e U_e ψ_{dst e}`
together with its adjoint `t̄_e ψ†_{dst e} Γ_e† U_e† ψ_{src e}`, where `Γ_e` is any matrix on the
spinor index, and on every vertex a mass term `ψ† B_v ψ`. For the source, `Γ_e = σ_k` on the
links in direction `k`, `t_e = iε` and `B_v = M σ_z`
(`LGT.NaiveFermion.sourceHamiltonian_eq`):
`H_naive = iε Σ_{n,k} (ψ†_n σ_k U_{n,k} ψ_{n+k} - H.c.) + M Σ_n ψ†_n σ_z ψ_n`.

**The naive Hamiltonian is gauge invariant** (`LGT.NaiveFermion.commute_gauge_hamiltonian`): it
commutes with every gauge transformation, which acts at the vertex `v` by `χ(g_v)^{Q_v}` on the
fermions, `Q = N^C + N^D - 1` (`LGT.NaiveFermion.matter_charge`), and by the translations of the
links at `v`. So does its sum with any pure-gauge Kogut–Susskind Hamiltonian on the same system,
such as the spin-gauge Hamiltonian `eq:HSG` (`LGT.NaiveFermion.commute_gauge_add_hamiltonian`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, `progrep.tex`, lines 1937–1966 (naive
fermions in `2 + 1` dimensions, `H_naive` at line 1962), with the spin-gauge link of lines
1867–1883.

**Local fix (mass term summed over vertices):** the mass term of line 1962 is printed as
`M Σ_{n,k} ψ†_n σ_z ψ_n`; the sum over the direction `k` only multiplies `M` by the dimension.
The library sums over the vertices, the reading of the naive Dirac Hamiltonian, and the printed
form is the case `B_v = 2 M σ_z`. Documented in `docs/paper-gaps/zcr16_naive_mass_sum.tex`.

## Main definitions

* `LGT.NaiveFermion.system` — the gauge system.
* `LGT.NaiveFermion.massOp` — the mass term `ψ† B ψ` of a site.
* `LGT.NaiveFermion.hamiltonian` — the naive Hamiltonian on an arbitrary lattice.
* `LGT.NaiveFermion.sourceHamiltonian` — `H_naive` of the source with spin-gauge links.

## Main results

* `LGT.NaiveFermion.commute_gauge_hamiltonian` — **gauge invariance**.
* `LGT.NaiveFermion.diracHopping_forward` — the hopping term along a link,
  `Σ_{ab} Γ_{ab} ψ†_{src e, a} U_e ψ_{dst e, b}`.
* `LGT.NaiveFermion.sourceHamiltonian_eq` — the Hamiltonian of the source, and
  `LGT.NaiveFermion.commute_gauge_sourceHamiltonian` — its gauge invariance.
-/

open scoped TensorProduct
open Matrix

noncomputable section

namespace LGT

namespace NaiveFermion

open AbelianFlux FermionFock

variable {G : Type*} [Group G] (χ : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  (link : ∀ e, GaugeLink (charRep χ) (Module.End ℂ (ML e)))

/-- The state space: two fermion species at every vertex and the link space `ML e` at every
link. -/
abbrev StateSpace : Type _ :=
  (⨂[ℂ] _ : V, (Finset (Fin 2) →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] e, ML e)

/-- **The gauge system of naive fermions**: the naive fermion site at every vertex and the link
`link e`, acting as the identity on the two species, at every link. -/
def system : GaugeSystem Λ (scalarRep χ (Fin 2)) (fun e ↦ Module.End ℂ (ML e))
    (fun _ : V ↦ Module.End ℂ (Finset (Fin 2) →₀ ℂ))
    (Module.End ℂ (StateSpace (V := V) (ML := ML))) :=
  GaugeSystem.tensor (MM := fun _ ↦ Finset (Fin 2) →₀ ℂ) Λ (fun e ↦ diagonalLink (Fin 2) (link e))
    (fun _ ↦ matter χ)

/-- The string elements: the parity `(-1)^{N^C + N^D}` of every site. -/
abbrev τ : V → Module.End ℂ (Finset (Fin 2) →₀ ℂ) :=
  fun _ ↦ diagEnd fun s ↦ (-1 : ℂ) ^ s.card

/-- **The mass term** `ψ† B ψ = Σ_{ab} ψ†_a B_{ab} ψ_b` of a site, for a matrix `B` on the spinor
index; for the source `B = M σ_z`. -/
def massOp (B : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (Finset (Fin 2) →₀ ℂ) :=
  ((matter χ).ψdag ᵥ* liftMatrix _ B) ⬝ᵥ (matter χ).ψ

theorem massOp_mem_invariants (B : Matrix (Fin 2) (Fin 2) ℂ) :
    massOp χ B ∈ (matter χ).invariants :=
  (matter χ).vecMul_liftMatrix_dotProduct_ψ_mem_invariants (commute_scalarRep χ (Fin 2) B)

variable [LinearOrder V] [Fintype V] [Fintype E]

/-- **The naive Hamiltonian** on the lattice `Λ`: on every link `e` the hopping term
`t_e ψ†_{src e} Γ_e U_e ψ_{dst e}` and its adjoint `t̄_e ψ†_{dst e} Γ_e† U_e† ψ_{src e}`, and on
every vertex the mass term `ψ† B_v ψ`. Source: arXiv:1503.02312v2, line 1962. -/
def hamiltonian (t : E → ℂ) (Γ : E → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V → Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (StateSpace (V := V) (ML := ML)) :=
  ∑ e, (t e • (system χ Λ link).diracHopping τ (Γ e)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
      star (t e) • (system χ Λ link).diracHopping τ (Γ e)ᴴ
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) +
    ∑ v, (system χ Λ link).matterEmb v (massOp χ (B v))

/-- **Gauge invariance of the naive Hamiltonian**: it commutes with every gauge transformation,
which acts on the fermions of the vertex `v` by `χ(g_v)^{Q_v}`, `Q = N^C + N^D - 1`, on every
lattice, for every order of the vertices, every hopping matrix and every mass matrix.
Source: arXiv:1503.02312v2, lines 1952–1966. -/
theorem commute_gauge_hamiltonian (t : E → ℂ) (Γ : E → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V → Matrix (Fin 2) (Fin 2) ℂ) (g : V → G) :
    Commute ((system χ Λ link).gauge g : Module.End ℂ (StateSpace (V := V) (ML := ML)))
      (hamiltonian χ Λ link t Γ B) := by
  have hτ : ∀ v, τ v ∈ ((system χ Λ link).matter v).invariants := fun _ ↦
    parity_mem_invariants χ
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ?_
  simp only [hamiltonian, map_add, map_sum, map_smul,
    (system χ Λ link).conj_gauge_diracHopping hτ (commute_scalarRep χ (Fin 2) _),
    (system χ Λ link).conj_gauge_matterEmb_of_mem_invariants g _ (massOp_mem_invariants χ _)]

/-- **The naive Hamiltonian together with a pure-gauge part is gauge invariant**: for every
Kogut–Susskind Hamiltonian on the same system, such as the spin-gauge Hamiltonian `eq:HSG` of
electric terms `L_z²` and plaquette terms, its sum with the naive Hamiltonian commutes with every
gauge transformation. Source: arXiv:1503.02312v2, lines 1959–1962. -/
theorem commute_gauge_add_hamiltonian {P H : Type*} [Fintype P] [Fintype H]
    (K : (system χ Λ link).KogutSusskind P H) (t : E → ℂ) (Γ : E → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V → Matrix (Fin 2) (Fin 2) ℂ) (g : V → G) :
    Commute ((system χ Λ link).gauge g : Module.End ℂ (StateSpace (V := V) (ML := ML)))
      (K.interaction.hamiltonian + hamiltonian χ Λ link t Γ B) :=
  (K.commute_gauge_hamiltonian g).add_right (commute_gauge_hamiltonian χ Λ link t Γ B g)

omit [LinearOrder V] [Fintype V] [Fintype E] in
theorem system_U (e : E) :
    (system χ Λ link).U e = diagonal fun _ ↦ (system χ Λ link).linkEmb e ((link e).U () ()) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [GaugeSystem.U, system, GaugeSystem.tensor]
  · simp [GaugeSystem.U, system, GaugeSystem.tensor, h]

omit [Fintype E] in
/-- **The hopping term along a link**: `ψ†_{src e} Γ U_e ψ_{dst e} =
Σ_{ab} Γ_{ab} ψ†_{src e, a} U_e ψ_{dst e, b}`, with `U_e` the abelian link variable. -/
theorem diracHopping_forward (Γ : Matrix (Fin 2) (Fin 2) ℂ) (e : E) :
    (system χ Λ link).diracHopping τ Γ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) =
      ∑ a, ∑ b, Γ a b • ((system χ Λ link).jwCreation τ (Λ.src e) a *
        ((system χ Λ link).linkEmb e ((link e).U () ()) *
          (system χ Λ link).jwAnnihilation τ (Λ.dst e) b)) := by
  rw [GaugeSystem.diracHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one, system_U]
  simp only [dotProduct, vecMul, mulVec_diagonal, liftMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Algebra.smul_def, ← Algebra.commutes, mul_assoc]

omit [DecidableEq V] [DecidableEq E] in
/-- The mass term is linear in the mass matrix. -/
theorem massOp_smul (m : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : massOp χ (m • B) = m • massOp χ B := by
  simp only [massOp, dotProduct, vecMul, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [liftMatrix_apply, liftMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    Algebra.smul_def, ← mul_assoc ((matter χ).ψdag a), ← Algebra.commutes m]
  simp only [mul_assoc]

/-- The Pauli matrices are Hermitian. -/
theorem pauli_conjTranspose (k : Fin 3) : (SpinSite.pauli k)ᴴ = SpinSite.pauli k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [SpinSite.pauli]

/-- **The naive Hamiltonian of the source**, with spin-gauge links of spin `ℓ`, the Dirac
matrices `α_k = σ_k` on the links of direction `k ∈ {x, y}` (`dir e = 0` for `x`, `1` for `y`),
the hopping amplitude `iε` and the mass matrix `β M = M σ_z`. Source: arXiv:1503.02312v2,
line 1962. -/
def sourceHamiltonian (ℓ : ℕ) (dir : E → Fin 2) (ε M : ℝ) :
    Module.End ℂ (StateSpace (V := V) (ML := fun _ : E ↦ ℤ →₀ ℂ)) :=
  hamiltonian χ Λ (fun _ ↦ SpinGauge.link χ ℓ) (fun _ ↦ Complex.I * ε)
    (fun e ↦ SpinSite.pauli (dir e).castSucc) (fun _ ↦ (M : ℂ) • SpinSite.pauli 2)

/-- **The Hamiltonian of the source**:
`H_naive = iε Σ_e (ψ†_{src e} σ_k U_e ψ_{dst e} - ψ†_{dst e} σ_k U_e† ψ_{src e}) +
M Σ_v ψ†_v σ_z ψ_v`, the hopping minus its adjoint. Source: arXiv:1503.02312v2, line 1962. -/
theorem sourceHamiltonian_eq (ℓ : ℕ) (dir : E → Fin 2) (ε M : ℝ) :
    sourceHamiltonian χ Λ ℓ dir ε M =
      (Complex.I * ε) • ∑ e,
          ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).diracHopping τ (SpinSite.pauli (dir e).castSucc)
              (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) -
            (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).diracHopping τ
              (SpinSite.pauli (dir e).castSucc)
              (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) +
        (M : ℂ) • ∑ v, (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).matterEmb v
          (massOp χ (SpinSite.pauli 2)) := by
  have hs : star (Complex.I * (ε : ℂ)) = -(Complex.I * ε) := by simp
  simp only [sourceHamiltonian, hamiltonian, pauli_conjTranspose, hs, massOp_smul, map_smul,
    Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ ?_) rfl
  module

/-- **Gauge invariance of the naive Hamiltonian of the source.** -/
theorem commute_gauge_sourceHamiltonian (ℓ : ℕ) (dir : E → Fin 2) (ε M : ℝ) (g : V → G) :
    Commute ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).gauge g :
        Module.End ℂ (StateSpace (V := V) (ML := fun _ : E ↦ ℤ →₀ ℂ)))
      (sourceHamiltonian χ Λ ℓ dir ε M) :=
  commute_gauge_hamiltonian χ Λ _ _ _ _ g

end NaiveFermion

end LGT
