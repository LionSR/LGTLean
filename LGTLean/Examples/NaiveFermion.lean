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
With spin-gauge links the same holds in generator form: the Gauss operators
`G_v = Σ_{e out of v} L_{z,e} - Σ_{e into v} L_{z,e} - Q_v` commute with the naive Hamiltonian
(`LGT.NaiveFermion.commute_gaussOp_hamiltonian`).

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
* `LGT.NaiveFermion.gaussOp` — the Gauss operator
  `G_v = Σ_{e out of v} L_{z,e} - Σ_{e into v} L_{z,e} - Q_v` with spin-gauge links.

## Main results

* `LGT.NaiveFermion.commute_gauge_hamiltonian` — **gauge invariance**.
* `LGT.NaiveFermion.commute_gaussOp_hamiltonian` — **the Gauss law with the charge
  `Q = N^C + N^D - 1` commutes with the naive Hamiltonian**.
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
/-- The link operator of the system on the link `e`: the diagonal amplification of `U_e`. -/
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

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- The reversed link operator of the system on the link `e`: the diagonal amplification of
`U_e†`. -/
theorem system_Urev (e : E) :
    (system χ Λ link).Urev e =
      diagonal fun _ ↦ (system χ Λ link).linkEmb e ((link e).Urev () ()) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [GaugeSystem.Urev, system, GaugeSystem.tensor]
  · simp [GaugeSystem.Urev, system, GaugeSystem.tensor, h]

omit [Fintype E] in
/-- The hopping term against a link: `ψ†_{dst e} Γ U_e† ψ_{src e} =
Σ_{ab} Γ_{ab} ψ†_{dst e, a} U_e† ψ_{src e, b}`. -/
theorem diracHopping_backward (Γ : Matrix (Fin 2) (Fin 2) ℂ) (e : E) :
    (system χ Λ link).diracHopping τ Γ
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) =
      ∑ a, ∑ b, Γ a b • ((system χ Λ link).jwCreation τ (Λ.dst e) a *
        ((system χ Λ link).linkEmb e ((link e).Urev () ()) *
          (system χ Λ link).jwAnnihilation τ (Λ.src e) b)) := by
  rw [GaugeSystem.diracHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one, system_Urev]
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
theorem pauli_conjTranspose (k : Fin 3) : (SpinCover.pauli k)ᴴ = SpinCover.pauli k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli]

/-- **The naive Hamiltonian of the source**, with spin-gauge links of spin `ℓ`, the Dirac
matrices `α_k = σ_k` on the links of direction `k ∈ {x, y}` (`dir e = 0` for `x`, `1` for `y`),
the hopping amplitude `iε` and the mass matrix `β M = M σ_z`. Source: arXiv:1503.02312v2,
line 1962. -/
def sourceHamiltonian (ℓ : ℕ) (dir : E → Fin 2) (ε M : ℝ) :
    Module.End ℂ (StateSpace (V := V) (ML := fun _ : E ↦ ℤ →₀ ℂ)) :=
  hamiltonian χ Λ (fun _ ↦ SpinGauge.link χ ℓ) (fun _ ↦ Complex.I * ε)
    (fun e ↦ SpinCover.pauli (dir e).castSucc) (fun _ ↦ (M : ℂ) • SpinCover.pauli 2)

/-- **The Hamiltonian of the source**:
`H_naive = iε Σ_e (ψ†_{src e} σ_k U_e ψ_{dst e} - ψ†_{dst e} σ_k U_e† ψ_{src e}) +
M Σ_v ψ†_v σ_z ψ_v`, the hopping minus its adjoint. Source: arXiv:1503.02312v2, line 1962. -/
theorem sourceHamiltonian_eq (ℓ : ℕ) (dir : E → Fin 2) (ε M : ℝ) :
    sourceHamiltonian χ Λ ℓ dir ε M =
      (Complex.I * ε) • ∑ e,
          ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).diracHopping τ (SpinCover.pauli (dir e).castSucc)
              (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) -
            (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).diracHopping τ
              (SpinCover.pauli (dir e).castSucc)
              (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) +
        (M : ℂ) • ∑ v, (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).matterEmb v
          (massOp χ (SpinCover.pauli 2)) := by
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

/-! ### The Gauss law in generator form

With spin-gauge links the gauge transformations of `U(1)` are generated by the Gauss operators
`G_v = Σ_{e out of v} L_{z,e} - Σ_{e into v} L_{z,e} - Q_v`, `Q_v = N^C_v + N^D_v - 1`. Every term
of the naive Hamiltonian shifts each of them by zero: a hop raises the flux of its link by one and
moves one unit of charge from the target of the link to its source. -/

section GaussLaw

variable (ℓ : ℕ)

/-- **The Gauss operator** of the vertex `v` with spin-gauge links,
`G_v = Σ_{e out of v} L_{z,e} - Σ_{e into v} L_{z,e} - Q_v`. Source: arXiv:1503.02312v2,
lines 1952 and 1959–1962 (the Gauss law of the spin-gauge model with the charge `Q`). -/
def gaussOp (v : V) : Module.End ℂ (StateSpace (V := V) (ML := fun _ : E ↦ ℤ →₀ ℂ)) :=
  ∑ e ∈ Finset.univ.filter (Λ.src · = v),
      (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e SpinGauge.Lz -
    ∑ e ∈ Finset.univ.filter (Λ.dst · = v),
      (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e SpinGauge.Lz -
    (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).matterEmb v chargeOp

/-- The link operator `U` raises `L_z` by one (`[L_z, L₊] = L₊`). -/
theorem isLadder_Lz_U : IsLadder SpinGauge.Lz (1 : ℂ) ((SpinGauge.link χ ℓ).U () ()) := by
  rw [IsLadder, one_smul]
  exact SpinGauge.Lz_mul_U_sub ℓ

/-- The link operator `U†` lowers `L_z` by one (`[L_z, L₋] = -L₋`). -/
theorem isLadder_Lz_Urev : IsLadder SpinGauge.Lz (-1 : ℂ) ((SpinGauge.link χ ℓ).Urev () ()) := by
  rw [IsLadder, neg_one_smul]
  exact SpinGauge.Lz_mul_Urev_sub ℓ

omit [DecidableEq V] [DecidableEq E] in
/-- **The mass term commutes with the charge.** -/
theorem isLadder_chargeOp_massOp (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsLadder chargeOp (0 : ℂ) (massOp χ B) := by
  have h : IsLadder chargeOp ((1 + 0) + -1 : ℂ) (massOp χ B) := by
    unfold massOp
    simp only [dotProduct, vecMul, liftMatrix_apply]
    exact IsLadder.sum _ fun b _ ↦ (IsLadder.sum _ fun a _ ↦ (isLadder_chargeOp_ψdag χ a).mul
      (IsLadder.of_commute (Algebra.commutes _ _).symm)).mul (isLadder_chargeOp_ψ χ b)
  rwa [show ((1 + 0) + -1 : ℂ) = 0 by ring] at h

variable {Λ} in
omit [Fintype E] in
/-- A hop `ψ†_{x,a} K_e ψ_{y,b}` shifts `L_{z,e'}` by the shift `σ` of `K` if `e' = e`, and by
zero otherwise. -/
theorem isLadder_linkEmb_hop {K : Module.End ℂ (ℤ →₀ ℂ)} {σ : ℂ}
    (hK : IsLadder SpinGauge.Lz σ K) (e e' : E) (x y : V) (a b : Fin 2) :
    IsLadder ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e' SpinGauge.Lz)
      (0 + ((if e' = e then σ else 0) + 0))
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwCreation τ x a *
        ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e K *
          (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwAnnihilation τ y b)) := by
  set S := system χ Λ fun _ ↦ SpinGauge.link χ ℓ
  refine (IsLadder.of_commute (S.commute_linkEmb_jwCreation (τ := τ) e' _ x a)).mul
    (IsLadder.mul ?_ (IsLadder.of_commute (S.commute_linkEmb_jwAnnihilation (τ := τ) e' _ y b)))
  split_ifs with h
  · subst h
    exact hK.map _
  · exact IsLadder.of_commute (S.link_commute h _ _)

variable {Λ} in
omit [Fintype E] in
/-- A hop `ψ†_{x,a} K_e ψ_{y,b}` raises the charge at `x` by one and lowers that at `y` by one. -/
theorem isLadder_matterEmb_hop (K : Module.End ℂ (ℤ →₀ ℂ)) (e : E) (w x y : V) (a b : Fin 2) :
    IsLadder ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).matterEmb w chargeOp)
      ((0 + if w = x then (1 : ℂ) else 0) + (0 + (0 + if w = y then -1 else 0)))
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwCreation τ x a *
        ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e K *
          (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwAnnihilation τ y b)) := by
  set S := system χ Λ fun _ ↦ SpinGauge.link χ ℓ
  have hstr : ∀ z, IsLadder (S.matterEmb w chargeOp) (0 : ℂ) (S.jwString τ z) := fun z ↦
    IsLadder.of_commute (S.commute_jwStringOn_matterEmb_of_commute τ
      (commute_parity_chargeOp)).symm
  refine IsLadder.mul (IsLadder.mul (hstr x) ?_) (IsLadder.mul
    (IsLadder.of_commute (S.link_matter_commute e w K chargeOp).symm)
    (IsLadder.mul (hstr y) ?_))
  · split_ifs with h
    · subst h
      exact (isLadder_chargeOp_ψdag χ a).map _
    · exact IsLadder.of_commute (S.matter_commute h _ _)
  · split_ifs with h
    · subst h
      exact (isLadder_chargeOp_ψ χ b).map _
    · exact IsLadder.of_commute (S.matter_commute h _ _)

/-- The shift of the Gauss operator under a hop. -/
theorem isLadder_gaussOp_hop {K : Module.End ℂ (ℤ →₀ ℂ)} {σ : ℂ}
    (hK : IsLadder SpinGauge.Lz σ K) (v : V) (e : E) (x y : V) (a b : Fin 2) :
    IsLadder (gaussOp χ Λ ℓ v)
      ((if Λ.src e = v then σ else 0) - (if Λ.dst e = v then σ else 0) -
        ((if v = x then 1 else 0) - (if v = y then 1 else 0)))
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwCreation τ x a *
        ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e K *
          (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwAnnihilation τ y b)) := by
  have h := ((IsLadder.sum_left (Finset.univ.filter (Λ.src · = v)) fun e' _ ↦
      isLadder_linkEmb_hop (Λ := Λ) χ ℓ hK e e' x y a b).sub_left
    (IsLadder.sum_left (Finset.univ.filter (Λ.dst · = v)) fun e' _ ↦
      isLadder_linkEmb_hop (Λ := Λ) χ ℓ hK e e' x y a b)).sub_left
    (isLadder_matterEmb_hop (Λ := Λ) χ ℓ K e v x y a b)
  unfold gaussOp
  convert h using 1
  simp only [zero_add, add_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs <;> ring

/-- **A hop along a link commutes with every Gauss operator.** -/
theorem isLadder_gaussOp_forward (v : V) (e : E) (a b : Fin 2) :
    IsLadder (gaussOp χ Λ ℓ v) (0 : ℂ)
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwCreation τ (Λ.src e) a *
        ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e ((SpinGauge.link χ ℓ).U () ()) *
          (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwAnnihilation τ (Λ.dst e) b)) := by
  convert isLadder_gaussOp_hop χ Λ ℓ (isLadder_Lz_U χ ℓ) v e (Λ.src e) (Λ.dst e) a b using 1
  simp only [eq_comm (a := v), sub_self]

/-- **A hop against a link commutes with every Gauss operator.** -/
theorem isLadder_gaussOp_backward (v : V) (e : E) (a b : Fin 2) :
    IsLadder (gaussOp χ Λ ℓ v) (0 : ℂ)
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwCreation τ (Λ.dst e) a *
        ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).linkEmb e ((SpinGauge.link χ ℓ).Urev () ()) *
          (system χ Λ fun _ ↦ SpinGauge.link χ ℓ).jwAnnihilation τ (Λ.src e) b)) := by
  convert isLadder_gaussOp_hop χ Λ ℓ (isLadder_Lz_Urev χ ℓ) v e (Λ.dst e) (Λ.src e) a b using 1
  simp only [eq_comm (a := v)]
  split_ifs <;> ring

omit [LinearOrder V] [Fintype V] in
/-- A mass term commutes with every Gauss operator. -/
theorem isLadder_gaussOp_massOp (v w : V) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsLadder (gaussOp χ Λ ℓ v) (0 : ℂ)
      ((system χ Λ fun _ ↦ SpinGauge.link χ ℓ).matterEmb w (massOp χ B)) := by
  set S := system χ Λ fun _ ↦ SpinGauge.link χ ℓ
  have hL : ∀ e : E, IsLadder (S.linkEmb e SpinGauge.Lz) (0 : ℂ) (S.matterEmb w (massOp χ B)) :=
    fun e ↦ IsLadder.of_commute (S.link_matter_commute e w _ _)
  have hM : IsLadder (S.matterEmb v chargeOp) (0 : ℂ) (S.matterEmb w (massOp χ B)) := by
    by_cases h : v = w
    · subst h
      exact (isLadder_chargeOp_massOp χ B).map _
    · exact IsLadder.of_commute (S.matter_commute h _ _)
  have h := ((IsLadder.sum_left (Finset.univ.filter (Λ.src · = v)) fun e _ ↦ hL e).sub_left
    (IsLadder.sum_left (Finset.univ.filter (Λ.dst · = v)) fun e _ ↦ hL e)).sub_left hM
  unfold gaussOp
  simpa using h

/-- **The Gauss law commutes with the naive Hamiltonian**: with spin-gauge links, every Gauss
operator `G_v = Σ_{e out of v} L_{z,e} - Σ_{e into v} L_{z,e} - (N^C_v + N^D_v - 1)` commutes
with the naive Hamiltonian, for every hopping matrix and every mass matrix. Source:
arXiv:1503.02312v2, lines 1952–1966. -/
theorem commute_gaussOp_hamiltonian (t : E → ℂ) (Γ : E → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V → Matrix (Fin 2) (Fin 2) ℂ) (v : V) :
    Commute (gaussOp χ Λ ℓ v) (hamiltonian χ Λ (fun _ ↦ SpinGauge.link χ ℓ) t Γ B) := by
  suffices h : IsLadder (gaussOp χ Λ ℓ v) (0 : ℂ)
      (hamiltonian χ Λ (fun _ ↦ SpinGauge.link χ ℓ) t Γ B) from h.commute
  refine IsLadder.add (IsLadder.sum _ fun e _ ↦ IsLadder.add ?_ ?_)
    (IsLadder.sum _ fun w _ ↦ isLadder_gaussOp_massOp χ Λ ℓ v w (B w))
  · rw [diracHopping_forward]
    exact (IsLadder.sum _ fun a _ ↦ IsLadder.sum _ fun b _ ↦
      (isLadder_gaussOp_forward χ Λ ℓ v e a b).smul _).smul _
  · rw [diracHopping_backward]
    exact (IsLadder.sum _ fun a _ ↦ IsLadder.sum _ fun b _ ↦
      (isLadder_gaussOp_backward χ Λ ℓ v e a b).smul _).smul _

/-- **The Gauss law commutes with the naive Hamiltonian of the source.** -/
theorem commute_gaussOp_sourceHamiltonian (dir : E → Fin 2) (ε M : ℝ) (v : V) :
    Commute (gaussOp χ Λ ℓ v) (sourceHamiltonian χ Λ ℓ dir ε M) :=
  commute_gaussOp_hamiltonian χ Λ ℓ _ _ _ v

end GaussLaw

end NaiveFermion

end LGT
