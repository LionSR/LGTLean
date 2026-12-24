/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Algebra.SpinCover.Basic

/-!
# Decoupling two spins from a system with rotation symmetry

Let `U` be an action of `SU(2)` on a system that contains two spins `1/2`, with Pauli matrices
`σ₁` and `σ₂`, and let `H` commute with `U`. The rotations by the angle `π` about the axes `z` and
`y` are symmetries of `H`; up to phases they are `P₁ = σ₁^z σ₂^z P_z` and `σ₁^y σ₂^y P_x P_z`,
where `P_a` rotates everything but the two spins. The transformations

`V₁ = (1 - i σ₁^y σ₂^z P_z)/√2`, `V₂ = (1 - i σ₂^y P_x)/√2`

turn these symmetries into `σ₁^x` and `-σ₂^z`. In the new frame `σ₁^x` and `σ₂^z` are conserved,
and the two spins are decoupled from the rest.

Nothing is assumed about the system besides the action of `SU(2)`; in particular the spins need not
be static. The operators `P_a` contain a square root `N` of the rotation `U(-1)` by the angle `2π`.
For fermions of spin `1/2` it is `i^𝒩`, with `𝒩` the number of fermions, and `P_a` is the operator
`exp(i (π/2) Σ_n φ†_n (σ^a + 1) φ_n)` of the source.

The conservation of `σ₂^z` and the final form of the Hamiltonian hold on the states with
`U(-1) = 1`, for fermions those with `𝒩` even, as the source states for `P₂`. For odd `𝒩` the
operators `P_x` and `P_z` anticommute. States without total charge have `U(-1) = 1`.

Source: arXiv:1805.05190v2, Section "Decoupling the static charges", lines 347–444.

## Main definitions

* `LGT.TwoSpins` — two spins `1/2` in a system with an action of `SU(2)`.
* `LGT.TwoSpins.parity` — the operators `P_a`.
* `LGT.TwoSpins.V₁`, `LGT.TwoSpins.V₂`, `LGT.TwoSpins.decoupling` — the transformations `V₁`, `V₂`
  and `V₂ V₁`.

## Main results

* `LGT.TwoSpins.conj_V₁_parity`, `LGT.TwoSpins.conj_V₂_parity` — `V₁ P₁ V₁⁻¹ = σ₁^x` and
  `V₂ P₂ V₂⁻¹ = -σ₂^z`.
* `LGT.TwoSpins.commute_decoupling_σ₁`, `LGT.TwoSpins.decoupling_mul_σ₂` — `σ₁^x` and `σ₂^z` are
  conserved in the new frame.
* `LGT.TwoSpins.conj_decoupling_hamiltonian` — the Hamiltonian in the new frame is
  `LGT.TwoSpins.decoupledForm`.
-/

open Matrix Complex SpinCover

noncomputable section

namespace LGT

/-! ### The transformation `(1 + J)/√2` -/

section HalfTurn

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem inv_sqrt_two_mul_self : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- The transformation `(1 + J)/√2 = exp((π/4) J)` for `J² = -1`, with the inverse `(1 - J)/√2`. -/
def halfTurn (J : A) (hJ : J * J = -1) : Aˣ where
  val := ((Real.sqrt 2 : ℂ))⁻¹ • (1 + J)
  inv := ((Real.sqrt 2 : ℂ))⁻¹ • (1 - J)
  val_inv := by
    rw [smul_mul_smul_comm, inv_sqrt_two_mul_self,
      show (1 + J) * (1 - J) = (2 : ℂ) • (1 : A) by
        rw [two_smul]; linear_combination (norm := noncomm_ring) -hJ, smul_smul]
    norm_num
  inv_val := by
    rw [smul_mul_smul_comm, inv_sqrt_two_mul_self,
      show (1 - J) * (1 + J) = (2 : ℂ) • (1 : A) by
        rw [two_smul]; linear_combination (norm := noncomm_ring) -hJ, smul_smul]
    norm_num

variable {J : A} (hJ : J * J = -1) {B e : A}

theorem commute_halfTurn (h : Commute J B) : Commute (halfTurn J hJ : A) B :=
  ((Commute.one_left B).add_left h).smul_left _

/-- The transformation `(1 + J)/√2` fixes, on the range of `e`, an operator that commutes there
with `J`. -/
theorem conj_halfTurn_mul_of_commute (hJe : Commute J e) (hBe : Commute e B)
    (h : SemiconjBy (J * e) B B) : conjAlgEquiv ℂ (halfTurn J hJ) B * e = B * e := by
  have h1 : (halfTurn J hJ : A) * B * e = B * e * halfTurn J hJ := by
    have h2 : J * B * e = B * e * J :=
      calc J * B * e = J * e * B := by rw [mul_assoc, ← hBe.eq, ← mul_assoc]
        _ = B * (J * e) := h.eq
        _ = B * e * J := by rw [hJe.eq, mul_assoc]
    change (_ • (1 + J)) * B * e = B * e * (_ • (1 + J))
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, add_mul, add_mul, mul_add, h2, one_mul,
      mul_one]
  rw [conjAlgEquiv_apply, mul_assoc, (commute_halfTurn hJ hJe).units_inv_left.eq, ← mul_assoc, h1,
    Units.mul_inv_cancel_right]

/-- The transformation `(1 + J)/√2` sends an operator `B` that anticommutes with `J` on the range of
`e` to `J B`. -/
theorem conj_halfTurn_mul_of_anticommute (hJe : Commute J e) (hBe : Commute e B)
    (h : SemiconjBy (J * e) B (-B)) :
    conjAlgEquiv ℂ (halfTurn J hJ) B * e = J * B * e := by
  have h1 : (halfTurn J hJ : A) * B * e = J * B * e * halfTurn J hJ := by
    have h2 : J * B * e = -(B * e * J) :=
      calc J * B * e = J * e * B := by rw [mul_assoc, ← hBe.eq, ← mul_assoc]
        _ = -B * (J * e) := h.eq
        _ = -(B * e * J) := by rw [hJe.eq, neg_mul, mul_assoc]
    have h3 : J * B * e * J = B * e := by
      rw [mul_assoc J, mul_assoc J, ← neg_eq_iff_eq_neg.2 h2, mul_neg, ← mul_assoc, ← mul_assoc,
        hJ, neg_one_mul, neg_mul, neg_neg]
    change (_ • (1 + J)) * B * e = J * B * e * (_ • (1 + J))
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, add_mul, add_mul, mul_add, h3, one_mul,
      mul_one, add_comm]
  rw [conjAlgEquiv_apply, mul_assoc, (commute_halfTurn hJ hJe).units_inv_left.eq, ← mul_assoc, h1,
    Units.mul_inv_cancel_right]

/-- The transformation `(1 + J)/√2` fixes an operator commuting with `J`. -/
theorem conj_halfTurn_of_commute (h : SemiconjBy J B B) :
    conjAlgEquiv ℂ (halfTurn J hJ) B = B := by
  simpa using conj_halfTurn_mul_of_commute hJ (Commute.one_right J) (Commute.one_left B)
    (by simpa using h)

/-- The transformation `(1 + J)/√2` sends an operator `B` anticommuting with `J` to `J B`. -/
theorem conj_halfTurn_of_anticommute (h : SemiconjBy J B (-B)) :
    conjAlgEquiv ℂ (halfTurn J hJ) B = J * B := by
  simpa using conj_halfTurn_mul_of_anticommute hJ (Commute.one_right J) (Commute.one_left B)
    (by simpa using h)

end HalfTurn

/-! ### Two spins -/

/-- The rotation `i σ^a` by the angle `π`. -/
def turn (a : Fin 3) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨I • pauli a, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        simp [pauli, star_eq_conjTranspose, Matrix.mul_apply]
    · fin_cases a <;> simp [pauli, det_fin_two]⟩

theorem coe_turn (a : Fin 3) : (turn a : Matrix (Fin 2) (Fin 2) ℂ) = I • pauli a :=
  rfl

theorem pauli_mul_self (a : Fin 3) : pauli a * pauli a = 1 := by
  rw [pauli_mul_eq]
  fin_cases a <;> rfl

theorem pauli_anticommute {a b : Fin 3} (h : a ≠ b) : pauli a * pauli b = -pauli b * pauli a := by
  rw [neg_mul, pauli_mul_eq, pauli_mul_eq]
  fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- The rotation `-1` by the angle `2π`. -/
def fullTurn : specialUnitaryGroup (Fin 2) ℂ :=
  turn 0 * turn 0

theorem turn_mul_self (a : Fin 3) : turn a * turn a = fullTurn := by
  refine Subtype.ext ?_
  change (I • pauli a) * (I • pauli a) = (I • pauli 0) * (I • pauli 0)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, pauli_mul_self, pauli_mul_self]

theorem coe_fullTurn : (fullTurn : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  change (I • pauli 0) * (I • pauli 0) = -1
  rw [smul_mul_smul_comm, pauli_mul_self, I_mul_I, neg_one_smul]

theorem fullTurn_mul_self : fullTurn * fullTurn = 1 := by
  refine Subtype.ext ?_
  change (fullTurn : Matrix (Fin 2) (Fin 2) ℂ) * (fullTurn : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [coe_fullTurn, neg_mul_neg, one_mul]

theorem turn_zero_mul_turn_two : turn 0 * turn 2 = turn 1 := by
  refine Subtype.ext ?_
  change (I • pauli 0) * (I • pauli 2) = I • pauli 1
  rw [smul_mul_smul_comm, pauli_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem turn_two_mul_turn_zero : turn 2 * turn 0 = turn 1 * fullTurn := by
  refine Subtype.ext ?_
  change (I • pauli 2) * (I • pauli 0) = I • pauli 1 * (fullTurn : Matrix (Fin 2) (Fin 2) ℂ)
  rw [smul_mul_smul_comm, pauli_mul_eq, coe_fullTurn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Two spins `1/2` in a system with rotation symmetry**: an action `U` of `SU(2)`, two commuting
copies `σ₁`, `σ₂` of the `2 × 2` matrices rotated by `U`, and an invariant square root `N` of the
rotation `U(-1)` by the angle `2π`. For fermions of spin `1/2`, `N = i^𝒩`. -/
structure TwoSpins (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- The rotations of the whole system. -/
  U : specialUnitaryGroup (Fin 2) ℂ →* A
  /-- The operators of the first spin. -/
  σ₁ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] A
  /-- The operators of the second spin. -/
  σ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] A
  /-- The square root of the rotation by the angle `2π`. -/
  N : A
  commute_σ : ∀ a b, Commute (σ₁ a) (σ₂ b)
  U_mul_σ₁ : ∀ g (a : Matrix (Fin 2) (Fin 2) ℂ),
    U g * σ₁ a = σ₁ (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) * U g
  U_mul_σ₂ : ∀ g (a : Matrix (Fin 2) (Fin 2) ℂ),
    U g * σ₂ a = σ₂ (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) * U g
  N_mul_self : N * N = U fullTurn
  commute_N_U : ∀ g, Commute N (U g)
  commute_N_σ₁ : ∀ a, Commute N (σ₁ a)
  commute_N_σ₂ : ∀ a, Commute N (σ₂ a)

namespace TwoSpins

variable {A : Type*} [Ring A] [Algebra ℂ A] (S : TwoSpins A)

/-- The rotation of everything but the two spins, `σ₁(g)⁻¹ σ₂(g)⁻¹ U(g)`. -/
def rest (g : specialUnitaryGroup (Fin 2) ℂ) : A :=
  S.σ₁ (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) * S.σ₂ (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) * S.U g

private theorem coe_inv_mul (g : specialUnitaryGroup (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) =
      a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
  have h : ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * g = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  rw [← mul_assoc, ← mul_assoc, h, one_mul]

theorem commute_rest_σ₁ (g : specialUnitaryGroup (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (S.rest g) (S.σ₁ a) := by
  rw [Commute, SemiconjBy, rest, mul_assoc, S.U_mul_σ₁, ← mul_assoc,
    mul_assoc (S.σ₁ _), ← (S.commute_σ _ _).eq, ← mul_assoc, ← map_mul, coe_inv_mul, map_mul]
  simp only [mul_assoc]

theorem commute_rest_σ₂ (g : specialUnitaryGroup (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (S.rest g) (S.σ₂ a) := by
  rw [Commute, SemiconjBy, rest, mul_assoc, S.U_mul_σ₂, ← mul_assoc,
    mul_assoc (S.σ₁ _), ← map_mul, coe_inv_mul, map_mul, ← mul_assoc, (S.commute_σ _ _).eq]
  simp only [mul_assoc]

theorem commute_N_rest (g : specialUnitaryGroup (Fin 2) ℂ) : Commute S.N (S.rest g) :=
  ((S.commute_N_σ₁ _).mul_right (S.commute_N_σ₂ _)).mul_right (S.commute_N_U g)

theorem rest_mul (g h : specialUnitaryGroup (Fin 2) ℂ) : S.rest (g * h) = S.rest g * S.rest h := by
  have h1 : S.rest g * S.rest h = S.σ₁ (h⁻¹ : specialUnitaryGroup (Fin 2) ℂ) *
      S.σ₂ (h⁻¹ : specialUnitaryGroup (Fin 2) ℂ) * (S.rest g * S.U h) := by
    nth_rw 2 [rest]
    rw [← mul_assoc, ((S.commute_rest_σ₁ g _).mul_right (S.commute_rest_σ₂ g _)).eq, mul_assoc]
  have h2 : ((g * h)⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val =
      (h⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).val :=
    congrArg Subtype.val (mul_inv_rev g h)
  rw [h1, rest, rest, h2, map_mul, map_mul, map_mul]
  simp only [← mul_assoc]
  rw [mul_assoc (S.σ₁ _) (S.σ₂ _) (S.σ₁ _), ← (S.commute_σ _ _).eq, ← mul_assoc]

theorem rest_fullTurn : S.rest fullTurn = S.U fullTurn := by
  have h : (fullTurn⁻¹ : specialUnitaryGroup (Fin 2) ℂ) = fullTurn :=
    inv_eq_of_mul_eq_one_left fullTurn_mul_self
  rw [rest, h, coe_fullTurn, map_neg, map_neg, map_one, map_one, neg_mul_neg, one_mul, one_mul]

/-- **The operators `P_a`**: the rotation by `π` about the axis `a` of everything but the two spins,
with the phase `N`. -/
def parity (a : Fin 3) : A :=
  S.N * S.rest (turn a)

theorem commute_parity_σ₁ (a : Fin 3) (b : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (S.parity a) (S.σ₁ b) :=
  (S.commute_N_σ₁ b).mul_left (S.commute_rest_σ₁ _ b)

theorem commute_parity_σ₂ (a : Fin 3) (b : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (S.parity a) (S.σ₂ b) :=
  (S.commute_N_σ₂ b).mul_left (S.commute_rest_σ₂ _ b)

/-- An invariant operator that does not act on the spins commutes with `P_a`. -/
theorem commute_parity {B : A} (hN : Commute S.N B) (hU : ∀ g, Commute (S.U g) B)
    (h₁ : ∀ a, Commute (S.σ₁ a) B) (h₂ : ∀ a, Commute (S.σ₂ a) B) (a : Fin 3) :
    Commute (S.parity a) B :=
  hN.mul_left (((h₁ _).mul_left (h₂ _)).mul_left (hU _))

theorem U_fullTurn_mul_self : S.U fullTurn * S.U fullTurn = 1 := by
  rw [← map_mul, fullTurn_mul_self, map_one]

theorem parity_mul_parity (a b : Fin 3) :
    S.parity a * S.parity b = S.U fullTurn * S.rest (turn a * turn b) := by
  rw [parity, parity, rest_mul, ← S.N_mul_self, mul_assoc, ← mul_assoc _ S.N,
    ← (S.commute_N_rest _).eq]
  simp only [mul_assoc]

theorem parity_mul_self (a : Fin 3) : S.parity a * S.parity a = 1 := by
  rw [parity_mul_parity, turn_mul_self, rest_fullTurn, U_fullTurn_mul_self]

/-- `P_z P_x = P_x P_z U(-1)`: the operators commute on the states with `U(-1) = 1`. -/
theorem parity_two_mul_parity_zero :
    S.parity 2 * S.parity 0 = S.parity 0 * S.parity 2 * S.U fullTurn := by
  rw [parity_mul_parity, parity_mul_parity, turn_two_mul_turn_zero, turn_zero_mul_turn_two,
    rest_mul, rest_fullTurn, mul_assoc]

private theorem pauli_mul_coe_turn_inv (a : Fin 3) :
    pauli a * ((turn a)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) = -I • 1 := by
  have h : ((turn a)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) = turn a * fullTurn := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← turn_mul_self a, mul_assoc, mul_assoc, turn_mul_self a, ← mul_assoc, turn_mul_self a,
      fullTurn_mul_self]
  rw [h]
  change pauli a * (I • pauli a * (fullTurn : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [coe_fullTurn, mul_neg, mul_one, mul_neg, mul_smul_comm, pauli_mul_self, neg_smul]

/-- `σ₁^a σ₂^a` times the rotation of the rest by `π` about the axis `a` is minus the rotation of
the whole system. -/
theorem σ_mul_σ_mul_rest (a : Fin 3) :
    S.σ₁ (pauli a) * S.σ₂ (pauli a) * S.rest (turn a) = -S.U (turn a) := by
  have h : S.σ₁ (pauli a) * S.σ₂ (pauli a) * S.rest (turn a) =
      S.σ₁ (pauli a * ((turn a)⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) *
        S.σ₂ (pauli a * ((turn a)⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) * S.U (turn a) := by
    rw [rest, map_mul, map_mul]
    simp only [← mul_assoc]
    rw [mul_assoc (S.σ₁ _) (S.σ₂ _), ← (S.commute_σ _ _).eq, ← mul_assoc]
  rw [h, pauli_mul_coe_turn_inv, map_smul, map_smul, map_one, map_one, smul_mul_smul_comm,
    neg_mul_neg, I_mul_I, one_mul, neg_one_smul, neg_one_mul]

/-- `P₁ = σ₁^z σ₂^z P_z` is, up to a phase, the rotation of the whole system by `π` about the axis
`z`. Source: arXiv:1805.05190v2, lines 436–439. -/
theorem σ_mul_σ_mul_parity (a : Fin 3) :
    S.σ₁ (pauli a) * S.σ₂ (pauli a) * S.parity a = -(S.N * S.U (turn a)) := by
  rw [parity, ← mul_assoc, ← ((S.commute_N_σ₁ _).mul_right (S.commute_N_σ₂ _)).eq, mul_assoc,
    σ_mul_σ_mul_rest, mul_neg]

/-- `σ₁^y σ₂^y P_x P_z` is, up to the sign `U(-1)`, the rotation of the whole system by `π` about
the axis `y`. Source: arXiv:1805.05190v2, lines 440–443. -/
theorem σ_mul_σ_mul_parity_mul_parity :
    S.σ₁ (pauli 1) * S.σ₂ (pauli 1) * (S.parity 0 * S.parity 2) =
      -(S.U (fullTurn * turn 1)) := by
  have h : S.U fullTurn = S.N * S.N := S.N_mul_self.symm
  have h1 : Commute S.N (S.σ₁ (pauli 1) * S.σ₂ (pauli 1)) :=
    (S.commute_N_σ₁ _).mul_right (S.commute_N_σ₂ _)
  rw [parity_mul_parity, turn_zero_mul_turn_two, h, ← mul_assoc, ← (h1.mul_left h1).eq, mul_assoc,
    σ_mul_σ_mul_rest, mul_neg, ← h, map_mul]

/-! ### The transformations -/

/-- The generator `-i σ₁^y σ₂^z P_z` of `V₁`. -/
def J₁ : A :=
  -I • (S.σ₁ (pauli 1) * S.σ₂ (pauli 2) * S.parity 2)

/-- The generator `-i σ₂^y P_x` of `V₂`. -/
def J₂ : A :=
  -I • (S.σ₂ (pauli 1) * S.parity 0)

theorem σ₁_mul_self (a : Fin 3) : S.σ₁ (pauli a) * S.σ₁ (pauli a) = 1 := by
  rw [← map_mul, pauli_mul_self, map_one]

theorem σ₂_mul_self (a : Fin 3) : S.σ₂ (pauli a) * S.σ₂ (pauli a) = 1 := by
  rw [← map_mul, pauli_mul_self, map_one]

theorem J₁_mul_self : S.J₁ * S.J₁ = -1 := by
  have h : (S.σ₁ (pauli 1) * S.σ₂ (pauli 2) * S.parity 2) *
      (S.σ₁ (pauli 1) * S.σ₂ (pauli 2) * S.parity 2) = 1 := by
    rw [((S.commute_parity_σ₁ 2 _).mul_right (S.commute_parity_σ₂ 2 _)).mul_mul_mul_comm,
      (S.commute_σ _ _).symm.mul_mul_mul_comm, σ₁_mul_self, σ₂_mul_self, parity_mul_self, one_mul,
      one_mul]
  rw [J₁, smul_mul_smul_comm, h, neg_mul_neg, I_mul_I, neg_one_smul]

theorem J₂_mul_self : S.J₂ * S.J₂ = -1 := by
  rw [J₂, smul_mul_smul_comm, (S.commute_parity_σ₂ 0 _).mul_mul_mul_comm, σ₂_mul_self,
    parity_mul_self, one_mul, neg_mul_neg, I_mul_I, neg_one_smul]

/-- **The transformation `V₁ = (1 - i σ₁^y σ₂^z P_z)/√2`**. Source: arXiv:1805.05190v2,
lines 370–373. -/
def V₁ : Aˣ :=
  halfTurn S.J₁ S.J₁_mul_self

/-- **The transformation `V₂ = (1 - i σ₂^y P_x)/√2`**. Source: arXiv:1805.05190v2, lines 408–411. -/
def V₂ : Aˣ :=
  halfTurn S.J₂ S.J₂_mul_self

/-- The transformation `V₂ V₁`. -/
def decoupling : Aˣ :=
  S.V₂ * S.V₁

theorem coe_V₁ : (S.V₁ : A) = ((Real.sqrt 2 : ℂ))⁻¹ •
    (1 - I • (S.σ₁ (pauli 1) * S.σ₂ (pauli 2) * S.parity 2)) := by
  rw [sub_eq_add_neg, ← neg_smul]
  rfl

theorem coe_V₂ : (S.V₂ : A) = ((Real.sqrt 2 : ℂ))⁻¹ •
    (1 - I • (S.σ₂ (pauli 1) * S.parity 0)) := by
  rw [sub_eq_add_neg, ← neg_smul]
  rfl

/-! ### Relations with the generators -/

theorem σ₁_anticommute {a b : Fin 3} (h : a ≠ b) :
    SemiconjBy (S.σ₁ (pauli a)) (S.σ₁ (pauli b)) (-S.σ₁ (pauli b)) := by
  rw [SemiconjBy, ← map_mul, pauli_anticommute h, map_mul, map_neg]

theorem σ₂_anticommute {a b : Fin 3} (h : a ≠ b) :
    SemiconjBy (S.σ₂ (pauli a)) (S.σ₂ (pauli b)) (-S.σ₂ (pauli b)) := by
  rw [SemiconjBy, ← map_mul, pauli_anticommute h, map_mul, map_neg]

theorem semiconjBy_J₁ {B B₁ B₂ B₃ : A} (h₃ : SemiconjBy (S.parity 2) B B₁)
    (h₂ : SemiconjBy (S.σ₂ (pauli 2)) B₁ B₂) (h₁ : SemiconjBy (S.σ₁ (pauli 1)) B₂ B₃) :
    SemiconjBy S.J₁ B B₃ := by
  rw [SemiconjBy, J₁, smul_mul_assoc, mul_smul_comm, ((h₁.mul_left h₂).mul_left h₃).eq]

theorem semiconjBy_J₂ {B B₁ B₂ : A} (h₂ : SemiconjBy (S.parity 0) B B₁)
    (h₁ : SemiconjBy (S.σ₂ (pauli 1)) B₁ B₂) : SemiconjBy S.J₂ B B₂ := by
  rw [SemiconjBy, J₂, smul_mul_assoc, mul_smul_comm, (h₁.mul_left h₂).eq]

theorem J₁_σ₁ {a : Fin 3} (h : 1 ≠ a) :
    SemiconjBy S.J₁ (S.σ₁ (pauli a)) (-S.σ₁ (pauli a)) :=
  S.semiconjBy_J₁ (S.commute_parity_σ₁ _ _) (S.commute_σ _ _).symm (S.σ₁_anticommute h)

theorem J₁_σ₁_one : SemiconjBy S.J₁ (S.σ₁ (pauli 1)) (S.σ₁ (pauli 1)) :=
  S.semiconjBy_J₁ (S.commute_parity_σ₁ _ _) (S.commute_σ _ _).symm rfl

theorem J₁_σ₂ {a : Fin 3} (h : 2 ≠ a) :
    SemiconjBy S.J₁ (S.σ₂ (pauli a)) (-S.σ₂ (pauli a)) :=
  S.semiconjBy_J₁ (S.commute_parity_σ₂ _ _) (S.σ₂_anticommute h) (S.commute_σ _ _).neg_right

theorem J₁_σ₂_two : SemiconjBy S.J₁ (S.σ₂ (pauli 2)) (S.σ₂ (pauli 2)) :=
  S.semiconjBy_J₁ (S.commute_parity_σ₂ _ _) rfl (S.commute_σ _ _)

theorem J₁_parity : SemiconjBy S.J₁ (S.parity 2) (S.parity 2) :=
  S.semiconjBy_J₁ rfl (S.commute_parity_σ₂ _ _).symm (S.commute_parity_σ₁ _ _).symm

theorem J₂_σ₁ (a : Fin 3) : SemiconjBy S.J₂ (S.σ₁ (pauli a)) (S.σ₁ (pauli a)) :=
  S.semiconjBy_J₂ (S.commute_parity_σ₁ _ _) (S.commute_σ _ _).symm

theorem J₂_σ₂ {a : Fin 3} (h : 1 ≠ a) :
    SemiconjBy S.J₂ (S.σ₂ (pauli a)) (-S.σ₂ (pauli a)) :=
  S.semiconjBy_J₂ (S.commute_parity_σ₂ _ _) (S.σ₂_anticommute h)

theorem J₂_σ₂_one : SemiconjBy S.J₂ (S.σ₂ (pauli 1)) (S.σ₂ (pauli 1)) :=
  S.semiconjBy_J₂ (S.commute_parity_σ₂ _ _) rfl

theorem J₂_parity : SemiconjBy S.J₂ (S.parity 0) (S.parity 0) :=
  S.semiconjBy_J₂ rfl (S.commute_parity_σ₂ _ _).symm

/-- The product `J₁ (σ₁ a R)`. -/
theorem J₁_mul (a : Matrix (Fin 2) (Fin 2) ℂ) (R : A) :
    S.J₁ * (S.σ₁ a * R) = S.σ₁ (-I • (pauli 1 * a)) * (S.σ₂ (pauli 2) * S.parity 2 * R) := by
  rw [J₁, smul_mul_assoc, map_smul, smul_mul_assoc, map_mul]
  congr 1
  have h : Commute (S.σ₂ (pauli 2) * S.parity 2) (S.σ₁ a) :=
    (S.commute_σ _ _).symm.mul_left (S.commute_parity_σ₁ _ _)
  rw [mul_assoc (S.σ₁ (pauli 1)), mul_assoc, ← mul_assoc _ (S.σ₁ a), h.eq]
  simp only [mul_assoc]

/-- The product `J₂ (σ₂ a R)`. -/
theorem J₂_mul (a : Matrix (Fin 2) (Fin 2) ℂ) (R : A) :
    S.J₂ * (S.σ₂ a * R) = S.σ₂ (-I • (pauli 1 * a)) * (S.parity 0 * R) := by
  rw [J₂, smul_mul_assoc, map_smul, smul_mul_assoc, map_mul]
  congr 1
  rw [mul_assoc, ← mul_assoc _ (S.σ₂ a), (S.commute_parity_σ₂ _ _).eq]
  simp only [mul_assoc]

theorem pauli_one_mul_zero : -I • (pauli 1 * pauli 0) = -pauli 2 := by
  rw [pauli_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pauli_one_mul_two : -I • (pauli 1 * pauli 2) = pauli 0 := by
  rw [pauli_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **`V₁ P₁ V₁⁻¹ = σ₁^x`** for `P₁ = σ₁^z σ₂^z P_z`. Source: arXiv:1805.05190v2, line 374. -/
theorem conj_V₁_parity : conjAlgEquiv ℂ S.V₁ (S.σ₁ (pauli 2) * (S.σ₂ (pauli 2) * S.parity 2)) =
    S.σ₁ (pauli 0) := by
  have h : SemiconjBy S.J₁ (S.σ₁ (pauli 2) * (S.σ₂ (pauli 2) * S.parity 2))
      (-(S.σ₁ (pauli 2) * (S.σ₂ (pauli 2) * S.parity 2))) := by
    rw [← neg_mul]
    exact (S.J₁_σ₁ (by decide)).mul_right (S.J₁_σ₂_two.mul_right S.J₁_parity)
  rw [V₁, conj_halfTurn_of_anticommute _ h, J₁_mul, pauli_one_mul_two,
    (S.commute_parity_σ₂ 2 _).mul_mul_mul_comm, σ₂_mul_self, parity_mul_self, one_mul, mul_one]

/-- **`V₂ P₂ V₂⁻¹ = -σ₂^z`** for `P₂ = σ₂^x P_x`. Source: arXiv:1805.05190v2, line 412. -/
theorem conj_V₂_parity :
    conjAlgEquiv ℂ S.V₂ (S.σ₂ (pauli 0) * S.parity 0) = -S.σ₂ (pauli 2) := by
  have h : SemiconjBy S.J₂ (S.σ₂ (pauli 0) * S.parity 0) (-(S.σ₂ (pauli 0) * S.parity 0)) := by
    rw [← neg_mul]
    exact (S.J₂_σ₂ (by decide)).mul_right S.J₂_parity
  rw [V₂, conj_halfTurn_of_anticommute _ h, J₂_mul, pauli_one_mul_zero, parity_mul_self, mul_one,
    map_neg]

theorem conj_decoupling (B : A) :
    conjAlgEquiv ℂ S.decoupling B = conjAlgEquiv ℂ S.V₂ (conjAlgEquiv ℂ S.V₁ B) :=
  conjAlgEquiv_mul _ _ _

theorem conj_V₂_σ₁ (a : Fin 3) : conjAlgEquiv ℂ S.V₂ (S.σ₁ (pauli a)) = S.σ₁ (pauli a) :=
  conj_halfTurn_of_commute _ (S.J₂_σ₁ a)

/-! ### The states with `U(-1) = 1` -/

/-- Twice the projection onto the states with `U(-1) = 1`. -/
def even : A :=
  1 + S.U fullTurn

theorem U_fullTurn_eq : S.U fullTurn = S.parity 2 * S.parity 0 * (S.parity 2 * S.parity 0) := by
  nth_rw 2 [parity_two_mul_parity_zero]
  rw [mul_assoc (S.parity 0), ← mul_assoc, mul_assoc (S.parity 2), parity_mul_self, mul_one,
    ← mul_assoc, parity_mul_self, one_mul]

/-- What commutes with the square of `P_z P_x` commutes with the projection. -/
theorem commute_even {B B₁ B₂ B₃ : A} (h₁ : SemiconjBy (S.parity 0) B B₁)
    (h₂ : SemiconjBy (S.parity 2) B₁ B₂) (h₃ : SemiconjBy (S.parity 0) B₂ B₃)
    (h₄ : SemiconjBy (S.parity 2) B₃ B) : Commute S.even B := by
  refine (Commute.one_left B).add_left ?_
  rw [U_fullTurn_eq]
  exact (h₄.mul_left h₃).mul_left (h₂.mul_left h₁)

theorem commute_even_σ₁ (a : Matrix (Fin 2) (Fin 2) ℂ) : Commute S.even (S.σ₁ a) :=
  S.commute_even (S.commute_parity_σ₁ _ a) (S.commute_parity_σ₁ _ a) (S.commute_parity_σ₁ _ a)
    (S.commute_parity_σ₁ _ a)

theorem commute_even_σ₂ (a : Matrix (Fin 2) (Fin 2) ℂ) : Commute S.even (S.σ₂ a) :=
  S.commute_even (S.commute_parity_σ₂ _ a) (S.commute_parity_σ₂ _ a) (S.commute_parity_σ₂ _ a)
    (S.commute_parity_σ₂ _ a)

theorem commute_even_parity (a : Fin 3) : Commute S.even (S.parity a) := by
  refine (Commute.one_left _).add_left ?_
  rw [← S.rest_fullTurn]
  refine (S.commute_N_rest _).symm.mul_right ?_
  rw [Commute, SemiconjBy, ← rest_mul, ← rest_mul, ← turn_mul_self a, mul_assoc]

theorem parity_two_mul_parity_zero_mul_even :
    S.parity 2 * S.parity 0 * S.even = S.parity 0 * S.parity 2 * S.even := by
  rw [parity_two_mul_parity_zero, mul_assoc (S.parity 0 * S.parity 2), even, mul_add,
    U_fullTurn_mul_self, mul_one, add_comm]

theorem commute_J₁_even : Commute S.J₁ S.even :=
  (((S.commute_even_σ₁ _).mul_right (S.commute_even_σ₂ _)).mul_right
    (S.commute_even_parity 2)).symm.smul_left _

theorem commute_J₂_even : Commute S.J₂ S.even :=
  ((S.commute_even_σ₂ _).mul_right (S.commute_even_parity 0)).symm.smul_left _

/-- On the states with `U(-1) = 1` the operators `J₂` and `P_z` commute. -/
theorem J₂_mul_even_parity : SemiconjBy (S.J₂ * S.even) (S.parity 2) (S.parity 2) := by
  have h : S.J₂ * S.parity 2 * S.even = S.parity 2 * S.J₂ * S.even := by
    rw [J₂, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← mul_assoc,
      (S.commute_parity_σ₂ 2 _).eq, mul_assoc (S.σ₂ _) (S.parity 0) (S.parity 2),
      mul_assoc (S.σ₂ _) (_ * _),
      ← parity_two_mul_parity_zero_mul_even]
    simp only [mul_assoc]
  rw [SemiconjBy, mul_assoc, (S.commute_even_parity 2).eq, ← mul_assoc, h, mul_assoc]

theorem conj_decoupling_mul_even {B B' : A}
    (h : conjAlgEquiv ℂ S.V₁ B * S.even = B' * S.even) :
    conjAlgEquiv ℂ S.decoupling B * S.even = conjAlgEquiv ℂ S.V₂ B' * S.even := by
  have h1 : conjAlgEquiv ℂ S.V₂ S.even = S.even :=
    conj_halfTurn_of_commute _ S.commute_J₂_even
  have h2 := congrArg (conjAlgEquiv ℂ S.V₂) h
  rw [map_mul, map_mul, h1] at h2
  rw [conj_decoupling, h2]

/-! ### Conserved quantities in the new frame -/

section Hamiltonian

variable {S} {H : A} (hU : ∀ g, Commute H (S.U g)) (hN : Commute H S.N)

include hU hN in
/-- **`σ₁^x` is conserved in the new frame**: it commutes with `V₂ V₁ H V₁⁻¹ V₂⁻¹`, for every `H`
invariant under the rotations. Source: arXiv:1805.05190v2, lines 374–378. -/
theorem commute_decoupling_σ₁ :
    Commute (conjAlgEquiv ℂ S.decoupling H) (S.σ₁ (pauli 0)) := by
  have h : conjAlgEquiv ℂ S.decoupling (-(S.N * S.U (turn 2))) = S.σ₁ (pauli 0) := by
    rw [← σ_mul_σ_mul_parity, mul_assoc, conj_decoupling, conj_V₁_parity, conj_V₂_σ₁]
  rw [← h]
  exact ((hN.mul_right (hU _)).neg_right).map (conjAlgEquiv ℂ S.decoupling)

variable (S) in
/-- In the new frame the rotation of the whole system by `π` about the axis `y` is `-σ₂^z`, up to
the sign `U(-1)` and on the states with `U(-1) = 1`. Source: arXiv:1805.05190v2, lines 440–444. -/
theorem conj_decoupling_U : conjAlgEquiv ℂ S.decoupling (S.U (fullTurn * turn 1)) * S.even =
    -S.σ₂ (pauli 2) * S.even := by
  have hP : SemiconjBy (S.J₁ * S.even) (S.parity 0) (S.parity 0) := by
    have h : S.J₁ * S.parity 0 * S.even = S.parity 0 * S.J₁ * S.even := by
      rw [J₁, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc (S.parity 0),
        ((S.commute_parity_σ₁ 0 (pauli 1)).mul_right (S.commute_parity_σ₂ 0 (pauli 2))).eq,
        mul_assoc (_ * _) (S.parity 2) (S.parity 0), mul_assoc (_ * _) (_ * _),
        parity_two_mul_parity_zero_mul_even]
      simp only [mul_assoc]
    rw [SemiconjBy, mul_assoc, (S.commute_even_parity 0).eq, ← mul_assoc, h, mul_assoc]
  have h1 : SemiconjBy (S.J₁ * S.even)
      (S.σ₁ (pauli 1) * (S.σ₂ (pauli 1) * (S.parity 0 * S.parity 2)))
      (-(S.σ₁ (pauli 1) * (S.σ₂ (pauli 1) * (S.parity 0 * S.parity 2)))) := by
    rw [← mul_neg, ← neg_mul]
    exact (S.J₁_σ₁_one.mul_left (S.commute_even_σ₁ _)).mul_right
      (((S.J₁_σ₂ (by decide)).mul_left (S.commute_even_σ₂ _)).mul_right
        (hP.mul_right (S.J₁_parity.mul_left (S.commute_even_parity _))))
  have h2 := conj_halfTurn_mul_of_anticommute S.J₁_mul_self S.commute_J₁_even
    ((S.commute_even_σ₁ _).mul_right ((S.commute_even_σ₂ _).mul_right
      ((S.commute_even_parity _).mul_right (S.commute_even_parity _)))) h1
  have h3 : S.J₁ * (S.σ₁ (pauli 1) * (S.σ₂ (pauli 1) * (S.parity 0 * S.parity 2))) * S.even =
      -(S.σ₂ (pauli 0) * S.parity 0) * S.even := by
    have h4 : S.parity 2 * (S.parity 0 * S.parity 2) * S.even = S.parity 0 * S.even := by
      rw [mul_assoc, ← parity_two_mul_parity_zero_mul_even, ← mul_assoc, ← mul_assoc,
        parity_mul_self, one_mul]
    have h5 : -I • (pauli 2 * pauli 1) = -pauli 0 := by
      rw [pauli_anticommute (by decide), neg_mul, smul_neg, pauli_one_mul_two]
    rw [J₁_mul, pauli_mul_self, map_smul, map_one, smul_one_mul,
      (S.commute_parity_σ₂ 2 _).mul_mul_mul_comm, ← map_mul, ← smul_mul_assoc, ← map_smul, h5,
      mul_assoc, h4, map_neg, neg_mul, neg_mul, mul_assoc]
  rw [← neg_eq_iff_eq_neg.2 S.σ_mul_σ_mul_parity_mul_parity, map_neg, neg_mul, mul_assoc,
    S.conj_decoupling_mul_even (h2.trans h3), map_neg, conj_V₂_parity, neg_neg, neg_mul]

include hU in
/-- **`σ₂^z` is conserved in the new frame** on the states with `U(-1) = 1`, for every `H`
invariant under the rotations. Source: arXiv:1805.05190v2, lines 403–412. -/
theorem decoupling_mul_σ₂ :
    conjAlgEquiv ℂ S.decoupling H * S.σ₂ (pauli 2) * S.even =
      S.σ₂ (pauli 2) * conjAlgEquiv ℂ S.decoupling H * S.even := by
  have h1 : conjAlgEquiv ℂ S.decoupling S.even = S.even := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _ S.commute_J₁_even, V₂,
      conj_halfTurn_of_commute _ S.commute_J₂_even]
  have h2 : Commute H S.even := (Commute.one_right H).add_right (hU _)
  have h3 : Commute (conjAlgEquiv ℂ S.decoupling H) S.even := by
    have := h2.map (conjAlgEquiv ℂ S.decoupling)
    rwa [h1] at this
  have h4 := ((hU (fullTurn * turn 1)).map (conjAlgEquiv ℂ S.decoupling)).mul_right h3
  rw [conj_decoupling_U] at h4
  have h5 := h4.eq
  rw [neg_mul, mul_neg, neg_mul, neg_inj, ← mul_assoc, mul_assoc (S.σ₂ _), ← h3.eq] at h5
  rw [h5, mul_assoc]

end Hamiltonian

/-! ### The Hamiltonian in the new frame -/

/-- Three operators of the rest that rotate as a vector, for instance the colour charges of the
fermions at one site. -/
structure IsVector (q : Fin 3 → A) : Prop where
  commute_σ₁ : ∀ a b, Commute (S.σ₁ a) (q b)
  commute_σ₂ : ∀ a b, Commute (S.σ₂ a) (q b)
  parity_same : ∀ a, SemiconjBy (S.parity a) (q a) (q a)
  parity_ne : ∀ a b, a ≠ b → SemiconjBy (S.parity a) (q b) (-q b)

namespace IsVector

variable {S} {q : Fin 3 → A} (hq : S.IsVector q)
include hq

theorem commute_even (b : Fin 3) : Commute S.even (q b) := by
  have h : ∀ a, SemiconjBy (S.parity a) (q b) (q b) ∨ SemiconjBy (S.parity a) (q b) (-q b) :=
    fun a ↦ by
      by_cases h : a = b
      · exact h ▸ Or.inl (hq.parity_same a)
      · exact Or.inr (hq.parity_ne a b h)
  rcases h 0 with h0 | h0 <;> rcases h 2 with h2 | h2
  · exact S.commute_even h0 h2 h0 h2
  · exact S.commute_even h0 h2 h0.neg_right (by simpa using h2.neg_right)
  · exact S.commute_even h0 h2.neg_right (by simpa using h0.neg_right) h2
  · exact S.commute_even h0 (by simpa using h2.neg_right) h0 (by simpa using h2.neg_right)

theorem J₁_ne {b : Fin 3} (h : 2 ≠ b) : SemiconjBy S.J₁ (q b) (-q b) :=
  S.semiconjBy_J₁ (hq.parity_ne _ _ h) (hq.commute_σ₂ _ _).neg_right (hq.commute_σ₁ _ _).neg_right

theorem J₁_two : SemiconjBy S.J₁ (q 2) (q 2) :=
  S.semiconjBy_J₁ (hq.parity_same _) (hq.commute_σ₂ _ _) (hq.commute_σ₁ _ _)

theorem J₂_ne {b : Fin 3} (h : 0 ≠ b) : SemiconjBy S.J₂ (q b) (-q b) :=
  S.semiconjBy_J₂ (hq.parity_ne _ _ h) (hq.commute_σ₂ _ _).neg_right

theorem J₂_zero : SemiconjBy S.J₂ (q 0) (q 0) :=
  S.semiconjBy_J₂ (hq.parity_same _) (hq.commute_σ₂ _ _)

omit hq in
/-- A combination of vectors is a vector. -/
theorem sum_smul {ι : Type*} [Fintype ι] {q : ι → Fin 3 → A} (hq : ∀ i, S.IsVector (q i)) (k : ℂ)
    (f : ι → ℂ) : S.IsVector fun a ↦ k • ∑ i, f i • q i a where
  commute_σ₁ a b := (Commute.sum_right _ _ _ fun i _ ↦
    ((hq i).commute_σ₁ a b).smul_right _).smul_right _
  commute_σ₂ a b := (Commute.sum_right _ _ _ fun i _ ↦
    ((hq i).commute_σ₂ a b).smul_right _).smul_right _
  parity_same a := (Commute.sum_right _ _ _ fun i _ ↦
    Commute.smul_right ((hq i).parity_same a) _).smul_right _
  parity_ne a b h := by
    simp only [SemiconjBy, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, neg_mul,
      ((hq _).parity_ne a b h).eq, smul_neg, Finset.sum_neg_distrib]

/-- The scalar product of two vectors is invariant under the rotations `P_a`. -/
theorem commute_parity_dot {q' : Fin 3 → A} (hq' : S.IsVector q') (a : Fin 3) :
    Commute (S.parity a) (∑ b, q b * q' b) :=
  Commute.sum_right _ _ _ fun b _ ↦ by
    by_cases h : a = b
    · subst h
      exact (hq.parity_same a).mul_right (hq'.parity_same a)
    · have := (hq.parity_ne a b h).mul_right (hq'.parity_ne a b h)
      rwa [neg_mul_neg] at this

/-- The coupling of the first spin to a vector in the new frame. -/
theorem conj_coupling₁ :
    conjAlgEquiv ℂ S.decoupling (∑ a, S.σ₁ (pauli a) * q a) * S.even =
      (S.σ₁ (pauli 0) * q 0 - I • (S.σ₂ (pauli 2) * S.parity 2 * q 1) +
        S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 2 * q 2)) * S.even := by
  have hR : ∀ b, 0 ≠ b → SemiconjBy (S.J₂ * S.even) (S.σ₂ (pauli 2) * S.parity 2 * q b)
      (S.σ₂ (pauli 2) * S.parity 2 * q b) := fun b hb ↦ by
    have := (((S.J₂_σ₂ (a := 2) (by decide)).mul_left (S.commute_even_σ₂ _)).mul_right
      S.J₂_mul_even_parity).mul_right ((hq.J₂_ne hb).mul_left (hq.commute_even b))
    simpa using this
  have hRe : ∀ b, Commute S.even (S.σ₂ (pauli 2) * S.parity 2 * q b) := fun b ↦
    ((S.commute_even_σ₂ _).mul_right (S.commute_even_parity _)).mul_right (hq.commute_even b)
  have h0 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 0) * q 0) = S.σ₁ (pauli 0) * q 0 := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _
      (by simpa using (S.J₁_σ₁ (a := 0) (by decide)).mul_right (hq.J₁_ne (b := 0) (by decide))), V₂,
      conj_halfTurn_of_commute _ ((S.J₂_σ₁ 0).mul_right hq.J₂_zero)]
  have h1 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 1) * q 1) * S.even =
      -(I • (S.σ₂ (pauli 2) * S.parity 2 * q 1)) * S.even := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_anticommute _
      (by simpa using S.J₁_σ₁_one.mul_right (hq.J₁_ne (b := 1) (by decide))), J₁_mul,
      pauli_mul_self, map_smul, map_one, smul_one_mul, map_smul, smul_mul_assoc, V₂,
      conj_halfTurn_mul_of_commute _ S.commute_J₂_even (hRe 1) (hR 1 (by decide)), neg_smul,
      neg_mul, smul_mul_assoc]
  have h2 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 2) * q 2) * S.even =
      S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 2 * q 2) * S.even := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_anticommute _
      (by simpa using (S.J₁_σ₁ (a := 2) (by decide)).mul_right hq.J₁_two), J₁_mul,
      pauli_one_mul_two, map_mul, conj_V₂_σ₁, mul_assoc, V₂,
      conj_halfTurn_mul_of_commute _ S.commute_J₂_even (hRe 2) (hR 2 (by decide)), ← mul_assoc]
  rw [Fin.sum_univ_three, map_add, map_add, add_mul, add_mul, h0, h1, h2, sub_eq_add_neg, add_mul,
    add_mul]

/-- The coupling of the second spin to a vector in the new frame. -/
theorem conj_coupling₂ :
    conjAlgEquiv ℂ S.decoupling (∑ a, S.σ₂ (pauli a) * q a) =
      -(S.σ₂ (pauli 2) * (S.parity 0 * q 0)) - I • (S.parity 0 * q 1) +
        S.σ₂ (pauli 2) * q 2 := by
  have h0 : conjAlgEquiv ℂ S.decoupling (S.σ₂ (pauli 0) * q 0) =
      -(S.σ₂ (pauli 2) * (S.parity 0 * q 0)) := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _
      (by simpa using (S.J₁_σ₂ (a := 0) (by decide)).mul_right (hq.J₁_ne (b := 0) (by decide))), V₂,
      conj_halfTurn_of_anticommute _
      (by simpa using (S.J₂_σ₂ (a := 0) (by decide)).mul_right hq.J₂_zero), J₂_mul,
      pauli_one_mul_zero, map_neg, neg_mul]
  have h1 : conjAlgEquiv ℂ S.decoupling (S.σ₂ (pauli 1) * q 1) = -(I • (S.parity 0 * q 1)) := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _
      (by simpa using (S.J₁_σ₂ (a := 1) (by decide)).mul_right (hq.J₁_ne (b := 1) (by decide))), V₂,
      conj_halfTurn_of_anticommute _
      (by simpa using S.J₂_σ₂_one.mul_right (hq.J₂_ne (b := 1) (by decide))), J₂_mul,
      pauli_mul_self, map_smul, map_one, smul_one_mul, neg_smul]
  have h2 : conjAlgEquiv ℂ S.decoupling (S.σ₂ (pauli 2) * q 2) = S.σ₂ (pauli 2) * q 2 := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _ (S.J₁_σ₂_two.mul_right hq.J₁_two), V₂,
      conj_halfTurn_of_commute _
      (by simpa using (S.J₂_σ₂ (a := 2) (by decide)).mul_right (hq.J₂_ne (b := 2) (by decide)))]
  rw [Fin.sum_univ_three, map_add, map_add, h0, h1, h2, sub_eq_add_neg]

end IsVector

/-- The coupling of the two spins in the new frame. -/
theorem conj_coupling :
    conjAlgEquiv ℂ S.decoupling (∑ a, S.σ₁ (pauli a) * S.σ₂ (pauli a)) * S.even =
      (-(S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 0)) +
        S.σ₂ (pauli 2) * (S.parity 0 * S.parity 2) + S.σ₁ (pauli 0) * S.parity 2) * S.even := by
  have h0 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 0) * S.σ₂ (pauli 0)) =
      -(S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 0)) := by
    have h := S.J₂_mul (pauli 0) 1
    rw [mul_one, mul_one, pauli_one_mul_zero] at h
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _
      (by simpa using (S.J₁_σ₁ (a := 0) (by decide)).mul_right (S.J₁_σ₂ (a := 0) (by decide))),
      map_mul, conj_V₂_σ₁, V₂, conj_halfTurn_of_anticommute _ (S.J₂_σ₂ (a := 0) (by decide)), h,
      map_neg, neg_mul, mul_neg]
  have h1 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 1) * S.σ₂ (pauli 1)) * S.even =
      S.σ₂ (pauli 2) * (S.parity 0 * S.parity 2) * S.even := by
    have h2 : S.J₁ * (S.σ₁ (pauli 1) * S.σ₂ (pauli 1)) = -(S.σ₂ (pauli 0) * S.parity 2) := by
      have h5 : -I • (pauli 2 * pauli 1) = -pauli 0 := by
        rw [pauli_anticommute (by decide), neg_mul, smul_neg, pauli_one_mul_two]
      rw [J₁_mul, pauli_mul_self, map_smul, map_one, smul_one_mul, mul_assoc,
        (S.commute_parity_σ₂ 2 _).eq, ← mul_assoc, ← map_mul, ← smul_mul_assoc, ← map_smul, h5,
        map_neg, neg_mul]
    rw [conj_decoupling, V₁, conj_halfTurn_of_anticommute _
      (by simpa using S.J₁_σ₁_one.mul_right (S.J₁_σ₂ (a := 1) (by decide))), h2, map_neg, neg_mul,
      V₂, conj_halfTurn_mul_of_anticommute _ S.commute_J₂_even
        ((S.commute_even_σ₂ _).mul_right (S.commute_even_parity _))
        (by simpa using ((S.J₂_σ₂ (a := 0) (by decide)).mul_left
          (S.commute_even_σ₂ _)).mul_right S.J₂_mul_even_parity), J₂_mul, pauli_one_mul_zero,
      map_neg, neg_mul, neg_mul, neg_neg]
  have h2 : conjAlgEquiv ℂ S.decoupling (S.σ₁ (pauli 2) * S.σ₂ (pauli 2)) * S.even =
      S.σ₁ (pauli 0) * S.parity 2 * S.even := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_anticommute _
      (by simpa using (S.J₁_σ₁ (a := 2) (by decide)).mul_right S.J₁_σ₂_two), J₁_mul,
      pauli_one_mul_two, mul_assoc (S.σ₂ _), (S.commute_parity_σ₂ 2 _).eq, ← mul_assoc (S.σ₂ _),
      σ₂_mul_self, one_mul, map_mul, conj_V₂_σ₁, mul_assoc, V₂,
      conj_halfTurn_mul_of_commute _ S.commute_J₂_even (S.commute_even_parity 2)
        S.J₂_mul_even_parity, mul_assoc]
  rw [Fin.sum_univ_three, map_add, map_add, add_mul, add_mul, h0, h1, h2, add_mul, add_mul]

/-- **The final form of the Hamiltonian**. Here `K` contains the terms without the spins, `q₁` and
`q₂` are the vectors to which the spins couple, and `v` is the coupling of the two spins. The spins
enter through the commuting operators `σ₁^x` and `σ₂^z` alone:
`K + (σ₁^x q₁^x - i σ₂^z P_z q₁^y + σ₁^x σ₂^z P_z q₁^z) + (-σ₂^z P_x q₂^x - i P_x q₂^y + σ₂^z q₂^z)
+ v (-σ₁^x σ₂^z P_x + σ₂^z P_x P_z + σ₁^x P_z)`.
Source: arXiv:1805.05190v2, `HSU2dec`, lines 413–421, with `K` the hopping, the mass and
`(g²/2) Σ Q V Q`, with `q_j^a = (g²/2) Σ_m V_{n_j,m} Q_m^a`, `v = (g²/4) V_{n₁,n₂}`, and
`i^𝒩 P_y = P_x P_z` (line 429). -/
def decoupledForm (K : A) (q₁ q₂ : Fin 3 → A) (v : ℂ) : A :=
  K + (S.σ₁ (pauli 0) * q₁ 0 - I • (S.σ₂ (pauli 2) * S.parity 2 * q₁ 1) +
      S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 2 * q₁ 2)) +
    (-(S.σ₂ (pauli 2) * (S.parity 0 * q₂ 0)) - I • (S.parity 0 * q₂ 1) +
      S.σ₂ (pauli 2) * q₂ 2) +
    v • (-(S.σ₁ (pauli 0) * (S.σ₂ (pauli 2) * S.parity 0)) +
      S.σ₂ (pauli 2) * (S.parity 0 * S.parity 2) + S.σ₁ (pauli 0) * S.parity 2)

/-- **The Hamiltonian in the new frame**: on the states with `U(-1) = 1`,
`V₂ V₁ (K + σ₁ · q₁ + σ₂ · q₂ + v σ₁ · σ₂) V₁⁻¹ V₂⁻¹` is the operator
`LGT.TwoSpins.decoupledForm`. Source: arXiv:1805.05190v2, `HSU2dec`, lines 413–421. -/
theorem conj_decoupling_hamiltonian {K : A} {q₁ q₂ : Fin 3 → A} (hK₁ : ∀ a, Commute (S.σ₁ a) K)
    (hK₂ : ∀ a, Commute (S.σ₂ a) K) (hK : ∀ a, Commute (S.parity a) K) (hq₁ : S.IsVector q₁)
    (hq₂ : S.IsVector q₂) (v : ℂ) :
    conjAlgEquiv ℂ S.decoupling (K + ∑ a, S.σ₁ (pauli a) * q₁ a + ∑ a, S.σ₂ (pauli a) * q₂ a +
        v • ∑ a, S.σ₁ (pauli a) * S.σ₂ (pauli a)) * S.even =
      S.decoupledForm K q₁ q₂ v * S.even := by
  have h : conjAlgEquiv ℂ S.decoupling K = K := by
    rw [conj_decoupling, V₁, conj_halfTurn_of_commute _
      (S.semiconjBy_J₁ (hK 2) (hK₂ _) (hK₁ _)), V₂,
      conj_halfTurn_of_commute _ (S.semiconjBy_J₂ (hK 0) (hK₂ _))]
  rw [map_add, map_add, map_add, map_smul, add_mul, add_mul, add_mul, smul_mul_assoc, h,
    hq₁.conj_coupling₁, hq₂.conj_coupling₂, conj_coupling, decoupledForm]
  simp only [add_mul, smul_mul_assoc]

end TwoSpins

end LGT

end
