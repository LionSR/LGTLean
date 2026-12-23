/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Exponential

/-!
# The local Schrieffer–Wolff transformation at every order

Let `N` be an element of a Banach algebra with a net of local algebras over a finite set of
sites, and let the commutator equation `[S, N] = 𝒟(X) - X`, `[𝒟(X), N] = 0`, be solved by linear
maps `X ↦ 𝒟(X)`, `X ↦ S = 𝒮(X)` that preserve every local algebra, with `‖𝒟(X)‖ ≤ ‖X‖` and
`‖𝒮(X)‖ ≤ c ‖X‖` (`ManyBody.CommutatorSolution`). The recursion and the bounds use only the
norms and the locality of the two maps (`ManyBody.LocalSplitting`), so that they hold for a periodic
drive as well (`LGTLean.Net.LocalSchriefferWolff.Driven`). For a potential `H` and `λ > 0` the
recursion
```
D₀ = 𝒟(H),  V₀ = H - D₀,    S_n = λ⁻¹ 𝒮(V_n),    e^{S_n} (λ N + D_n + V_n) e^{-S_n} = λ N + H_{n+1},
D_{n+1} = 𝒟(H_{n+1}),  V_{n+1} = H_{n+1} - D_{n+1}
```
of potentials defines `Y_n = e^{S_{n-1}} ⋯ e^{S_0}` with `Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n`,
where `D_n` commutes with `N` term by term. This file proves, for any decreasing sequence of decay
rates `κ_0 > κ_1 > …` and any `ρ ≤ 2/3`, with
```
μ_j = 4 c e^{-κ_{j+1}} / (λ (κ_j - κ_{j+1})),        ‖D₀‖_{κ_0} + ‖V₀‖_{κ_0} ≤ E,
```
that `(2 + ρ) μ_j E ≤ ρ` for all `j < n` implies
```
‖V_n‖_{κ_n} ≤ ρ^n ‖V₀‖_{κ_0},    ‖D_n - D₀‖_{κ_n} ≤ η E,
‖Y_n Φ Y_n⁻¹ - Φ‖_{κ_n} ≤ (e^η - 1) ‖Φ‖_{κ_0},
η = (2 + ρ) μ_0 ‖V₀‖_{κ_0} / (2 (1 - ρ)).
```
No bound depends on the number of sites. `LGTLean.Net.LocalSchriefferWolff.Exponential` explains
the improvement of the one-step bound over the source.

**The operator `N` is not required to be a sum of terms at single sites**; this enters only through
the property that `𝒟` and `𝒮` preserve the local algebras. The sites need not be points of space:
for commuting terms `h_n` that overlap in space, one takes the `h_n` themselves as sites (see
`ManyBody.LocalNet.generate`).

This file mentions no gauge theory and belongs in QICLean.

Source: Abanin, De Roeck, Ho and Huveneers, arXiv:1509.05386
(`slowheating_nonperturbative_submitted.tex`): the recursion, lines 924–984 and 1236–1295; the
bounds, lines 1006–1099. There `N = Σ_x N_x` with `N_x` acting on the site `x` and with integer
spectrum.

## Main definitions

* `ManyBody.LocalSplitting` — the maps `𝒟` and `𝒮`, with their bounds and their locality.
* `ManyBody.CommutatorSolution` — a splitting that solves the commutator equation of `N`.
* `ManyBody.LocalSplitting.diagPot`, `offDiagPot`, `genPot` — `D_n`, `V_n`, `S_n`.
* `ManyBody.LocalSplitting.rotation` — `Y_n`.
* `ManyBody.LocalSplitting.conjRotation` — the potential of `Y_n Φ Y_n⁻¹`.

## Main results

* `ManyBody.CommutatorSolution.rotation_conj` — `Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n`.
* `ManyBody.CommutatorSolution.commute_diagPot` — `[D_n, N] = 0`.
* `ManyBody.LocalSplitting.Schedule.localNorm_offDiagPot_le`,
  `ManyBody.LocalSplitting.Schedule.localNorm_diagPot_sub_le`,
  `ManyBody.LocalSplitting.Schedule.localNorm_conjRotation_sub_le` — the bounds.
-/

open Finset NormedSpace

namespace ManyBody

open Potential

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **A local splitting with a primitive**: linear maps `𝒟` and `𝒮` that preserve the algebra of
every region, with `𝒟` a projection of norm at most one and `‖𝒮(X)‖ ≤ c ‖X‖`. The recursion and all
its bounds use nothing else. The equation satisfied by `𝒮` is that of the case at hand: a commutator
with a leading term (`ManyBody.CommutatorSolution`), or a derivative in time for a periodic drive
(`ManyBody.PeriodicDrive.splitting`). -/
structure LocalSplitting (𝔄 : LocalNet ℂ V A) (c : ℝ) where
  /-- The part of `X` that is kept. -/
  diag : A →ₗ[ℂ] A
  /-- The primitive of the other part. -/
  prim : A →ₗ[ℂ] A
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ c
  /-- `𝒟` is a projection. -/
  diag_diag : ∀ X, diag (diag X) = diag X
  /-- `𝒟` is a contraction. -/
  norm_diag_le : ∀ X, ‖diag X‖ ≤ ‖X‖
  /-- `𝒮` is bounded. -/
  norm_prim_le : ∀ X, ‖prim X‖ ≤ c * ‖X‖
  /-- `𝒟` is local. -/
  diag_mem : ∀ ⦃Z : Finset V⦄ ⦃X⦄, X ∈ 𝔄.region Z → diag X ∈ 𝔄.region Z
  /-- `𝒮` is local. -/
  prim_mem : ∀ ⦃Z : Finset V⦄ ⦃X⦄, X ∈ 𝔄.region Z → prim X ∈ 𝔄.region Z

/-- **A local solution of the commutator equation** `[𝒮(X), N] = 𝒟(X) - X`, `[N, 𝒟(X)] = 0`: a
local splitting whose first map takes values commuting with `N` and whose second map solves the
equation. For a generator with a periodic evolution the maps are averages over a period, with
`c = π / 2`; for a generator whose spectrum has a gap they are averages with a weight.
Source: arXiv:1509.05386, lines 1247–1271. -/
structure CommutatorSolution (𝔄 : LocalNet ℂ V A) (N : A) (c : ℝ) extends LocalSplitting 𝔄 c where
  /-- `𝒟(X)` commutes with `N`. -/
  commute_diag : ∀ X, Commute N (diag X)
  /-- The commutator equation. -/
  lie_prim : ∀ X, ⁅prim X, N⁆ = diag X - X

namespace LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {c : ℝ} (C : LocalSplitting 𝔄 c)

/-! ### The recursion -/

/-- The generator `S = λ⁻¹ 𝒮(V)` of a rotation, term by term. -/
noncomputable def gen (lam : ℝ) (Ψ : Finset V → A) : Finset V → A :=
  fun Z ↦ lam⁻¹ • C.prim (Ψ Z)

/-- The coefficients `1 / m! - 1 / (m + 1)!`. -/
noncomputable def gapCoeff (m : ℕ) : ℝ := (m.factorial : ℝ)⁻¹ - ((m + 1).factorial : ℝ)⁻¹

/-- **The new terms after a rotation**: with `Q = λ⁻¹ 𝒮(V)`,
`W = (e^Q D e^{-Q} - D) + Σ_m (1 / m! - 1 / (m + 1)!) ad_Q^m V`. Source: arXiv:1509.05386,
`def: wk`, line 966. -/
noncomputable def newTerms (lam : ℝ) (D Ψ : Finset V → A) : Finset V → A :=
  (conjPot (C.gen lam Ψ) D - D) + adSeries gapCoeff (C.gen lam Ψ) Ψ

/-- The pair `(D_n, V_n)`. Source: arXiv:1509.05386, `eq: dep on w`, line 961. -/
noncomputable def pairPot (lam : ℝ) (H : Finset V → A) : ℕ → (Finset V → A) × (Finset V → A)
  | 0 => (fun Z ↦ C.diag (H Z), fun Z ↦ H Z - C.diag (H Z))
  | n + 1 =>
    let W := C.newTerms lam (pairPot lam H n).1 (pairPot lam H n).2
    ((pairPot lam H n).1 + fun Z ↦ C.diag (W Z), fun Z ↦ W Z - C.diag (W Z))

/-- `D_n`, the part of the transformed Hamiltonian that commutes with `N`. -/
noncomputable def diagPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  (C.pairPot lam H n).1

/-- `V_n`, the remaining part of the transformed Hamiltonian. -/
noncomputable def offDiagPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  (C.pairPot lam H n).2

/-- `S_n = λ⁻¹ 𝒮(V_n)`, the generator of the rotation at step `n`. -/
noncomputable def genPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  C.gen lam (C.offDiagPot lam H n)

/-- **The transformation** `Y_n = e^{S_{n-1}} ⋯ e^{S_0}`. -/
noncomputable def rotation (lam : ℝ) (H : Finset V → A) : ℕ → A
  | 0 => 1
  | n + 1 => exp (total (C.genPot lam H n)) * rotation lam H n

/-- The inverse `Y_n⁻¹ = e^{-S_0} ⋯ e^{-S_{n-1}}`. -/
noncomputable def rotationInv (lam : ℝ) (H : Finset V → A) : ℕ → A
  | 0 => 1
  | n + 1 => rotationInv lam H n * exp (-total (C.genPot lam H n))

/-- The potential of `Y_n Φ Y_n⁻¹`. -/
noncomputable def conjRotation (lam : ℝ) (H Φ : Finset V → A) : ℕ → (Finset V → A)
  | 0 => Φ
  | n + 1 => conjPot (C.genPot lam H n) (conjRotation lam H Φ n)

variable {lam : ℝ} {H Φ : Finset V → A}

theorem diagPot_zero (Z : Finset V) : C.diagPot lam H 0 Z = C.diag (H Z) := rfl

theorem offDiagPot_zero (Z : Finset V) : C.offDiagPot lam H 0 Z = H Z - C.diag (H Z) := rfl

theorem diagPot_zero_add : C.diagPot lam H 0 + C.offDiagPot lam H 0 = H := by
  funext Z
  simp [diagPot_zero, offDiagPot_zero]

theorem diagPot_succ (n : ℕ) : C.diagPot lam H (n + 1) = C.diagPot lam H n +
    fun Z ↦ C.diag (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) := rfl

theorem offDiagPot_succ (n : ℕ) : C.offDiagPot lam H (n + 1) =
    fun Z ↦ C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z -
      C.diag (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) := rfl

/-- `V_n` has no part in the range of `𝒟`. -/
theorem diag_offDiagPot (n : ℕ) (Z : Finset V) : C.diag (C.offDiagPot lam H n Z) = 0 := by
  cases n with
  | zero => rw [offDiagPot_zero, map_sub, C.diag_diag, sub_self]
  | succ n => rw [offDiagPot_succ, map_sub, C.diag_diag, sub_self]

theorem abs_gapCoeff_le (m : ℕ) : |gapCoeff m| ≤ (m.factorial : ℝ)⁻¹ := by
  have h1 : ((m + 1).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ := by
    gcongr
    exact m.le_succ
  have h2 : (0 : ℝ) < ((m + 1).factorial : ℝ)⁻¹ := by positivity
  rw [gapCoeff, abs_of_nonneg (by linarith)]
  linarith

theorem gapCoeff_zero : gapCoeff 0 = 0 := by simp [gapCoeff]

/-! ### The term on the empty region -/

section Empty

variable [CompleteSpace A]

/-- The effective Hamiltonian keeps the term of `𝒟(H)` on the empty region. -/
theorem diagPot_empty (n : ℕ) : C.diagPot lam H n ∅ = C.diag (H ∅) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) ∅ = 0 := by
      rw [newTerms, Pi.add_apply, Pi.sub_apply, conjPot_empty, sub_self,
        adSeries_empty abs_gapCoeff_le, gapCoeff_zero, zero_smul, add_zero]
    rw [diagPot_succ, Pi.add_apply, ih, h, map_zero, add_zero]

/-- The transformation does not change the term on the empty region. -/
theorem conjRotation_empty (n : ℕ) : C.conjRotation lam H Φ n ∅ = Φ ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [conjRotation, conjPot_empty, ih]

end Empty

/-! ### Locality -/

section Local

variable [CompleteSpace A]

omit [CompleteSpace A] [Fintype V] [DecidableEq V] in
theorem isLocal_gen {Ψ : Finset V → A} (hΨ : IsLocal 𝔄 Ψ) : IsLocal 𝔄 (C.gen lam Ψ) := fun Z ↦ by
  rw [gen, ← Complex.coe_smul]
  exact (𝔄.region Z).smul_mem (C.prim_mem (hΨ Z)) _

variable (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl hH

theorem isLocal_pairPot (n : ℕ) :
    IsLocal 𝔄 (C.diagPot lam H n) ∧ IsLocal 𝔄 (C.offDiagPot lam H n) := by
  induction n with
  | zero => exact ⟨fun Z ↦ C.diag_mem (hH Z), fun Z ↦ sub_mem (hH Z) (C.diag_mem (hH Z))⟩
  | succ n ih =>
    have hW : IsLocal 𝔄 (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n)) :=
      (((C.isLocal_gen ih.2).conjPot hcl ih.1).sub ih.1).add
        ((C.isLocal_gen ih.2).adSeries hcl abs_gapCoeff_le ih.2)
    exact ⟨ih.1.add fun Z ↦ C.diag_mem (hW Z), fun Z ↦ sub_mem (hW Z) (C.diag_mem (hW Z))⟩

/-- `D_n` is a local potential. -/
theorem isLocal_diagPot (n : ℕ) : IsLocal 𝔄 (C.diagPot lam H n) :=
  (C.isLocal_pairPot hcl hH n).1

/-- `V_n` is a local potential. -/
theorem isLocal_offDiagPot (n : ℕ) : IsLocal 𝔄 (C.offDiagPot lam H n) :=
  (C.isLocal_pairPot hcl hH n).2

/-- `S_n` is a local potential. -/
theorem isLocal_genPot (n : ℕ) : IsLocal 𝔄 (C.genPot lam H n) :=
  C.isLocal_gen (C.isLocal_offDiagPot hcl hH n)

theorem isLocal_conjRotation (hΦ : IsLocal 𝔄 Φ) (n : ℕ) :
    IsLocal 𝔄 (C.conjRotation lam H Φ n) := by
  induction n with
  | zero => exact hΦ
  | succ n ih => exact (C.isLocal_genPot hcl hH n).conjPot hcl ih

/-- `conjRotation` is the potential of `Y_n Φ Y_n⁻¹`. -/
theorem total_conjRotation (hΦ : IsLocal 𝔄 Φ) (n : ℕ) :
    total (C.conjRotation lam H Φ n) =
      C.rotation lam H n * total Φ * C.rotationInv lam H n := by
  induction n with
  | zero => simp [conjRotation, rotation, rotationInv]
  | succ n ih =>
    rw [conjRotation, total_conjPot (C.isLocal_genPot hcl hH n)
      (C.isLocal_conjRotation hcl hH hΦ n), ih, rotation, rotationInv]
    simp only [mul_assoc]

/-- **The terms of one rotation**: `D_{n+1} + V_{n+1} = e^S (D_n + V_n) e^{-S} -
Σ_m ad_S^m V_n / (m + 1)!`. The last sum is what the rotation of the leading term, or the
derivative of `e^S` in time, contributes. Source: arXiv:1509.05386, `def: wk`, line 966. -/
theorem total_diagPot_add_offDiagPot_succ (n : ℕ) :
    total (C.diagPot lam H (n + 1)) + total (C.offDiagPot lam H (n + 1)) =
      exp (total (C.genPot lam H n)) *
          (total (C.diagPot lam H n) + total (C.offDiagPot lam H n)) *
          exp (-total (C.genPot lam H n)) -
        total (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) (C.genPot lam H n)
          (C.offDiagPot lam H n)) := by
  set D := C.diagPot lam H n with hD
  set Ψ := C.offDiagPot lam H n with hΨ
  set Q := C.genPot lam H n with hQ
  have hDl := C.isLocal_diagPot (lam := lam) hcl hH n
  have hΨl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have hQl := C.isLocal_genPot (lam := lam) hcl hH n
  have hW : total (C.diagPot lam H (n + 1)) + total (C.offDiagPot lam H (n + 1)) =
      total D + total (C.newTerms lam D Ψ) := by
    rw [diagPot_succ, offDiagPot_succ]
    simp only [total, Pi.add_apply, sum_add_distrib, sum_sub_distrib]
    abel
  have hgap : adSeries gapCoeff Q Ψ =
      conjPot Q Ψ - adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ :=
    (adSeries_sub abs_inv_factorial_le abs_inv_factorial_succ_le Q Ψ).symm
  have hW' : total (C.newTerms lam D Ψ) =
      exp (total Q) * total D * exp (-total Q) - total D +
        (exp (total Q) * total Ψ * exp (-total Q) -
          total (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ)) := by
    have h1 := congrArg total hgap
    rw [total_sub, total_conjPot hQl hΨl] at h1
    rw [newTerms, total_add, total_sub, ← h1]
    exact congrArg (· - total D + _) (total_conjPot hQl hDl)
  rw [hW, hW', mul_add, add_mul]
  abel

end Local

/-- `Y_n⁻¹ Y_n = 1`. -/
theorem rotationInv_mul_rotation [CompleteSpace A] (n : ℕ) :
    C.rotationInv lam H n * C.rotation lam H n = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n with
  | zero => simp [rotation, rotationInv]
  | succ n ih =>
    have h : exp (-total (C.genPot lam H n)) * exp (total (C.genPot lam H n)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
    rw [rotation, rotationInv, mul_assoc, ← mul_assoc (exp (-_)), h, one_mul, ih]

/-- `Y_n Y_n⁻¹ = 1`. -/
theorem rotation_mul_rotationInv [CompleteSpace A] (n : ℕ) :
    C.rotation lam H n * C.rotationInv lam H n = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n with
  | zero => simp [rotation, rotationInv]
  | succ n ih =>
    have h : exp (total (C.genPot lam H n)) * exp (-total (C.genPot lam H n)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
    rw [rotation, rotationInv, mul_assoc, ← mul_assoc (rotation _ _ _ _), ih, one_mul, h]

/-! ### The bounds -/

section Bounds

variable [CompleteSpace A]

/-- The factor `μ = 4 c e^{-κ'} / (λ (κ - κ'))` of a step from the decay rate `κ` to `κ'`. -/
noncomputable def stepRate (c lam κ κ' : ℝ) : ℝ :=
  4 * c * Real.exp (-κ') / (lam * (κ - κ'))

theorem stepRate_nonneg (hc : 0 ≤ c) (hl : 0 < lam) {κ κ' : ℝ} (h : κ' < κ) :
    0 ≤ stepRate c lam κ κ' := by
  have : 0 < κ - κ' := sub_pos.mpr h
  unfold stepRate
  positivity

omit [CompleteSpace A] in
theorem localNorm_gen_le (hl : 0 < lam) (κ : ℝ) (Ψ : Finset V → A) :
    localNorm κ (C.gen lam Ψ) ≤ lam⁻¹ * c * localNorm κ Ψ := by
  have hl' : 0 ≤ lam⁻¹ := (inv_pos.mpr hl).le
  refine localNorm_le_mul (mul_nonneg hl' C.nonneg) fun Z ↦ ?_
  rw [gen, norm_smul, Real.norm_of_nonneg hl', mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.norm_prim_le _) hl'

omit [CompleteSpace A] in
theorem rate_gen_le (hl : 0 < lam) {κ κ' : ℝ} (h : κ' < κ) (Ψ : Finset V → A) :
    4 * Real.exp (-κ') * localNorm κ (C.gen lam Ψ) / (κ - κ') ≤
      stepRate c lam κ κ' * localNorm κ Ψ := by
  have hδ : 0 < κ - κ' := sub_pos.mpr h
  calc _ ≤ 4 * Real.exp (-κ') * (lam⁻¹ * c * localNorm κ Ψ) / (κ - κ') := by
        gcongr
        exact C.localNorm_gen_le hl κ Ψ
    _ = _ := by
        rw [stepRate]
        field_simp

theorem div_one_sub_le {ρ r : ℝ} (hρ : 0 < ρ) (hr0 : 0 ≤ r) (hr : (2 + ρ) * r ≤ ρ) :
    r < 1 ∧ r / (1 - r) ≤ (2 + ρ) / 2 * r := by
  have hr1 : r < 1 := by nlinarith
  refine ⟨hr1, ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hr1)]
  nlinarith

/-- **The new terms of one step**: with `μ = 4 c e^{-κ'} / (λ (κ - κ'))`,
`‖D‖_κ + ‖V‖_κ ≤ E` and `(2 + ρ) μ E ≤ ρ`, `‖W‖_{κ'} ≤ (1 + ρ / 2) μ ‖V‖_κ E`. Source, with
other constants: arXiv:1509.05386, line 1023. -/
theorem localNorm_newTerms_le (hl : 0 < lam) {κ κ' ρ E : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ)
    (hρ : 0 < ρ) {D Ψ : Finset V → A} (hE : localNorm κ D + localNorm κ Ψ ≤ E)
    (hμ : (2 + ρ) * stepRate c lam κ κ' * E ≤ ρ) :
    localNorm κ' (C.newTerms lam D Ψ) ≤
      (2 + ρ) / 2 * stepRate c lam κ κ' * localNorm κ Ψ * E := by
  set μ := stepRate c lam κ κ' with hμdef
  have hμ0 : 0 ≤ μ := stepRate_nonneg C.nonneg hl h
  have hD0 := localNorm_nonneg κ D
  have hΨ0 := localNorm_nonneg κ Ψ
  have hr := C.rate_gen_le hl h Ψ
  rw [← hμdef] at hr
  set r := μ * localNorm κ Ψ with hrdef
  have hr0 : 0 ≤ r := mul_nonneg hμ0 hΨ0
  have hr1 : r ≤ μ * E := mul_le_mul_of_nonneg_left (by linarith) hμ0
  have hr2 : (2 + ρ) * r ≤ ρ := by nlinarith
  obtain ⟨hr3, hfac⟩ := div_one_sub_le hρ hr0 hr2
  have e1 := localNorm_conjPot_sub_le hκ' h (C.gen lam Ψ) D hr hr3
  have e2 := localNorm_adSeries_le abs_gapCoeff_le gapCoeff_zero hκ' h (C.gen lam Ψ) Ψ hr hr3
  calc _ ≤ r / (1 - r) * localNorm κ D + r / (1 - r) * localNorm κ Ψ :=
        (localNorm_add_le _ _ _).trans (add_le_add e1 e2)
    _ = r / (1 - r) * (localNorm κ D + localNorm κ Ψ) := by ring
    _ ≤ (2 + ρ) / 2 * r * E := by gcongr
    _ = _ := by rw [hrdef]; ring

omit [CompleteSpace A] in
theorem localNorm_diag_le (κ : ℝ) (Ψ : Finset V → A) :
    localNorm κ (fun Z ↦ C.diag (Ψ Z)) ≤ localNorm κ Ψ :=
  localNorm_le_of_norm_le fun Z ↦ C.norm_diag_le (Ψ Z)

/-- **The hypotheses on the decay rates for `n` steps**: `κ_0 > κ_1 > … > κ_n ≥ 0`, a contraction
factor `0 < ρ ≤ 2 / 3`, a bound `‖D₀‖_{κ_0} + ‖V₀‖_{κ_0} ≤ E`, and `(2 + ρ) μ_j E ≤ ρ` for
`j < n`, with `μ_j = 4 c e^{-κ_{j+1}} / (λ (κ_j - κ_{j+1}))`. Source, for a particular sequence:
arXiv:1509.05386, `eq: condition to continue`, line 1043. -/
structure Schedule (H : Finset V → A) (lam : ℝ) (κ : ℕ → ℝ) (ρ E : ℝ) (n : ℕ) : Prop where
  /-- The coupling is positive. -/
  lam_pos : 0 < lam
  /-- The decay rates are nonnegative. -/
  rate_nonneg : ∀ j < n, 0 ≤ κ (j + 1)
  /-- The decay rates decrease. -/
  rate_lt : ∀ j < n, κ (j + 1) < κ j
  /-- The contraction factor is positive. -/
  factor_pos : 0 < ρ
  /-- The contraction factor is at most `2 / 3`. -/
  factor_le : ρ ≤ 2 / 3
  /-- The initial strength. -/
  norm_le : localNorm (κ 0) (C.diagPot lam H 0) + localNorm (κ 0) (C.offDiagPot lam H 0) ≤ E
  /-- The coupling is strong enough for every step. -/
  step_le : ∀ j < n, (2 + ρ) * stepRate c lam (κ j) (κ (j + 1)) * E ≤ ρ

variable {C} {κ : ℕ → ℝ} {ρ E : ℝ} {n : ℕ}

/-- The size `e_j = (1 + ρ / 2) μ_j ‖V_j‖_{κ_j}` of the rotation at step `j`. -/
noncomputable def rotationSize (C : LocalSplitting 𝔄 c) (lam : ℝ) (H : Finset V → A)
    (κ : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : ℝ :=
  (2 + ρ) / 2 * stepRate c lam (κ j) (κ (j + 1)) * localNorm (κ j) (C.offDiagPot lam H j)

namespace Schedule

variable (hS : C.Schedule H lam κ ρ E n)
include hS

omit [CompleteSpace A] in
theorem nonneg : 0 ≤ E :=
  (add_nonneg (localNorm_nonneg _ _) (localNorm_nonneg _ _)).trans hS.norm_le

omit [CompleteSpace A] in
theorem mono {m : ℕ} (hm : m ≤ n) : C.Schedule H lam κ ρ E m where
  lam_pos := hS.lam_pos
  rate_nonneg j hj := hS.rate_nonneg j (hj.trans_le hm)
  rate_lt j hj := hS.rate_lt j (hj.trans_le hm)
  factor_pos := hS.factor_pos
  factor_le := hS.factor_le
  norm_le := hS.norm_le
  step_le j hj := hS.step_le j (hj.trans_le hm)

omit [CompleteSpace A] in
theorem rotationSize_nonneg {j : ℕ} (hj : j < n) : 0 ≤ C.rotationSize lam H κ ρ j := by
  have h1 := stepRate_nonneg C.nonneg hS.lam_pos (hS.rate_lt j hj)
  have h2 := localNorm_nonneg (κ j) (C.offDiagPot lam H j)
  have h3 := hS.factor_pos
  unfold rotationSize
  positivity

/-- One step of the induction. -/
theorem step {j : ℕ} (hj : j < n)
    (hE : localNorm (κ j) (C.diagPot lam H j) + localNorm (κ j) (C.offDiagPot lam H j) ≤ E) :
    localNorm (κ (j + 1)) (C.diagPot lam H (j + 1) - C.diagPot lam H j) ≤
        C.rotationSize lam H κ ρ j * E ∧
      localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) ≤
        2 * (C.rotationSize lam H κ ρ j * E) := by
  have hW := C.localNorm_newTerms_le hS.lam_pos (hS.rate_nonneg j hj) (hS.rate_lt j hj)
    hS.factor_pos hE (hS.step_le j hj)
  rw [← rotationSize] at hW
  have hd := (C.localNorm_diag_le (κ (j + 1)) _).trans hW
  refine ⟨?_, ?_⟩
  · rw [diagPot_succ, add_sub_cancel_left]
    exact hd
  · rw [offDiagPot_succ]
    refine (localNorm_sub_le _ _ _).trans ?_
    linarith

theorem strength_le {j : ℕ} (hj : j ≤ n) :
    localNorm (κ j) (C.diagPot lam H j) + localNorm (κ j) (C.offDiagPot lam H j) ≤ E := by
  induction j with
  | zero => exact hS.norm_le
  | succ j ih =>
    have hE := ih (Nat.le_of_succ_le hj)
    obtain ⟨h1, h2⟩ := hS.step hj hE
    have h3 : localNorm (κ (j + 1)) (C.diagPot lam H (j + 1)) ≤
        localNorm (κ j) (C.diagPot lam H j) + C.rotationSize lam H κ ρ j * E := by
      have h4 := localNorm_add_le (κ (j + 1)) (C.diagPot lam H j)
        (C.diagPot lam H (j + 1) - C.diagPot lam H j)
      rw [add_sub_cancel] at h4
      linarith [localNorm_mono (hS.rate_lt j hj).le (C.diagPot lam H j)]
    have h5 := hS.step_le j hj
    have h6 := localNorm_nonneg (κ j) (C.offDiagPot lam H j)
    have h7 : 3 * (C.rotationSize lam H κ ρ j * E) ≤ localNorm (κ j) (C.offDiagPot lam H j) := by
      have h8 : C.rotationSize lam H κ ρ j * E = 1 / 2 *
          ((2 + ρ) * stepRate c lam (κ j) (κ (j + 1)) * E) *
            localNorm (κ j) (C.offDiagPot lam H j) := by
        rw [rotationSize]
        ring
      rw [h8]
      have h9 := hS.factor_le
      nlinarith
    linarith

/-- `‖V_{j+1}‖_{κ_{j+1}} ≤ (2 + ρ) μ_j E ‖V_j‖_{κ_j}`. -/
theorem localNorm_offDiagPot_succ_le {j : ℕ} (hj : j < n) :
    localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) ≤
      (2 + ρ) * stepRate c lam (κ j) (κ (j + 1)) * E * localNorm (κ j) (C.offDiagPot lam H j) := by
  refine (hS.step hj (hS.strength_le hj.le)).2.trans_eq ?_
  rw [rotationSize]
  ring

/-- The rotations become smaller geometrically: `e_j ≤ ρ^j e_0`. -/
theorem rotationSize_le {j : ℕ} (hj : j < n) :
    C.rotationSize lam H κ ρ j ≤ ρ ^ j * C.rotationSize lam H κ ρ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := Nat.lt_of_succ_lt hj
    have h1 := (hS.step hj' (hS.strength_le hj'.le)).2
    have h2 := stepRate_nonneg C.nonneg hS.lam_pos (hS.rate_lt _ hj)
    have h3 := hS.step_le _ hj
    have h4 := hS.rotationSize_nonneg hj'
    have hρ := hS.factor_pos
    calc C.rotationSize lam H κ ρ (j + 1)
        ≤ (2 + ρ) / 2 * stepRate c lam (κ (j + 1)) (κ (j + 1 + 1)) *
            (2 * (C.rotationSize lam H κ ρ j * E)) := by
          rw [rotationSize]
          gcongr
      _ = (2 + ρ) * stepRate c lam (κ (j + 1)) (κ (j + 1 + 1)) * E *
            C.rotationSize lam H κ ρ j := by ring
      _ ≤ ρ * (ρ ^ j * C.rotationSize lam H κ ρ 0) := by
          gcongr
          exact ih hj'
      _ = _ := by ring

/-- The sum of the sizes of the rotations is at most `η = e_0 / (1 - ρ)`. -/
theorem sum_rotationSize_le (hn : 0 < n) :
    ∑ j ∈ range n, C.rotationSize lam H κ ρ j ≤ C.rotationSize lam H κ ρ 0 / (1 - ρ) := by
  have hρ := hS.factor_pos
  have hρ1 : ρ < 1 := by linarith [hS.factor_le]
  have h0 := hS.rotationSize_nonneg hn
  calc _ ≤ ∑ j ∈ range n, ρ ^ j * C.rotationSize lam H κ ρ 0 :=
        sum_le_sum fun j hj ↦ hS.rotationSize_le (mem_range.mp hj)
    _ = (∑ j ∈ range n, ρ ^ j) * C.rotationSize lam H κ ρ 0 := (sum_mul _ _ _).symm
    _ ≤ (1 - ρ)⁻¹ * C.rotationSize lam H κ ρ 0 := by
        gcongr
        exact ((summable_geometric_of_lt_one hρ.le hρ1).sum_le_tsum _
          (fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one hρ.le hρ1)
    _ = _ := by ring

omit [CompleteSpace A] in
theorem rate_anti {j : ℕ} (hj : j ≤ n) : κ n ≤ κ j := by
  induction n, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hS.rate_lt m m.lt_succ_self).le.trans (ih (hS.mono m.le_succ))

/-- **The remainder decreases geometrically**: `‖V_n‖_{κ_n} ≤ ρ^n ‖V₀‖_{κ_0}`. Source, with
`ρ = 2 / 3` and other conditions: arXiv:1509.05386, `eq: diff d hatd static`, line 808. -/
theorem localNorm_offDiagPot_le {j : ℕ} (hj : j ≤ n) :
    localNorm (κ j) (C.offDiagPot lam H j) ≤ ρ ^ j * localNorm (κ 0) (C.offDiagPot lam H 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hS.localNorm_offDiagPot_succ_le hj
    have h2 := hS.step_le j hj
    have h3 := localNorm_nonneg (κ j) (C.offDiagPot lam H j)
    have hρ := hS.factor_pos
    calc _ ≤ ρ * localNorm (κ j) (C.offDiagPot lam H j) := h1.trans (by gcongr)
      _ ≤ ρ * (ρ ^ j * localNorm (κ 0) (C.offDiagPot lam H 0)) := by
          gcongr
          exact ih (Nat.le_of_succ_le hj)
      _ = _ := by ring

/-- The remainder after at least one step carries in addition the small factor `e_0` of the first
rotation: `‖V_{j+1}‖_{κ_{j+1}} ≤ 2 ρ^j e_0 E`. -/
theorem localNorm_offDiagPot_succ_le' {j : ℕ} (hj : j < n) :
    localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) ≤
      2 * (ρ ^ j * C.rotationSize lam H κ ρ 0 * E) := by
  have h1 := (hS.step hj (hS.strength_le hj.le)).2
  have h2 := hS.rotationSize_le hj
  have h3 := hS.nonneg
  exact h1.trans (by gcongr)

/-- **The effective Hamiltonian is close to the diagonal part of the original one**:
`‖D_n - D₀‖_{κ_n} ≤ η E` with `η = e_0 / (1 - ρ)`. Source, with an unspecified constant:
arXiv:1509.05386, `eq: diff d hatd static`, line 808. -/
theorem localNorm_diagPot_sub_le (hn : 0 < n) :
    localNorm (κ n) (C.diagPot lam H n - C.diagPot lam H 0) ≤
      C.rotationSize lam H κ ρ 0 / (1 - ρ) * E := by
  have h : ∀ j ≤ n, localNorm (κ j) (C.diagPot lam H j - C.diagPot lam H 0) ≤
      (∑ i ∈ range j, C.rotationSize lam H κ ρ i) * E := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := (hS.step hj (hS.strength_le (Nat.le_of_succ_le hj))).1
      have h2 := (localNorm_mono (hS.rate_lt j hj).le _).trans (ih (Nat.le_of_succ_le hj))
      have h3 := localNorm_add_le (κ (j + 1)) (C.diagPot lam H (j + 1) - C.diagPot lam H j)
        (C.diagPot lam H j - C.diagPot lam H 0)
      rw [sub_add_sub_cancel] at h3
      rw [sum_range_succ, add_mul]
      linarith
  exact (h n le_rfl).trans (mul_le_mul_of_nonneg_right (hS.sum_rotationSize_le hn) hS.nonneg)

/-- **The transformation is close to the identity on potentials**: for every potential `Φ`,
`‖Y_n Φ Y_n⁻¹ - Φ‖_{κ_n} ≤ (e^η - 1) ‖Φ‖_{κ_0}` with `η = e_0 / (1 - ρ)`. Source, with an
unspecified constant: arXiv:1509.05386, item 3 of `thm: mainstatic`, line 811. -/
theorem localNorm_conjRotation_sub_le (hn : 0 < n) (Φ : Finset V → A) :
    localNorm (κ n) (C.conjRotation lam H Φ n - Φ) ≤
      (Real.exp (C.rotationSize lam H κ ρ 0 / (1 - ρ)) - 1) * localNorm (κ 0) Φ := by
  have hΦ0 := localNorm_nonneg (κ 0) Φ
  have h : ∀ j ≤ n, localNorm (κ j) (C.conjRotation lam H Φ j - Φ) ≤
      (Real.exp (∑ i ∈ range j, C.rotationSize lam H κ ρ i) - 1) * localNorm (κ 0) Φ := by
    intro j
    induction j with
    | zero => simp [conjRotation]
    | succ j ih =>
      intro hj
      have hj' := Nat.le_of_succ_le hj
      have ih' := ih hj'
      set s := ∑ i ∈ range j, C.rotationSize lam H κ ρ i with hs
      set e := C.rotationSize lam H κ ρ j with he
      have he0 : 0 ≤ e := hS.rotationSize_nonneg hj
      have hκ := hS.rate_lt j hj
      have hr := C.rate_gen_le hS.lam_pos hκ (C.offDiagPot lam H j)
      have hμ0 := stepRate_nonneg C.nonneg hS.lam_pos hκ
      have hV0 := localNorm_nonneg (κ j) (C.offDiagPot lam H j)
      have hVE : localNorm (κ j) (C.offDiagPot lam H j) ≤ E := by
        linarith [hS.strength_le hj', localNorm_nonneg (κ j) (C.diagPot lam H j)]
      have hρ := hS.factor_pos
      have hr2 : (2 + ρ) * (stepRate c lam (κ j) (κ (j + 1)) *
          localNorm (κ j) (C.offDiagPot lam H j)) ≤ ρ := by
        refine le_trans ?_ (hS.step_le j hj)
        rw [← mul_assoc]
        gcongr
      obtain ⟨h1, h2⟩ := div_one_sub_le hρ (mul_nonneg hμ0 hV0) hr2
      have h3 := localNorm_conjPot_sub_le (hS.rate_nonneg j hj) hκ (C.genPot lam H j)
        (C.conjRotation lam H Φ j) hr h1
      have h4 : localNorm (κ j) (C.conjRotation lam H Φ j) ≤ Real.exp s * localNorm (κ 0) Φ := by
        have h5 := localNorm_add_le (κ j) (C.conjRotation lam H Φ j - Φ) Φ
        rw [sub_add_cancel] at h5
        have h6 := localNorm_mono ((hS.mono hj').rate_anti (Nat.zero_le j)) Φ
        linarith
      have h5 : localNorm (κ (j + 1)) (C.conjRotation lam H Φ (j + 1) - C.conjRotation lam H Φ j) ≤
          e * (Real.exp s * localNorm (κ 0) Φ) := by
        refine h3.trans ?_
        have h6 := localNorm_nonneg (κ j) (C.conjRotation lam H Φ j)
        have h7 : _ ≤ e := h2.trans_eq (by rw [he, rotationSize]; ring)
        gcongr
      have h6 := localNorm_add_le (κ (j + 1))
        (C.conjRotation lam H Φ (j + 1) - C.conjRotation lam H Φ j) (C.conjRotation lam H Φ j - Φ)
      rw [sub_add_sub_cancel] at h6
      have h7 := (localNorm_mono hκ.le _).trans ih'
      have h8 : e * Real.exp s + Real.exp s ≤ Real.exp (s + e) := by
        rw [Real.exp_add]
        nlinarith [Real.add_one_le_exp e, Real.exp_pos s]
      rw [sum_range_succ, ← hs, ← he]
      nlinarith
  refine (h n le_rfl).trans (mul_le_mul_of_nonneg_right ?_ hΦ0)
  gcongr
  exact hS.sum_rotationSize_le hn

end Schedule

end Bounds

end LocalSplitting

/-! ### The commutator equation -/

namespace CommutatorSolution

open LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {N : A} {c : ℝ} (C : CommutatorSolution 𝔄 N c) {lam : ℝ}
  {H : Finset V → A}

/-- **`D_n` commutes with `N`, term by term.** -/
theorem commute_diagPot (n : ℕ) (Z : Finset V) : Commute N (C.diagPot lam H n Z) := by
  induction n with
  | zero => exact C.commute_diag _
  | succ n ih => rw [diagPot_succ]; exact ih.add_right (C.commute_diag _)

theorem commute_total_diagPot (n : ℕ) : Commute N (total (C.diagPot lam H n)) :=
  Commute.sum_right _ _ _ fun Z _ ↦ C.commute_diagPot n Z

omit [DecidableEq V] in
theorem lie_total_gen (hl : lam ≠ 0) {Ψ : Finset V → A} (hΨ : ∀ Z, C.diag (Ψ Z) = 0) :
    ⁅total (C.gen lam Ψ), lam • N⁆ = -total Ψ := by
  have h : ∀ Z, ⁅lam⁻¹ • C.prim (Ψ Z), lam • N⁆ = -Ψ Z := fun Z ↦ by
    have h1 := C.lie_prim (Ψ Z)
    rw [hΨ, zero_sub] at h1
    rw [← h1, Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm lam,
      inv_mul_cancel₀ hl, one_smul, one_smul]
  rw [total, total, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun Z _ ↦ by rw [← h Z, Ring.lie_def]; rfl

section Local

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl hH

/-- **One rotation**: `e^S (λ N + D + V) e^{-S} = λ N + D + W`. Source: arXiv:1509.05386, lines
1283–1294. -/
theorem exp_conj_eq (hl : lam ≠ 0) (n : ℕ) :
    exp (total (C.genPot lam H n)) *
        (lam • N + total (C.diagPot lam H n) + total (C.offDiagPot lam H n)) *
        exp (-total (C.genPot lam H n)) =
      lam • N + total (C.diagPot lam H (n + 1)) + total (C.offDiagPot lam H (n + 1)) := by
  set Ψ := C.offDiagPot lam H n with hΨ
  set Q := C.genPot lam H n with hQ
  have hΨl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have hQl := C.isLocal_genPot (lam := lam) hcl hH n
  -- the unperturbed part
  have hN : exp (total Q) * (lam • N) * exp (-total Q) =
      lam • N - total (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ) := by
    set T : A →L[ℝ] A :=
      ContinuousLinearMap.mul ℝ A (total Q) - (ContinuousLinearMap.mul ℝ A).flip (total Q)
    have hT : (⇑T : A → A) = fun Y ↦ ⁅total Q, Y⁆ := rfl
    have h1 := tsum_inv_factorial_eq_add T (lam • N)
    have h2 : T (lam • N) = -total Ψ := C.lie_total_gen hl fun Z ↦ C.diag_offDiagPot n Z
    have h3 : ∀ m : ℕ, (⇑T)^[m] (-total Ψ) = -(⇑T)^[m] (total Ψ) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
    rw [exp_mul_mul_exp_neg_eq_tsum, ← hT, h1, h2,
      total_adSeries abs_inv_factorial_succ_le hQl hΨl, ← hT]
    simp only [h3, smul_neg, tsum_neg]
    rw [sub_eq_add_neg]
  rw [add_assoc (lam • N) (total (C.diagPot lam H (n + 1))),
    C.total_diagPot_add_offDiagPot_succ hcl hH n, add_assoc, mul_add, add_mul, hN]
  abel

/-- **The transformation at every order**: `Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n`. Source:
arXiv:1509.05386, `thm: mainstatic`, line 797. -/
theorem rotation_conj (hl : lam ≠ 0) (n : ℕ) :
    C.rotation lam H n * (lam • N + total H) * C.rotationInv lam H n =
      lam • N + total (C.diagPot lam H n) + total (C.offDiagPot lam H n) := by
  induction n with
  | zero =>
    have h : total H = total (C.diagPot lam H 0) + total (C.offDiagPot lam H 0) := by
      conv_lhs => rw [← C.diagPot_zero_add (lam := lam) (H := H)]
      simp [total, sum_add_distrib]
    simp only [rotation, rotationInv, one_mul, mul_one, h, add_assoc]
  | succ n ih =>
    rw [← C.exp_conj_eq hcl hH hl n, ← ih, rotation, rotationInv]
    simp only [mul_assoc]

end Local

end CommutatorSolution

end ManyBody
