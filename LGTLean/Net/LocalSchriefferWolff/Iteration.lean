/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Exponential

/-!
# The local Schrieffer–Wolff transformation at every order

Let `N` be an element of a Banach algebra with a net of local algebras over a set of sites, or, if
there are infinitely many sites, a family of elements `N_Λ` for the finite regions `Λ`, and let the
commutator equation `[S, N] = 𝒟(X) - X`, `[𝒟(X), N] = 0`, be solved by linear maps
`X ↦ 𝒟(X)`, `X ↦ S = 𝒮(X)` that preserve every local algebra, with `‖𝒟(X)‖ ≤ ‖X‖` and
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
μ_j = 4 M c e^{-κ_{j+1}} / (λ (κ_j - κ_{j+1})),        ‖D₀‖_{κ_0} + ‖V₀‖_{κ_0} ≤ E,
```
that `(2 + ρ) μ_j E ≤ ρ` for all `j < n` implies
```
‖V_n‖_{κ_n} ≤ ρ^n ‖V₀‖_{κ_0},    ‖D_n - D₀‖_{κ_n} ≤ η E,
‖Y_n Φ Y_n⁻¹ - Φ‖_{κ_n} ≤ (e^η - 1) ‖Φ‖_{κ_0},
η = (2 + ρ) μ_0 ‖V₀‖_{κ_0} / (2 (1 - ρ)).
```
The norms are finite if those of `H` are, and no bound depends on the number of sites. The norms may
contain a weight `u` that is submultiplicative on regions that meet.
`LGTLean.Net.LocalSchriefferWolff.Exponential` explains the improvement of the one-step
bound over the source.

**Infinite systems.** The potentials `D_n`, `V_n`, `S_n` are defined on every finite region by
convergent series, for any set of sites. In a finite region `Λ` the transformation is
`Y_{n, Λ} = e^{(S_{n-1})_Λ} ⋯ e^{(S_0)_Λ}`, and
`Y_{n, Λ} (λ N_Λ + H_Λ) Y_{n, Λ}⁻¹ = λ N_Λ + (D_n)_Λ + (V_n)_Λ` holds for every `Λ` with the same
potentials. The finite system is the case of the region of all sites.
`LGTLean.Net.LocalSchriefferWolff.InfiniteVolume` passes to the limit.

**The operator `N` is not required to be a sum of terms at single sites**; this enters only through
the property that `𝒟` and `𝒮` preserve the local algebras. The sites need not be points of space:
for commuting terms `h_n` that overlap in space, one takes the `h_n` themselves as sites (see
`ManyBody.LocalNet.generate`).

This file mentions no gauge theory and belongs in QICLean.

Source: Abanin, De Roeck, Ho and Huveneers, arXiv:1509.05386
(`slowheating_nonperturbative_submitted.tex`): the recursion, lines 924–977 and 1236–1300; the
bounds, lines 1006–1082. There `N = Σ_x N_x` with `N_x` acting on the site `x` and with integer
spectrum.

## Main definitions

* `ManyBody.LocalSplitting` — the maps `𝒟` and `𝒮`, with their bounds and their locality.
* `ManyBody.LocalBlockSplitting` — a splitting with `[𝒮(X), N] = 𝒟(X) - X`.
* `ManyBody.CommutatorSolution` — such a splitting with `[𝒟(X), N] = 0`.
* `ManyBody.LocalSplitting.diagPot`, `offDiagPot`, `genPot` — `D_n`, `V_n`, `S_n`.
* `ManyBody.LocalSplitting.rotationOn`, `rotation` — `Y_n` in a finite region, and in a finite
  system.
* `ManyBody.LocalSplitting.conjRotation` — the potential of `Y_n Φ Y_n⁻¹`.

## Main results

* `ManyBody.LocalBlockSplitting.rotationOn_conj` — `Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n`.
* `ManyBody.CommutatorSolution.commute_diagPot` — `[D_n, N] = 0`.
* `ManyBody.LocalSplitting.Schedule.localNorm_offDiagPot_le`,
  `ManyBody.LocalSplitting.Schedule.normLE_diagPot_sub`,
  `ManyBody.LocalSplitting.Schedule.normLE_conjRotation_sub` — the bounds;
  `ManyBody.LocalSplitting.Schedule.finite_offDiagPot` — the norms are finite.
-/

open Finset NormedSpace

namespace ManyBody

open Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **A local splitting with a primitive**: for every region `Z` linear maps `𝒟_Z` and `𝒮_Z` that
preserve the algebra of `Z`, with `𝒟_Z` a projection, `‖𝒟_Z(X)‖ ≤ M ‖X‖` and `‖𝒮_Z(X)‖ ≤ c ‖X‖`.
They are applied to the term of a potential on the region `Z`. The recursion and all its bounds use
nothing else; in particular the maps of different regions need not agree on a common subalgebra, so
that one can take `𝒟_Z = 1`, `𝒮_Z = 0` on the regions where the equation for `𝒮` has no solution
with a good constant (`ManyBody.LocalBlockSplitting.ofRegions`). If `M` is omitted, `𝒟` is a
contraction, as an average over unitary evolutions is; for the blocks of an operator in a Banach
algebra, or for clusters of frequencies, `M` is larger. The equation satisfied by `𝒮` is that of the
case at hand: a commutator with a leading term (`ManyBody.LocalBlockSplitting`), or a derivative in
time for a periodic drive (`ManyBody.PeriodicDrive.splitting`). -/
structure LocalSplitting (𝔄 : LocalNet ℂ V A) (c : ℝ) (M : ℝ := 1) where
  /-- `𝒟_Z(X)`, the part of `X` that is kept. -/
  diag : Finset V → A →ₗ[ℂ] A
  /-- `𝒮_Z(X)`, the primitive of the other part. -/
  prim : Finset V → A →ₗ[ℂ] A
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ c
  /-- `𝒟_Z` is a projection. -/
  diag_diag : ∀ Z X, diag Z (diag Z X) = diag Z X
  /-- The bound of `𝒟` is at least one. -/
  one_le : 1 ≤ M
  /-- `𝒟` is bounded. -/
  norm_diag_le : ∀ Z X, ‖diag Z X‖ ≤ M * ‖X‖
  /-- `𝒮` is bounded. -/
  norm_prim_le : ∀ Z X, ‖prim Z X‖ ≤ c * ‖X‖
  /-- `𝒟` is local. -/
  diag_mem : ∀ ⦃Z : Finset V⦄ ⦃X⦄, X ∈ 𝔄.region Z → diag Z X ∈ 𝔄.region Z
  /-- `𝒮` is local. -/
  prim_mem : ∀ ⦃Z : Finset V⦄ ⦃X⦄, X ∈ 𝔄.region Z → prim Z X ∈ 𝔄.region Z

/-- **A local solution of `[𝒮(X), N] = 𝒟(X) - X`**: a local splitting whose second map solves this
equation. This is the local version of `ManyBody.BlockSplitting` for the derivation `[N, ·]`; the
elements of the range of `𝒟` are the block-diagonal ones, and need not commute with `N`.

The leading term `N` is given by its operators `N_Λ` in the finite regions `Λ`, and the equation for
`X ∈ 𝔄(Z)` is that of `N_Λ` for every `Λ ⊇ Z`. In an infinite system `N` itself is not an element,
but only a derivation of the local algebras, `X ↦ [N_Λ, X]` for `X ∈ 𝔄(Z)`, `Z ⊆ Λ`. In a finite
system one can take one operator for all regions, `fun _ ↦ N`. -/
structure LocalBlockSplitting (𝔄 : LocalNet ℂ V A) (N : Finset V → A) (c : ℝ) (M : ℝ := 1) extends
    LocalSplitting 𝔄 c M where
  /-- The commutator equation. -/
  lie_prim : ∀ ⦃Z Λ : Finset V⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z → ⁅prim Z X, N Λ⁆ = diag Z X - X

/-- **A local solution of the commutator equation** `[𝒮(X), N] = 𝒟(X) - X`, `[N, 𝒟(X)] = 0`: the
block-diagonal elements are those that commute with `N`. For a generator with a periodic evolution
the maps are averages over a period, with `c = π / 2`; for a generator whose spectrum has a gap they
are averages with a weight. Source: arXiv:1509.05386, lines 1256–1284. -/
structure CommutatorSolution (𝔄 : LocalNet ℂ V A) (N : Finset V → A) (c : ℝ) (M : ℝ := 1) extends
    LocalBlockSplitting 𝔄 N c M where
  /-- `𝒟(X)` commutes with `N`. -/
  commute_diag : ∀ ⦃Z Λ : Finset V⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z → Commute (N Λ) (diag Z X)

namespace LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {c M : ℝ} (C : LocalSplitting 𝔄 c M)

/-! ### The recursion -/

/-- The generator `S = λ⁻¹ 𝒮(V)` of a rotation, term by term. -/
noncomputable def gen (lam : ℝ) (Ψ : Finset V → A) : Finset V → A :=
  fun Z ↦ lam⁻¹ • C.prim Z (Ψ Z)

/-- The coefficients `1 / m! - 1 / (m + 1)!`. -/
noncomputable def gapCoeff (m : ℕ) : ℝ := (m.factorial : ℝ)⁻¹ - ((m + 1).factorial : ℝ)⁻¹

/-- **The new terms after a rotation**: with `Q = λ⁻¹ 𝒮(V)`,
`W = (e^Q D e^{-Q} - D) + Σ_m (1 / m! - 1 / (m + 1)!) ad_Q^m V`. Source: arXiv:1509.05386,
`def: wk`, line 974. -/
noncomputable def newTerms (lam : ℝ) (D Ψ : Finset V → A) : Finset V → A :=
  (conjPot (C.gen lam Ψ) D - D) + adSeries gapCoeff (C.gen lam Ψ) Ψ

/-- The pair `(D_n, V_n)`. Source: arXiv:1509.05386, `eq: dep on w`, line 970. -/
noncomputable def pairPot (lam : ℝ) (H : Finset V → A) : ℕ → (Finset V → A) × (Finset V → A)
  | 0 => (fun Z ↦ C.diag Z (H Z), fun Z ↦ H Z - C.diag Z (H Z))
  | n + 1 =>
    let W := C.newTerms lam (pairPot lam H n).1 (pairPot lam H n).2
    ((pairPot lam H n).1 + fun Z ↦ C.diag Z (W Z), fun Z ↦ W Z - C.diag Z (W Z))

/-- `D_n`, the part of the transformed Hamiltonian that commutes with `N`. -/
noncomputable def diagPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  (C.pairPot lam H n).1

/-- `V_n`, the remaining part of the transformed Hamiltonian. -/
noncomputable def offDiagPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  (C.pairPot lam H n).2

/-- `S_n = λ⁻¹ 𝒮(V_n)`, the generator of the rotation at step `n`. -/
noncomputable def genPot (lam : ℝ) (H : Finset V → A) (n : ℕ) : Finset V → A :=
  C.gen lam (C.offDiagPot lam H n)

/-- **The transformation in the finite region `Λ`**: `Y_n = e^{S_{n-1}} ⋯ e^{S_0}`, with the
operators `(S_j)_Λ` of the generators. -/
noncomputable def rotationOn (lam : ℝ) (H : Finset V → A) (Λ : Finset V) : ℕ → A
  | 0 => 1
  | n + 1 => exp (totalOn Λ (C.genPot lam H n)) * rotationOn lam H Λ n

/-- The inverse `Y_n⁻¹ = e^{-S_0} ⋯ e^{-S_{n-1}}` in the region `Λ`. -/
noncomputable def rotationInvOn (lam : ℝ) (H : Finset V → A) (Λ : Finset V) : ℕ → A
  | 0 => 1
  | n + 1 => rotationInvOn lam H Λ n * exp (-totalOn Λ (C.genPot lam H n))

/-- The transformation of a finite system. -/
noncomputable abbrev rotation [Fintype V] (lam : ℝ) (H : Finset V → A) (n : ℕ) : A :=
  C.rotationOn lam H univ n

/-- The inverse of the transformation of a finite system. -/
noncomputable abbrev rotationInv [Fintype V] (lam : ℝ) (H : Finset V → A) (n : ℕ) : A :=
  C.rotationInvOn lam H univ n

/-- The potential of `Y_n Φ Y_n⁻¹`. -/
noncomputable def conjRotation (lam : ℝ) (H Φ : Finset V → A) : ℕ → (Finset V → A)
  | 0 => Φ
  | n + 1 => conjPot (C.genPot lam H n) (conjRotation lam H Φ n)

variable {lam : ℝ} {H Φ : Finset V → A}

theorem diagPot_zero (Z : Finset V) : C.diagPot lam H 0 Z = C.diag Z (H Z) := rfl

theorem offDiagPot_zero (Z : Finset V) : C.offDiagPot lam H 0 Z = H Z - C.diag Z (H Z) := rfl

theorem diagPot_zero_add : C.diagPot lam H 0 + C.offDiagPot lam H 0 = H := by
  funext Z
  simp [diagPot_zero, offDiagPot_zero]

theorem diagPot_succ (n : ℕ) : C.diagPot lam H (n + 1) = C.diagPot lam H n +
    fun Z ↦ C.diag Z (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) := rfl

theorem offDiagPot_succ (n : ℕ) : C.offDiagPot lam H (n + 1) =
    fun Z ↦ C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z -
      C.diag Z (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) := rfl

/-- `V_n` has no part in the range of `𝒟`. -/
theorem diag_offDiagPot (n : ℕ) (Z : Finset V) : C.diag Z (C.offDiagPot lam H n Z) = 0 := by
  cases n with
  | zero => rw [offDiagPot_zero, map_sub, C.diag_diag, sub_self]
  | succ n => rw [offDiagPot_succ, map_sub, C.diag_diag, sub_self]

/-- `D_n` lies in the range of `𝒟`, term by term. -/
theorem diag_diagPot (n : ℕ) (Z : Finset V) :
    C.diag Z (C.diagPot lam H n Z) = C.diagPot lam H n Z := by
  induction n with
  | zero => rw [diagPot_zero, C.diag_diag]
  | succ n ih => rw [diagPot_succ, Pi.add_apply, map_add, ih, C.diag_diag]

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
theorem diagPot_empty (n : ℕ) : C.diagPot lam H n ∅ = C.diag ∅ (H ∅) := by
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

omit [CompleteSpace A] [DecidableEq V] in
theorem isLocal_gen {Ψ : Finset V → A} (hΨ : IsLocal 𝔄 Ψ) : IsLocal 𝔄 (C.gen lam Ψ) := fun Z ↦ by
  rw [gen, ← Complex.coe_smul]
  exact (𝔄.region Z).smul_mem (C.prim_mem (hΨ Z)) _

variable (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl

theorem isLocal_newTerms {D Ψ : Finset V → A} (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) :
    IsLocal 𝔄 (C.newTerms lam D Ψ) :=
  (((C.isLocal_gen hΨ).conjPot hcl hD).sub hD).add
    ((C.isLocal_gen hΨ).adSeries hcl abs_gapCoeff_le hΨ)

include hH

theorem isLocal_pairPot (n : ℕ) :
    IsLocal 𝔄 (C.diagPot lam H n) ∧ IsLocal 𝔄 (C.offDiagPot lam H n) := by
  induction n with
  | zero => exact ⟨fun Z ↦ C.diag_mem (hH Z), fun Z ↦ sub_mem (hH Z) (C.diag_mem (hH Z))⟩
  | succ n ih =>
    have hW := C.isLocal_newTerms (lam := lam) hcl ih.1 ih.2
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

/-- `conjRotation` is the potential of `Y_n Φ Y_n⁻¹`, in every finite region. -/
theorem totalOn_conjRotation (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) (n : ℕ) :
    totalOn Λ (C.conjRotation lam H Φ n) =
      C.rotationOn lam H Λ n * totalOn Λ Φ * C.rotationInvOn lam H Λ n := by
  induction n with
  | zero => simp [conjRotation, rotationOn, rotationInvOn]
  | succ n ih =>
    rw [conjRotation, totalOn_conjPot (C.isLocal_genPot hcl hH n)
      (C.isLocal_conjRotation hcl hH hΦ n), ih, rotationOn, rotationInvOn]
    simp only [mul_assoc]

theorem total_conjRotation [Fintype V] (hΦ : IsLocal 𝔄 Φ) (n : ℕ) :
    total (C.conjRotation lam H Φ n) =
      C.rotation lam H n * total Φ * C.rotationInv lam H n := by
  simpa only [totalOn_univ] using C.totalOn_conjRotation (lam := lam) hcl hH hΦ univ n

/-- **The terms of one rotation**, in every finite region:
`D_{n+1} + V_{n+1} = e^S (D_n + V_n) e^{-S} - Σ_m ad_S^m V_n / (m + 1)!`. The last sum is what the
rotation of the leading term, or the derivative of `e^S` in time, contributes. Source:
arXiv:1509.05386, `def: wk`, line 974. -/
theorem totalOn_diagPot_add_offDiagPot_succ (Λ : Finset V) (n : ℕ) :
    totalOn Λ (C.diagPot lam H (n + 1)) + totalOn Λ (C.offDiagPot lam H (n + 1)) =
      exp (totalOn Λ (C.genPot lam H n)) *
          (totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n)) *
          exp (-totalOn Λ (C.genPot lam H n)) -
        totalOn Λ (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) (C.genPot lam H n)
          (C.offDiagPot lam H n)) := by
  set D := C.diagPot lam H n with hD
  set Ψ := C.offDiagPot lam H n with hΨ
  set Q := C.genPot lam H n with hQ
  have hDl := C.isLocal_diagPot (lam := lam) hcl hH n
  have hΨl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have hQl := C.isLocal_genPot (lam := lam) hcl hH n
  have hW : totalOn Λ (C.diagPot lam H (n + 1)) + totalOn Λ (C.offDiagPot lam H (n + 1)) =
      totalOn Λ D + totalOn Λ (C.newTerms lam D Ψ) := by
    rw [diagPot_succ, offDiagPot_succ]
    simp only [totalOn, Pi.add_apply, sum_add_distrib, sum_sub_distrib]
    abel
  have hgap : adSeries gapCoeff Q Ψ =
      conjPot Q Ψ - adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ :=
    (adSeries_sub abs_inv_factorial_le abs_inv_factorial_succ_le Q Ψ).symm
  have hW' : totalOn Λ (C.newTerms lam D Ψ) =
      exp (totalOn Λ Q) * totalOn Λ D * exp (-totalOn Λ Q) - totalOn Λ D +
        (exp (totalOn Λ Q) * totalOn Λ Ψ * exp (-totalOn Λ Q) -
          totalOn Λ (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ)) := by
    have h1 := congrArg (totalOn Λ) hgap
    rw [totalOn_sub, totalOn_conjPot hQl hΨl] at h1
    rw [newTerms, totalOn_add, totalOn_sub, ← h1]
    exact congrArg (· - totalOn Λ D + _) (totalOn_conjPot hQl hDl Λ)
  rw [hW, hW', mul_add, add_mul]
  abel

end Local

/-- `Y_n⁻¹ Y_n = 1`. -/
theorem rotationInvOn_mul_rotationOn [CompleteSpace A] (Λ : Finset V) (n : ℕ) :
    C.rotationInvOn lam H Λ n * C.rotationOn lam H Λ n = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n with
  | zero => simp [rotationOn, rotationInvOn]
  | succ n ih =>
    have h : exp (-totalOn Λ (C.genPot lam H n)) * exp (totalOn Λ (C.genPot lam H n)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
    rw [rotationOn, rotationInvOn, mul_assoc, ← mul_assoc (exp (-_)), h, one_mul, ih]

/-- `Y_n Y_n⁻¹ = 1`. -/
theorem rotationOn_mul_rotationInvOn [CompleteSpace A] (Λ : Finset V) (n : ℕ) :
    C.rotationOn lam H Λ n * C.rotationInvOn lam H Λ n = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n with
  | zero => simp [rotationOn, rotationInvOn]
  | succ n ih =>
    have h : exp (totalOn Λ (C.genPot lam H n)) * exp (-totalOn Λ (C.genPot lam H n)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
    rw [rotationOn, rotationInvOn, mul_assoc, ← mul_assoc (rotationOn _ _ _ _ _), ih, one_mul, h]

/-! ### The bounds -/

section Bounds

variable [CompleteSpace A] {u : Finset V → ℝ}

/-- The factor `μ = 4 c e^{-κ'} / (λ (κ - κ'))` of a step from the decay rate `κ` to `κ'`. -/
noncomputable def stepRate (c lam κ κ' : ℝ) : ℝ :=
  4 * c * Real.exp (-κ') / (lam * (κ - κ'))

theorem stepRate_nonneg (hc : 0 ≤ c) (hl : 0 < lam) {κ κ' : ℝ} (h : κ' < κ) :
    0 ≤ stepRate c lam κ κ' := by
  have : 0 < κ - κ' := sub_pos.mpr h
  unfold stepRate
  positivity

omit [CompleteSpace A] [DecidableEq V] in
include C in
theorem bound_nonneg : 0 ≤ M * c :=
  mul_nonneg (zero_le_one.trans C.one_le) C.nonneg

omit [CompleteSpace A] [DecidableEq V] in
theorem stepRate_mul (c lam κ κ' : ℝ) : stepRate (M * c) lam κ κ' = M * stepRate c lam κ κ' := by
  rw [stepRate, stepRate]
  ring

omit [CompleteSpace A] in
theorem normLE_gen (hl : 0 < lam) {κ v : ℝ} {Ψ : Finset V → A} (hΨ : NormLE κ Ψ v u)
    (hu : IsWeight u) : NormLE κ (C.gen lam Ψ) (lam⁻¹ * c * v) u := by
  have hl' : 0 ≤ lam⁻¹ := (inv_pos.mpr hl).le
  refine hΨ.of_norm_le_mul (mul_nonneg hl' C.nonneg) hu fun Z ↦ ?_
  rw [gen, norm_smul, Real.norm_of_nonneg hl', mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.norm_prim_le _ _) hl'

omit [CompleteSpace A] in
theorem localNorm_gen_le (hl : 0 < lam) (κ : ℝ) (Ψ : Finset V → A)
    (hu : IsWeight u := by region_weight) (hΨ : HasFiniteNorm κ Ψ u := by finite_norm) :
    localNorm κ (C.gen lam Ψ) u ≤ lam⁻¹ * c * localNorm κ Ψ u :=
  (C.normLE_gen hl (hΨ.normLE hu) hu).localNorm_le
    (mul_nonneg (mul_nonneg (inv_pos.mpr hl).le C.nonneg) (localNorm_nonneg _ _ hu)) hu

theorem rate_gen_eq (c lam κ κ' v : ℝ) :
    4 * Real.exp (-κ') * (lam⁻¹ * c * v) / (κ - κ') = stepRate c lam κ κ' * v := by
  rw [stepRate, mul_comm lam, ← div_div]
  ring

theorem div_one_sub_le {ρ r : ℝ} (hρ : 0 < ρ) (hr0 : 0 ≤ r) (hr : (2 + ρ) * r ≤ ρ) :
    r < 1 ∧ r / (1 - r) ≤ (2 + ρ) / 2 * r := by
  have hr1 : r < 1 := by nlinarith
  refine ⟨hr1, ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hr1)]
  nlinarith

/-- **The new terms of one step**: with `μ = 4 c e^{-κ'} / (λ (κ - κ'))`,
`‖D‖_κ + ‖V‖_κ ≤ E` and `(2 + ρ) μ E ≤ ρ`, `‖W‖_{κ'} ≤ (1 + ρ / 2) μ ‖V‖_κ E`. Source, with
other constants: arXiv:1509.05386, line 1018. -/
theorem normLE_newTerms (hl : 0 < lam) {κ κ' ρ E d v : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ)
    (hρ : 0 < ρ) {D Ψ : Finset V → A} (hD : NormLE κ D d u) (hΨ : NormLE κ Ψ v u)
    (hu : IsWeight u) (hE : d + v ≤ E) (hμ : (2 + ρ) * stepRate c lam κ κ' * E ≤ ρ) :
    NormLE κ' (C.newTerms lam D Ψ) ((2 + ρ) / 2 * stepRate c lam κ κ' * v * E) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  set μ := stepRate c lam κ κ' with hμdef
  have hμ0 : 0 ≤ μ := stepRate_nonneg C.nonneg hl h
  have hD0 := hD.nonneg
  have hΨ0 := hΨ.nonneg
  have hr := (rate_gen_eq c lam κ κ' v).le
  rw [← hμdef] at hr
  set r := μ * v with hrdef
  have hr0 : 0 ≤ r := mul_nonneg hμ0 hΨ0
  have hr1 : r ≤ μ * E := mul_le_mul_of_nonneg_left (by linarith) hμ0
  have hr2 : (2 + ρ) * r ≤ ρ := by nlinarith
  obtain ⟨hr3, hfac⟩ := div_one_sub_le hρ hr0 hr2
  have hQ := C.normLE_gen hl hΨ hu
  refine ((hQ.conjPot_sub hD hu hκ' h hr hr3).add
    (NormLE.adSeries abs_gapCoeff_le gapCoeff_zero hQ hΨ hu hκ' h hr hr3) hu).mono ?_
  calc _ = r / (1 - r) * (d + v) := by ring
    _ ≤ (2 + ρ) / 2 * r * E := by gcongr
    _ = _ := by rw [hrdef]; ring

/-- **The hypotheses on the decay rates for `n` steps**: `κ_0 > κ_1 > … > κ_n ≥ 0`, a contraction
factor `0 < ρ ≤ 2 / 3`, a bound `‖D₀‖_{κ_0} + ‖V₀‖_{κ_0} ≤ E`, and `(2 + ρ) μ_j E ≤ ρ` for
`j < n`, with `μ_j = 4 M c e^{-κ_{j+1}} / (λ (κ_j - κ_{j+1}))`. Source, for a particular sequence:
arXiv:1509.05386, `eq: condition to continue`, line 1036. -/
structure Schedule (H : Finset V → A) (lam : ℝ) (κ : ℕ → ℝ) (ρ E : ℝ) (n : ℕ)
    (u : Finset V → ℝ := 1) : Prop where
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
  /-- The weight is submultiplicative. -/
  weight : IsWeight u
  /-- The norm of `D₀` is finite. -/
  finite_diag : HasFiniteNorm (κ 0) (C.diagPot lam H 0) u
  /-- The norm of `V₀` is finite. -/
  finite_offDiag : HasFiniteNorm (κ 0) (C.offDiagPot lam H 0) u
  /-- The initial strength. -/
  norm_le : localNorm (κ 0) (C.diagPot lam H 0) u + localNorm (κ 0) (C.offDiagPot lam H 0) u ≤ E
  /-- The coupling is strong enough for every step. -/
  step_le : ∀ j < n, (2 + ρ) * stepRate (M * c) lam (κ j) (κ (j + 1)) * E ≤ ρ

variable {C} {κ : ℕ → ℝ} {ρ E : ℝ} {n : ℕ}

/-- The size `e_j = (1 + ρ / 2) μ_j ‖V_j‖_{κ_j}` of the rotation at step `j`. -/
noncomputable def rotationSize (C : LocalSplitting 𝔄 c M) (lam : ℝ) (H : Finset V → A)
    (κ : ℕ → ℝ) (ρ : ℝ) (j : ℕ) (u : Finset V → ℝ := 1) : ℝ :=
  (2 + ρ) / 2 * stepRate (M * c) lam (κ j) (κ (j + 1)) * localNorm (κ j) (C.offDiagPot lam H j) u

namespace Schedule

variable (hS : C.Schedule H lam κ ρ E n u)
include hS

omit [CompleteSpace A] in
theorem nonneg : 0 ≤ E :=
  (add_nonneg (localNorm_nonneg _ _ hS.weight) (localNorm_nonneg _ _ hS.weight)).trans hS.norm_le

omit [CompleteSpace A] in
theorem mono {m : ℕ} (hm : m ≤ n) : C.Schedule H lam κ ρ E m u where
  lam_pos := hS.lam_pos
  rate_nonneg j hj := hS.rate_nonneg j (hj.trans_le hm)
  rate_lt j hj := hS.rate_lt j (hj.trans_le hm)
  factor_pos := hS.factor_pos
  factor_le := hS.factor_le
  weight := hS.weight
  finite_diag := hS.finite_diag
  finite_offDiag := hS.finite_offDiag
  norm_le := hS.norm_le
  step_le j hj := hS.step_le j (hj.trans_le hm)

omit [CompleteSpace A] in
theorem rotationSize_nonneg {j : ℕ} (hj : j < n) : 0 ≤ C.rotationSize lam H κ ρ j u := by
  have h1 := stepRate_nonneg C.bound_nonneg hS.lam_pos (hS.rate_lt j hj)
  have h2 := localNorm_nonneg (κ j) (C.offDiagPot lam H j) hS.weight
  have h3 := hS.factor_pos
  unfold rotationSize
  positivity

/-- One step of the induction. -/
theorem step {j : ℕ} (hj : j < n) (hD : HasFiniteNorm (κ j) (C.diagPot lam H j) u)
    (hV : HasFiniteNorm (κ j) (C.offDiagPot lam H j) u)
    (hE : localNorm (κ j) (C.diagPot lam H j) u + localNorm (κ j) (C.offDiagPot lam H j) u ≤ E) :
    NormLE (κ (j + 1)) (C.diagPot lam H (j + 1) - C.diagPot lam H j)
        (C.rotationSize lam H κ ρ j u * E) u ∧
      NormLE (κ (j + 1)) (C.offDiagPot lam H (j + 1))
        (2 * (C.rotationSize lam H κ ρ j u * E)) u := by
  have hu := hS.weight
  have hM := C.one_le
  have hμ := stepRate_mul (M := M) c lam (κ j) (κ (j + 1))
  have hμ0 := stepRate_nonneg C.nonneg hS.lam_pos (hS.rate_lt j hj)
  have hE0 := hS.nonneg
  have hρ := hS.factor_pos
  have hv := localNorm_nonneg (κ j) (C.offDiagPot lam H j) hu
  have hW := C.normLE_newTerms hS.lam_pos (hS.rate_nonneg j hj) (hS.rate_lt j hj)
    hS.factor_pos (hD.normLE hu) (hV.normLE hu) hu hE (by
      refine le_trans ?_ (hS.step_le j hj)
      rw [hμ]
      gcongr
      exact le_mul_of_one_le_left hμ0 hM)
  set w := (2 + ρ) / 2 * stepRate c lam (κ j) (κ (j + 1)) *
    localNorm (κ j) (C.offDiagPot lam H j) u * E with hw
  have hw0 : 0 ≤ w := by positivity
  have he : C.rotationSize lam H κ ρ j u * E = M * w := by
    rw [rotationSize, hμ, hw]
    ring
  have hd := hW.of_norm_le_mul (zero_le_one.trans hM) hu fun Z ↦ C.norm_diag_le Z _
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [diagPot_succ, add_sub_cancel_left]
    exact hd
  · rw [offDiagPot_succ]
    exact (hW.sub hd hu).mono (by nlinarith)

/-- **The norms of `D_j` and `V_j` are finite**, with `‖D_j‖ + ‖V_j‖ ≤ E`. -/
theorem finite_and_strength_le {j : ℕ} (hj : j ≤ n) :
    HasFiniteNorm (κ j) (C.diagPot lam H j) u ∧ HasFiniteNorm (κ j) (C.offDiagPot lam H j) u ∧
      localNorm (κ j) (C.diagPot lam H j) u + localNorm (κ j) (C.offDiagPot lam H j) u ≤ E := by
  have hu := hS.weight
  induction j with
  | zero => exact ⟨hS.finite_diag, hS.finite_offDiag, hS.norm_le⟩
  | succ j ih =>
    obtain ⟨hD, hV, hE⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨h1, h2⟩ := hS.step hj hD hV hE
    have h0 := mul_nonneg (hS.rotationSize_nonneg hj) hS.nonneg
    have h3 : NormLE (κ (j + 1)) (C.diagPot lam H (j + 1))
        (localNorm (κ j) (C.diagPot lam H j) u + C.rotationSize lam H κ ρ j u * E) u := by
      have h4 := ((hD.normLE hu).mono_rate hu (hS.rate_lt j hj).le).add h1 hu
      rwa [add_sub_cancel] at h4
    refine ⟨h3.hasFiniteNorm, h2.hasFiniteNorm, ?_⟩
    have h3' := h3.localNorm_le (add_nonneg (localNorm_nonneg _ _ hu) h0) hu
    have h2' := h2.localNorm_le (by linarith) hu
    have h5 := hS.step_le j hj
    have h6 := localNorm_nonneg (κ j) (C.offDiagPot lam H j) hu
    have h7 : 3 * (C.rotationSize lam H κ ρ j u * E) ≤
        localNorm (κ j) (C.offDiagPot lam H j) u := by
      have h8 : C.rotationSize lam H κ ρ j u * E = 1 / 2 *
          ((2 + ρ) * stepRate (M * c) lam (κ j) (κ (j + 1)) * E) *
            localNorm (κ j) (C.offDiagPot lam H j) u := by
        rw [rotationSize]
        ring
      rw [h8]
      have h9 := hS.factor_le
      nlinarith
    linarith

/-- The norm of `D_j` is finite. -/
theorem finite_diagPot {j : ℕ} (hj : j ≤ n) : HasFiniteNorm (κ j) (C.diagPot lam H j) u :=
  (hS.finite_and_strength_le hj).1

/-- The norm of `V_j` is finite. -/
theorem finite_offDiagPot {j : ℕ} (hj : j ≤ n) : HasFiniteNorm (κ j) (C.offDiagPot lam H j) u :=
  (hS.finite_and_strength_le hj).2.1

theorem strength_le {j : ℕ} (hj : j ≤ n) :
    localNorm (κ j) (C.diagPot lam H j) u + localNorm (κ j) (C.offDiagPot lam H j) u ≤ E :=
  (hS.finite_and_strength_le hj).2.2

theorem step' {j : ℕ} (hj : j < n) :
    NormLE (κ (j + 1)) (C.diagPot lam H (j + 1) - C.diagPot lam H j)
        (C.rotationSize lam H κ ρ j u * E) u ∧
      localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) u ≤
        2 * (C.rotationSize lam H κ ρ j u * E) := by
  obtain ⟨h1, h2⟩ := hS.step hj (hS.finite_diagPot hj.le) (hS.finite_offDiagPot hj.le)
    (hS.strength_le hj.le)
  exact ⟨h1, h2.localNorm_le (mul_nonneg zero_le_two
    (mul_nonneg (hS.rotationSize_nonneg hj) hS.nonneg)) hS.weight⟩

/-- `‖V_{j+1}‖_{κ_{j+1}} ≤ (2 + ρ) μ_j E ‖V_j‖_{κ_j}`. -/
theorem localNorm_offDiagPot_succ_le {j : ℕ} (hj : j < n) :
    localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) u ≤
      (2 + ρ) * stepRate (M * c) lam (κ j) (κ (j + 1)) * E *
        localNorm (κ j) (C.offDiagPot lam H j) u := by
  refine (hS.step' hj).2.trans_eq ?_
  rw [rotationSize]
  ring

/-- The rotations become smaller geometrically: `e_j ≤ ρ^j e_0`. -/
theorem rotationSize_le {j : ℕ} (hj : j < n) :
    C.rotationSize lam H κ ρ j u ≤ ρ ^ j * C.rotationSize lam H κ ρ 0 u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := Nat.lt_of_succ_lt hj
    have h1 := (hS.step' hj').2
    have h2 := stepRate_nonneg C.bound_nonneg hS.lam_pos (hS.rate_lt _ hj)
    have h3 := hS.step_le _ hj
    have h4 := hS.rotationSize_nonneg hj'
    have hρ := hS.factor_pos
    calc C.rotationSize lam H κ ρ (j + 1) u
        ≤ (2 + ρ) / 2 * stepRate (M * c) lam (κ (j + 1)) (κ (j + 1 + 1)) *
            (2 * (C.rotationSize lam H κ ρ j u * E)) := by
          rw [rotationSize]
          gcongr
      _ = (2 + ρ) * stepRate (M * c) lam (κ (j + 1)) (κ (j + 1 + 1)) * E *
            C.rotationSize lam H κ ρ j u := by ring
      _ ≤ ρ * (ρ ^ j * C.rotationSize lam H κ ρ 0 u) := by
          gcongr
          exact ih hj'
      _ = _ := by ring

/-- The sum of the sizes of the rotations is at most `η = e_0 / (1 - ρ)`. -/
theorem sum_rotationSize_le (hn : 0 < n) :
    ∑ j ∈ range n, C.rotationSize lam H κ ρ j u ≤ C.rotationSize lam H κ ρ 0 u / (1 - ρ) := by
  have hρ := hS.factor_pos
  have hρ1 : ρ < 1 := by linarith [hS.factor_le]
  have h0 := hS.rotationSize_nonneg hn
  calc _ ≤ ∑ j ∈ range n, ρ ^ j * C.rotationSize lam H κ ρ 0 u :=
        sum_le_sum fun j hj ↦ hS.rotationSize_le (mem_range.mp hj)
    _ = (∑ j ∈ range n, ρ ^ j) * C.rotationSize lam H κ ρ 0 u := (sum_mul _ _ _).symm
    _ ≤ (1 - ρ)⁻¹ * C.rotationSize lam H κ ρ 0 u := by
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
`ρ = 2 / 3` and other conditions: arXiv:1509.05386, `eq: diff d hatd static`, line 806. -/
theorem localNorm_offDiagPot_le {j : ℕ} (hj : j ≤ n) :
    localNorm (κ j) (C.offDiagPot lam H j) u ≤
      ρ ^ j * localNorm (κ 0) (C.offDiagPot lam H 0) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hS.localNorm_offDiagPot_succ_le hj
    have h2 := hS.step_le j hj
    have h3 := localNorm_nonneg (κ j) (C.offDiagPot lam H j) hS.weight
    have hρ := hS.factor_pos
    calc _ ≤ ρ * localNorm (κ j) (C.offDiagPot lam H j) u := h1.trans (by gcongr)
      _ ≤ ρ * (ρ ^ j * localNorm (κ 0) (C.offDiagPot lam H 0) u) := by
          gcongr
          exact ih (Nat.le_of_succ_le hj)
      _ = _ := by ring

/-- The remainder after at least one step carries in addition the small factor `e_0` of the first
rotation: `‖V_{j+1}‖_{κ_{j+1}} ≤ 2 ρ^j e_0 E`. -/
theorem localNorm_offDiagPot_succ_le' {j : ℕ} (hj : j < n) :
    localNorm (κ (j + 1)) (C.offDiagPot lam H (j + 1)) u ≤
      2 * (ρ ^ j * C.rotationSize lam H κ ρ 0 u * E) := by
  have h1 := (hS.step' hj).2
  have h2 := hS.rotationSize_le hj
  have h3 := hS.nonneg
  exact h1.trans (by gcongr)

/-- **The effective Hamiltonian is close to the diagonal part of the original one**:
`‖D_n - D₀‖_{κ_n} ≤ η E` with `η = e_0 / (1 - ρ)`. Source, with an unspecified constant:
arXiv:1509.05386, `eq: diff d hatd static`, line 806. -/
theorem normLE_diagPot_sub (hn : 0 < n) :
    NormLE (κ n) (C.diagPot lam H n - C.diagPot lam H 0)
      (C.rotationSize lam H κ ρ 0 u / (1 - ρ) * E) u := by
  have hu := hS.weight
  have h : ∀ j ≤ n, NormLE (κ j) (C.diagPot lam H j - C.diagPot lam H 0)
      ((∑ i ∈ range j, C.rotationSize lam H κ ρ i u) * E) u := by
    intro j
    induction j with
    | zero => simpa using NormLE.zero _ _
    | succ j ih =>
      intro hj
      have h3 := (hS.step' hj).1.add
        ((ih (Nat.le_of_succ_le hj)).mono_rate hu (hS.rate_lt j hj).le) hu
      rw [sub_add_sub_cancel] at h3
      rw [sum_range_succ, add_mul]
      exact h3.mono (add_comm _ _).le
  exact (h n le_rfl).mono (mul_le_mul_of_nonneg_right (hS.sum_rotationSize_le hn) hS.nonneg)

/-- **The transformation is close to the identity on potentials**: for every potential `Φ`,
`‖Y_n Φ Y_n⁻¹ - Φ‖_{κ_n} ≤ (e^η - 1) ‖Φ‖_{κ_0}` with `η = e_0 / (1 - ρ)`. Source, with an
unspecified constant: arXiv:1509.05386, item 3 of `thm: mainstatic`, line 808. -/
theorem normLE_conjRotation_sub (hn : 0 < n) {p : ℝ} (hΦ : NormLE (κ 0) Φ p u) :
    NormLE (κ n) (C.conjRotation lam H Φ n - Φ)
      ((Real.exp (C.rotationSize lam H κ ρ 0 u / (1 - ρ)) - 1) * p) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  have hu := hS.weight
  have hΦ0 := hΦ.nonneg
  have h : ∀ j ≤ n, NormLE (κ j) (C.conjRotation lam H Φ j - Φ)
      ((Real.exp (∑ i ∈ range j, C.rotationSize lam H κ ρ i u) - 1) * p) u := by
    intro j
    induction j with
    | zero => simpa [conjRotation] using NormLE.zero _ _
    | succ j ih =>
      intro hj
      have hj' := Nat.le_of_succ_le hj
      have ih' := ih hj'
      set s := ∑ i ∈ range j, C.rotationSize lam H κ ρ i u with hs
      set e := C.rotationSize lam H κ ρ j u with he
      have he0 : 0 ≤ e := hS.rotationSize_nonneg hj
      have hκ := hS.rate_lt j hj
      have hμ0 := stepRate_nonneg C.bound_nonneg hS.lam_pos hκ
      have hV0 := localNorm_nonneg (κ j) (C.offDiagPot lam H j) hu
      have hVE : localNorm (κ j) (C.offDiagPot lam H j) u ≤ E := by
        linarith [hS.strength_le hj', localNorm_nonneg (κ j) (C.diagPot lam H j) hu]
      have hρ := hS.factor_pos
      have hr2 : (2 + ρ) * (stepRate (M * c) lam (κ j) (κ (j + 1)) *
          localNorm (κ j) (C.offDiagPot lam H j) u) ≤ ρ := by
        refine le_trans ?_ (hS.step_le j hj)
        rw [← mul_assoc]
        gcongr
      obtain ⟨h1, h2⟩ := div_one_sub_le hρ (mul_nonneg hμ0 hV0) hr2
      have h4 : NormLE (κ j) (C.conjRotation lam H Φ j) (Real.exp s * p) u := by
        have h5 := ih'.add (hΦ.mono_rate hu ((hS.mono hj').rate_anti (Nat.zero_le j))) hu
        rw [sub_add_cancel] at h5
        exact h5.mono (by linarith)
      have h5 : NormLE (κ (j + 1)) (C.conjRotation lam H Φ (j + 1) - C.conjRotation lam H Φ j)
          (e * (Real.exp s * p)) u := by
        have hgen := (C.normLE_gen hS.lam_pos ((hS.finite_offDiagPot hj').normLE hu) hu).mono
          (show _ ≤ lam⁻¹ * (M * c) * localNorm (κ j) (C.offDiagPot lam H j) u by
            have := (inv_pos.mpr hS.lam_pos).le
            gcongr
            exact le_mul_of_one_le_left C.nonneg C.one_le)
        refine (hgen.conjPot_sub h4
          hu (hS.rate_nonneg j hj) hκ (rate_gen_eq _ _ _ _ _).le h1).mono ?_
        have h7 : _ ≤ e := h2.trans_eq (by rw [he, rotationSize]; ring)
        gcongr
      have h6 := h5.add (ih'.mono_rate hu hκ.le) hu
      rw [sub_add_sub_cancel] at h6
      have h8 : e * Real.exp s + Real.exp s ≤ Real.exp (s + e) := by
        rw [Real.exp_add]
        nlinarith [Real.add_one_le_exp e, Real.exp_pos s]
      rw [sum_range_succ, ← hs, ← he]
      exact h6.mono (by nlinarith)
  refine (h n le_rfl).mono (mul_le_mul_of_nonneg_right ?_ hΦ0)
  gcongr
  exact hS.sum_rotationSize_le hn

end Schedule

end Bounds

end LocalSplitting

/-! ### The commutator equation -/

namespace LocalBlockSplitting

open LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ}
  (C : LocalBlockSplitting 𝔄 N c M) {lam : ℝ}
  {H : Finset V → A}

omit [DecidableEq V] in
theorem lie_totalOn_gen (hl : lam ≠ 0) {Ψ : Finset V → A} (hΨl : IsLocal 𝔄 Ψ)
    (hΨ : ∀ Z, C.diag Z (Ψ Z) = 0) (Λ : Finset V) :
    ⁅totalOn Λ (C.gen lam Ψ), lam • N Λ⁆ = -totalOn Λ Ψ := by
  have h : ∀ Z ∈ Λ.powerset, ⁅lam⁻¹ • C.prim Z (Ψ Z), lam • N Λ⁆ = -Ψ Z := fun Z hZ ↦ by
    have h1 := C.lie_prim (mem_powerset.mp hZ) (hΨl Z)
    rw [hΨ, zero_sub] at h1
    rw [← h1, Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm lam,
      inv_mul_cancel₀ hl, one_smul, one_smul]
  rw [totalOn, totalOn, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun Z hZ ↦ by rw [← h Z hZ, Ring.lie_def]; rfl

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl hH

/-- **One rotation**: `e^S (λ N + D + V) e^{-S} = λ N + D + W`, in every finite region. Source:
arXiv:1509.05386, lines 1264–1300. -/
theorem exp_conj_eq (hl : lam ≠ 0) (Λ : Finset V) (n : ℕ) :
    exp (totalOn Λ (C.genPot lam H n)) *
        (lam • N Λ + totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n)) *
        exp (-totalOn Λ (C.genPot lam H n)) =
      lam • N Λ + totalOn Λ (C.diagPot lam H (n + 1)) +
        totalOn Λ (C.offDiagPot lam H (n + 1)) := by
  set Ψ := C.offDiagPot lam H n with hΨ
  set Q := C.genPot lam H n with hQ
  have hΨl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have hQl := C.isLocal_genPot (lam := lam) hcl hH n
  -- the unperturbed part
  have hN : exp (totalOn Λ Q) * (lam • N Λ) * exp (-totalOn Λ Q) =
      lam • N Λ - totalOn Λ (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) Q Ψ) := by
    set T : A →L[ℝ] A :=
      ContinuousLinearMap.mul ℝ A (totalOn Λ Q) -
        (ContinuousLinearMap.mul ℝ A).flip (totalOn Λ Q)
    have hT : (⇑T : A → A) = fun Y ↦ ⁅totalOn Λ Q, Y⁆ := rfl
    have h1 := tsum_inv_factorial_eq_add T (lam • N Λ)
    have h2 : T (lam • N Λ) = -totalOn Λ Ψ :=
      C.lie_totalOn_gen hl hΨl (fun Z ↦ C.diag_offDiagPot n Z) Λ
    have h3 : ∀ m : ℕ, (⇑T)^[m] (-totalOn Λ Ψ) = -(⇑T)^[m] (totalOn Λ Ψ) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
    rw [exp_mul_mul_exp_neg_eq_tsum, ← hT, h1, h2,
      totalOn_adSeries abs_inv_factorial_succ_le hQl hΨl, ← hT]
    simp only [h3, smul_neg, tsum_neg]
    rw [sub_eq_add_neg]
  rw [add_assoc (lam • N Λ) (totalOn Λ (C.diagPot lam H (n + 1))),
    C.totalOn_diagPot_add_offDiagPot_succ hcl hH Λ n, add_assoc, mul_add, add_mul, hN]
  abel

/-- **The transformation at every order**: `Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n`, in every finite
region `Λ`, with potentials `D_n` and `V_n` that do not depend on `Λ`. Source: arXiv:1509.05386,
`thm: mainstatic`, lines 797–800. -/
theorem rotationOn_conj (hl : lam ≠ 0) (Λ : Finset V) (n : ℕ) :
    C.rotationOn lam H Λ n * (lam • N Λ + totalOn Λ H) * C.rotationInvOn lam H Λ n =
      lam • N Λ + totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n) := by
  induction n with
  | zero =>
    have h : totalOn Λ H = totalOn Λ (C.diagPot lam H 0) + totalOn Λ (C.offDiagPot lam H 0) := by
      rw [← totalOn_add, C.diagPot_zero_add]
    simp only [rotationOn, rotationInvOn, one_mul, mul_one, h, add_assoc]
  | succ n ih =>
    rw [← C.exp_conj_eq hcl hH hl Λ n, ← ih, rotationOn, rotationInvOn]
    simp only [mul_assoc]

/-- The transformation of a finite system. -/
theorem rotation_conj [Fintype V] (hl : lam ≠ 0) (n : ℕ) :
    C.rotation lam H n * (lam • N univ + total H) * C.rotationInv lam H n =
      lam • N univ + total (C.diagPot lam H n) + total (C.offDiagPot lam H n) := by
  simpa only [totalOn_univ] using C.rotationOn_conj hcl hH hl univ n

end LocalBlockSplitting

namespace CommutatorSolution

open LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ} (C : CommutatorSolution 𝔄 N c M)
  {lam : ℝ} {H : Finset V → A}

omit [DecidableEq V] in
/-- The elements of the range of `𝒟` commute with `N`. -/
theorem commute_of_diag_eq {Z Λ : Finset V} (hZ : Z ⊆ Λ) {X : A} (hX : X ∈ 𝔄.region Z)
    (h : C.diag Z X = X) : Commute (N Λ) X := by
  simpa only [h] using C.commute_diag hZ hX

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl hH

/-- **`D_n` commutes with `N`, term by term.** -/
theorem commute_diagPot (n : ℕ) {Z Λ : Finset V} (hZ : Z ⊆ Λ) :
    Commute (N Λ) (C.diagPot lam H n Z) :=
  C.commute_of_diag_eq hZ (C.isLocal_diagPot hcl hH n Z)
    (C.diag_diagPot n Z)

theorem commute_totalOn_diagPot (n : ℕ) (Λ : Finset V) :
    Commute (N Λ) (totalOn Λ (C.diagPot lam H n)) :=
  Commute.sum_right _ _ _ fun _ hZ ↦ C.commute_diagPot hcl hH n (mem_powerset.mp hZ)

theorem commute_total_diagPot [Fintype V] (n : ℕ) :
    Commute (N univ) (total (C.diagPot lam H n)) := by
  simpa only [totalOn_univ] using C.commute_totalOn_diagPot (lam := lam) hcl hH n univ

end CommutatorSolution

end ManyBody
