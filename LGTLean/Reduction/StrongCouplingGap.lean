/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalShiftSystem

/-!
# The gap at strong coupling

Let `H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on the functions of `l ∈ G^E`, `G` a commutative
group, and let `D` be a homomorphism on `G^E` that the shifts `w_k` do not change. Under the
conditions of `LGTLean/Reduction/StrongCoupling.lean` the Hamiltonian has a unique ground state
among the states with `D l = 0`, and the gap above it is at least the least value of

`Σ_{e : l_e ≠ 0} (φ(l_e) - 4 e n c)`   over the `l ≠ 0` with `D l = 0`

(`LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn`). The bound depends neither on the number
of variables nor on a truncation of `G`.

This is the case of constant coefficients of the theorem on systems of local shifts,
`LGT.FluxTail.IsLocalShiftSystem.exists_isGappedGroundStateOn`.

The bounds are the library's own. The statements mention no gauge theory; the file moves to QICLean
with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn` — **the ground state is unique, with a
  gap**, uniformly in the volume and without truncation.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter ClusterAlgebra

namespace FluxTail

variable {E G K H : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  [AddCommGroup H] {R : Finset G} {𝓗 : HopData (E → G) K} {φ : G → ℝ} {c Δ m : ℝ} {w : K → E → G}
  {D : (E → G) →+ H} {n k₀ : ℕ}

omit [DecidableEq E] in
/-- **The mass gap at strong coupling.** Let `D` be a homomorphism that the shifts `w_k` do not
change, `φ(0) = 0` and `φ ≥ Δ` off zero, let every shift change at most `k₀` of the variables and
every variable be changed by at most `n` of the shifts, and `4 (k₀ + 2) e n c < Δ`. Let `m > 0` be a
lower bound of `Σ_{e : x_e ≠ 0} (φ(x_e) - 4 e n c)` over the `x ≠ 0` with `D x = 0`. Then the
Hamiltonian has a ground state in the sector `D x = 0` with the gap `m`. -/
theorem IsFluxSystem.exists_isGappedGroundStateOn (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hD : ∀ k, D (w k) = 0) (hm0 : 0 < m)
    (hm : ∀ x, x ≠ 0 → D x = 0 →
      m ≤ ∑ e, if x e = 0 then 0 else φ (x e) - 4 * Real.exp 1 * n * c) :
    ∃ Ω, 𝓗.IsGappedGroundStateOn {x | D x = 0} Ω (𝓗.groundEnergy {x | D x = 0}) m := by
  classical
  have h0 : IsLocalShiftSystem 𝓗 {x | D x = 0} id (fun _ ↦ 1) (fun _ ↦ φ) 0 (fun x ↦ D x = 0)
      (fun _ _ ↦ ((-c : ℝ) : ℂ)) w (fun k ↦ univ.filter fun e ↦ w k e ≠ 0) (2 * c) :=
    { perm_mem := fun k x ↦ by
        change D (𝓗.perm k x) = 0 ↔ D x = 0
        rw [h.perm, map_add, hD, add_zero]
      injOn := Function.injective_id.injOn
      mem_iff := fun l ↦ ⟨fun hl ↦ ⟨l, hl, rfl⟩, fun ⟨_, hx, hxl⟩ ↦ hxl ▸ hx⟩
      zero_mem := _root_.map_zero D
      add_mem := fun x y _ hx hy ↦ by rw [map_add, hx, hy, add_zero]
      norm_phase := fun _ ↦ norm_one
      diag := fun x _ ↦ by rw [h.diag, zero_add]; rfl
      map_zero := fun _ ↦ hφ0
      coeff := fun k x _ ↦ by rw [h.coeff, one_mul, mul_one]
      perm := fun k x _ _ ↦ h.perm k x
      shift_mem := fun k x _ ↦ by rw [map_add, hD, add_zero]
      isLocal := fun _ _ _ _ ↦ rfl
      support := fun k i hi ↦ mem_filter.2 ⟨mem_univ _, hi⟩
      norm_le := fun _ _ ↦ by
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hc, two_mul] }
  refine h0.exists_isGappedGroundStateOn hd (by positivity) hΔ (fun x _ ↦ ?_) hk₀ hk
    (fun i ↦ by simpa using hn i) (lt_of_eq_of_lt (by ring) hsmall) hm0 fun x hx hx' ↦
      (hm x hx hx').trans_eq ?_
  · rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases he : x e = 0
    · simp [he, hφ0]
    · simpa [he] using hφ _ he
  · rw [card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases he : x e = 0
    · simp [he, hφ0]
    · simp only [he, ite_false, ne_eq, not_false_eq_true, ite_true, Nat.cast_one]
      ring

end FluxTail

end LGT
