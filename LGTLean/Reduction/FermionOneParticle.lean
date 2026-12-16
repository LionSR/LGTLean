/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

/-!
# Fermionic modes on a Hilbert space and the sector of one fermion

A family of fermionic modes on a complex inner product space `𝓗` is a family of annihilation
operators `c_a` with adjoints `c†_a` satisfying the canonical anticommutation relations
`{c_a, c_b} = 0` and `{c_a, c†_b} = δ_{ab}`. For a family of modes `m : X → ι` (one species of
fermions, the modes `m x` at the vertices `x`), the number of fermions of the species is
`N_m = Σ_x n_{m x}`, `n_a = c†_a c_a`.

This file proves the facts on the sector `N_m u = u` of one fermion of the species that make
the fermionic hops `c†_{m y} c_{m x}` act there as the hops of a single particle, with no sign
from the fermionic ordering:

* `N_m c_{m x} = c_{m x} (N_m - 1)`, so `c_{m x}` lowers the number by one, and two
  annihilations of the species vanish on the sector (`c_c_apply_of_count`);
* `c_{m z} c†_{m y} c_{m x} u = δ_{zy} c_{m x} u` on the sector (`c_cdag_c_apply_of_count`), from
  which the hops, the occupations and their products are computed as on one particle;
* bilinears `c†_a c_b` of modes of the species commute with `N_m`, and modes outside the species
  commute with it;
* a bilinear `c†_a c_b` commutes with the modes `c_d` for `d ≠ a` and `c†_d` for `d ≠ b`, so the
  hops of different species commute.

The positivity of `N_m` enters once: a vector with `N_m w = 0` is annihilated by every
`c_{m x}`, since `⟪w, N_m w⟫ = Σ_x ‖c_{m x} w‖²`.

This file states no gauge theory. It is stated here, beside its one application, the loop method
with fermionic ancillas of `LGT.LoopMethodFermion`, while its interface is settled; it belongs
with the many-body layers of QICLean.

Source: the canonical anticommutation relations of the fermionic ancillas of the loop method,
Zohar, Cirac and Reznik, arXiv:1303.5040v3 (`Gauge.tex`), lines 1042–1056 (two species `ψ`, `χ`
of fermions with hopping terms `ψ†_n U ψ_{n + k}`), and arXiv:1503.02312, lines 2367–2412.

## Main definitions

* `LGT.CARFamily` — fermionic modes on an inner product space.
* `LGT.CARFamily.reindex` — the modes along an injective relabelling.
* `LGT.CARFamily.number`, `LGT.CARFamily.count` — `n_a = c†_a c_a` and `N_m = Σ_x n_{m x}`.

## Main results

* `LGT.CARFamily.count_mul_c`, `LGT.CARFamily.count_mul_cdag` — `N_m` is lowered and raised.
* `LGT.CARFamily.commute_count_cdag_mul_c` — hops within the species conserve `N_m`.
* `LGT.CARFamily.commute_cdag_mul_c_c`, `LGT.CARFamily.commute_cdag_mul_c_cdag` — bilinears are
  even.
* `LGT.CARFamily.c_c_apply_of_count`, `LGT.CARFamily.c_cdag_c_apply_of_count`,
  `LGT.CARFamily.number_number_apply_of_count` — the sector of one fermion.
-/

namespace LGT

open scoped InnerProductSpace

/-- **Fermionic modes on a Hilbert space**: annihilation operators `c_a` and creation operators
`c†_a`, adjoint to each other, with the canonical anticommutation relations
`{c_a, c_b} = 0` and `{c_a, c†_b} = δ_{ab}`. Source: arXiv:1303.5040v3, lines 1042–1056 (the
fermionic species `ψ`, `χ` of the loop method). -/
structure CARFamily (ι 𝓗 : Type*) [DecidableEq ι] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] where
  /-- The annihilation operator `c_a`. -/
  c : ι → Module.End ℂ 𝓗
  /-- The creation operator `c†_a`. -/
  cdag : ι → Module.End ℂ 𝓗
  inner_c : ∀ a u w, ⟪c a u, w⟫_ℂ = ⟪u, cdag a w⟫_ℂ
  c_c : ∀ a b, c a * c b + c b * c a = 0
  c_cdag : ∀ a b, c a * cdag b + cdag b * c a = if a = b then 1 else 0

namespace CARFamily

variable {ι 𝓗 : Type*} [DecidableEq ι] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  (F : CARFamily ι 𝓗)

/-! ### The anticommutation relations -/

theorem inner_cdag (a : ι) (u w : 𝓗) : ⟪F.cdag a u, w⟫_ℂ = ⟪u, F.c a w⟫_ℂ := by
  rw [← inner_conj_symm, ← F.inner_c, inner_conj_symm]

/-- `{c†_a, c†_b} = 0`, the adjoint of `{c_b, c_a} = 0`. -/
theorem cdag_cdag (a b : ι) : F.cdag a * F.cdag b + F.cdag b * F.cdag a = 0 := by
  refine LinearMap.ext fun u ↦ ext_inner_right ℂ fun w ↦ ?_
  have h := congrArg (fun T : Module.End ℂ 𝓗 ↦ ⟪u, T w⟫_ℂ) (F.c_c b a)
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, inner_add_right,
    inner_zero_right] at h
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, inner_add_left,
    inner_zero_left, F.inner_cdag]
  exact h

theorem c_mul_c (a b : ι) : F.c a * F.c b = -(F.c b * F.c a) :=
  eq_neg_of_add_eq_zero_left (F.c_c a b)

theorem cdag_mul_cdag (a b : ι) : F.cdag a * F.cdag b = -(F.cdag b * F.cdag a) :=
  eq_neg_of_add_eq_zero_left (F.cdag_cdag a b)

theorem c_mul_cdag (a b : ι) :
    F.c a * F.cdag b = (if a = b then 1 else 0) - F.cdag b * F.c a :=
  eq_sub_of_add_eq (F.c_cdag a b)

theorem cdag_mul_c (a b : ι) :
    F.cdag b * F.c a = (if a = b then 1 else 0) - F.c a * F.cdag b :=
  eq_sub_of_add_eq' (F.c_cdag a b)

theorem c_mul_self (a : ι) : F.c a * F.c a = 0 := by
  have h := F.c_c a a
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- A bilinear `c†_a c_b` commutes with a mode `c_d` distinct from `a`: it is even. -/
theorem commute_cdag_mul_c_c {a d : ι} (b : ι) (ha : a ≠ d) :
    Commute (F.cdag a * F.c b) (F.c d) := by
  have h1 : F.cdag a * F.c d = (if d = a then 1 else 0) - F.c d * F.cdag a := F.cdag_mul_c d a
  simp only [Ne.symm ha, ↓reduceIte, zero_sub] at h1
  unfold Commute SemiconjBy
  rw [mul_assoc, F.c_mul_c b d, mul_neg, ← mul_assoc, h1]
  noncomm_ring

/-- A bilinear `c†_a c_b` commutes with a mode `c†_d` distinct from `b`. -/
theorem commute_cdag_mul_c_cdag (a : ι) {b d : ι} (hb : b ≠ d) :
    Commute (F.cdag a * F.c b) (F.cdag d) := by
  unfold Commute SemiconjBy
  rw [mul_assoc, F.c_mul_cdag]
  simp only [hb, ↓reduceIte]
  rw [zero_sub, mul_neg, ← mul_assoc, F.cdag_mul_cdag]
  noncomm_ring

/-- **Fermionic modes along an injective relabelling**: the modes `c_{e a}` of a family indexed
by `ι`, for an injective map `e : κ → ι`, again satisfy the canonical anticommutation
relations. -/
def reindex {κ : Type*} [DecidableEq κ] (e : κ → ι) (he : Function.Injective e) :
    CARFamily κ 𝓗 where
  c a := F.c (e a)
  cdag a := F.cdag (e a)
  inner_c a := F.inner_c (e a)
  c_c a b := F.c_c (e a) (e b)
  c_cdag a b := by simp only [F.c_cdag, he.eq_iff]

/-! ### Occupations -/

/-- The occupation `n_a = c†_a c_a` of the mode `a`. -/
def number (a : ι) : Module.End ℂ 𝓗 :=
  F.cdag a * F.c a

theorem number_apply (a : ι) (u : 𝓗) : F.number a u = F.cdag a (F.c a u) :=
  rfl

/-- `n_a` is symmetric. -/
theorem isSymmetric_number (a : ι) : (F.number a).IsSymmetric := fun u w ↦ by
  rw [number_apply, number_apply, F.inner_cdag, F.inner_c]

/-- `⟪u, n_a u⟫ = ‖c_a u‖²`. -/
theorem inner_number_self (a : ι) (u : 𝓗) : ⟪u, F.number a u⟫_ℂ = (‖F.c a u‖ ^ 2 : ℝ) := by
  rw [number_apply, ← F.inner_c, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- `n_a c_b = c_b n_a - δ_{ab} c_b`. -/
theorem number_mul_c (a b : ι) :
    F.number a * F.c b = F.c b * F.number a - if a = b then F.c b else 0 := by
  have h1 : F.cdag a * F.c b = (if b = a then 1 else 0) - F.c b * F.cdag a := F.cdag_mul_c b a
  calc F.number a * F.c b = F.cdag a * (F.c a * F.c b) := by rw [number, mul_assoc]
    _ = -(F.cdag a * F.c b) * F.c a := by rw [F.c_mul_c, mul_neg, neg_mul, mul_assoc]
    _ = _ := by
        rw [h1, number]
        split_ifs with h h' h'
        · subst h; noncomm_ring
        · exact absurd h.symm h'
        · exact absurd h'.symm h
        · noncomm_ring

/-- `n_a c†_b = c†_b n_a + δ_{ab} c†_b`. -/
theorem number_mul_cdag (a b : ι) :
    F.number a * F.cdag b = F.cdag b * F.number a + if a = b then F.cdag b else 0 := by
  calc F.number a * F.cdag b = F.cdag a * (F.c a * F.cdag b) := by rw [number, mul_assoc]
    _ = _ := by
        rw [F.c_mul_cdag, mul_sub, ← mul_assoc, F.cdag_mul_cdag, number]
        split_ifs with h
        · subst h; noncomm_ring
        · noncomm_ring

theorem commute_number_c {a b : ι} (h : a ≠ b) : Commute (F.number a) (F.c b) := by
  unfold Commute SemiconjBy
  simp [F.number_mul_c, h]

theorem commute_number_cdag {a b : ι} (h : a ≠ b) : Commute (F.number a) (F.cdag b) := by
  unfold Commute SemiconjBy
  simp [F.number_mul_cdag, h]

/-- The occupations commute. -/
theorem commute_number_number (a b : ι) : Commute (F.number a) (F.number b) := by
  by_cases h : a = b
  · subst h; exact Commute.refl _
  · exact (F.commute_number_cdag h).mul_right (F.commute_number_c h)

/-- `n_a² = n_a`. -/
theorem number_mul_self (a : ι) : F.number a * F.number a = F.number a := by
  calc F.number a * F.number a = F.cdag a * (F.c a * F.cdag a) * F.c a := by
        simp only [number, mul_assoc]
    _ = F.number a - F.cdag a * F.cdag a * (F.c a * F.c a) := by
        simp only [F.c_mul_cdag, ite_true, number]
        noncomm_ring
    _ = F.number a := by rw [F.c_mul_self, mul_zero, sub_zero]

/-! ### The number of fermions of one species -/

variable {X : Type*} [Fintype X]

/-- The number `N_m = Σ_x n_{m x}` of fermions in the modes `m x`. Source: arXiv:1303.5040v3,
lines 1052–1056 (the occupations `ψ†_n ψ_n` of the constraint `H_C`). -/
def count (m : X → ι) : Module.End ℂ 𝓗 :=
  ∑ x, F.number (m x)

theorem count_apply (m : X → ι) (u : 𝓗) : F.count m u = ∑ x, F.number (m x) u := by
  simp [count, LinearMap.coe_sum, Finset.sum_apply]

/-- `N_m` is symmetric. -/
theorem isSymmetric_count (m : X → ι) : (F.count m).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun x _ ↦ F.isSymmetric_number (m x)

variable {m : X → ι}

/-- `N_m c_{m x} = c_{m x} N_m - c_{m x}`: an annihilation lowers the number by one. -/
theorem count_mul_c (hm : Function.Injective m) (x : X) :
    F.count m * F.c (m x) = F.c (m x) * F.count m - F.c (m x) := by
  classical
  simp only [count, Finset.sum_mul, Finset.mul_sum, F.number_mul_c, Finset.sum_sub_distrib,
    hm.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `N_m c†_{m x} = c†_{m x} N_m + c†_{m x}`. -/
theorem count_mul_cdag (hm : Function.Injective m) (x : X) :
    F.count m * F.cdag (m x) = F.cdag (m x) * F.count m + F.cdag (m x) := by
  classical
  simp only [count, Finset.sum_mul, Finset.mul_sum, F.number_mul_cdag, Finset.sum_add_distrib,
    hm.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A hop within the species conserves the number**: `N_m` commutes with `c†_{m x} c_{m y}`. -/
theorem commute_count_cdag_mul_c (hm : Function.Injective m) (x y : X) :
    Commute (F.count m) (F.cdag (m x) * F.c (m y)) := by
  unfold Commute SemiconjBy
  rw [← mul_assoc, F.count_mul_cdag hm, add_mul, mul_assoc, F.count_mul_c hm]
  noncomm_ring

/-- A mode outside the species commutes with its number. -/
theorem commute_count_c {a : ι} (ha : ∀ x, m x ≠ a) : Commute (F.count m) (F.c a) :=
  Commute.sum_left _ _ _ fun x _ ↦ F.commute_number_c (ha x)

/-- A mode outside the species commutes with its number. -/
theorem commute_count_cdag {a : ι} (ha : ∀ x, m x ≠ a) : Commute (F.count m) (F.cdag a) :=
  Commute.sum_left _ _ _ fun x _ ↦ F.commute_number_cdag (ha x)

/-- The occupations commute with the number. -/
theorem commute_count_number (a : ι) : Commute (F.count m) (F.number a) :=
  Commute.sum_left _ _ _ fun x _ ↦ F.commute_number_number (m x) a

/-! ### The sector of one fermion -/

/-- A vector with no fermion of the species is annihilated by every mode of the species:
`⟪w, N_m w⟫ = Σ_x ‖c_{m x} w‖²`. -/
theorem c_apply_eq_zero_of_count_eq_zero {w : 𝓗} (hw : F.count m w = 0) (x : X) :
    F.c (m x) w = 0 := by
  have h : ⟪w, F.count m w⟫_ℂ = ((∑ y, ‖F.c (m y) w‖ ^ 2 : ℝ) : ℂ) := by
    rw [count_apply, inner_sum]
    push_cast
    exact Finset.sum_congr rfl fun y _ ↦ by rw [F.inner_number_self]; push_cast; rfl
  rw [hw, inner_zero_right] at h
  have h0 : ∑ y, ‖F.c (m y) w‖ ^ 2 = 0 := by exact_mod_cast h.symm
  have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg ‖F.c (m y) w‖).mp h0 x
    (Finset.mem_univ x)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

variable [DecidableEq X] {u : 𝓗}

omit [DecidableEq X] in
/-- **Two annihilations vanish on the sector of one fermion**: `c_{m x} c_{m y} u = 0` when
`N_m u = u`. -/
theorem c_c_apply_of_count (hm : Function.Injective m) (hu : F.count m u = u) (x y : X) :
    F.c (m x) (F.c (m y) u) = 0 := by
  refine F.c_apply_eq_zero_of_count_eq_zero ?_ x
  rw [← Module.End.mul_apply, F.count_mul_c hm, LinearMap.sub_apply, Module.End.mul_apply, hu,
    sub_self]

/-- **A fermion moved by a hop is found where it was moved to**:
`c_{m z} c†_{m y} c_{m x} u = δ_{zy} c_{m x} u` when `N_m u = u`. -/
theorem c_cdag_c_apply_of_count (hm : Function.Injective m) (hu : F.count m u = u)
    (x y z : X) :
    F.c (m z) (F.cdag (m y) (F.c (m x) u)) = if z = y then F.c (m x) u else 0 := by
  rw [← Module.End.mul_apply, F.c_mul_cdag, LinearMap.sub_apply, Module.End.mul_apply,
    F.c_c_apply_of_count hm hu, map_zero, sub_zero]
  by_cases h : z = y
  · simp [h]
  · simp [h, hm.ne h]

/-- `n_{m z} c†_{m y} c_{m x} u = δ_{zy} c†_{m y} c_{m x} u` when `N_m u = u`. -/
theorem number_cdag_c_apply_of_count (hm : Function.Injective m) (hu : F.count m u = u)
    (x y z : X) :
    F.number (m z) (F.cdag (m y) (F.c (m x) u)) =
      if z = y then F.cdag (m y) (F.c (m x) u) else 0 := by
  rw [number_apply, F.c_cdag_c_apply_of_count hm hu]
  split_ifs with h
  · rw [h]
  · exact map_zero _

/-- `n_{m z} n_{m x} u = δ_{zx} n_{m x} u` when `N_m u = u`: one fermion occupies one mode. -/
theorem number_number_apply_of_count (hm : Function.Injective m) (hu : F.count m u = u)
    (x z : X) :
    F.number (m z) (F.number (m x) u) = if z = x then F.number (m x) u else 0 :=
  F.number_cdag_c_apply_of_count hm hu x x z

end CARFamily

end LGT
