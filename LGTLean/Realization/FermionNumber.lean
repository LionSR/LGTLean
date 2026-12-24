/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockModes

/-!
# The total number of fermions of a site

The number operator `N = Σ_a c†_a c_a` of a site of fermions with colours `n`
(`LGT.FermionFock.totalNumber`), on the Fock space `Λ(ℂⁿ)` itself. Creation raises it by one,
annihilation lowers it by one, it commutes with the parity, and it commutes with the second
quantization `Λ(M)` of every matrix `M`, invertible or not. So mass terms `m N` are gauge invariant
for every representation of every group.

In the occupation basis `N` is diagonal, `N |s⟩ = |s| |s⟩` (`LGT.FermionFock.totalNumber_basis`).

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 973–977 (the staggered mass term);
Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, `KogutSusskindHamiltonian`, lines 61–67.

## Main results

* `LGT.FermionFock.totalNumber_mul_cdag`, `LGT.FermionFock.totalNumber_mul_c` — `N c†_a =
  c†_a (N + 1)` and `N c_a = c_a (N - 1)`.
* `LGT.FermionFock.commute_totalNumber_secondQ` — `N Λ(M) = Λ(M) N`.
* `LGT.FermionFock.totalNumber_mem_invariants` — `N` is gauge invariant.
-/

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The number of fermions of a site**, `N = Σ_a c†_a c_a`. -/
def totalNumber : Module.End ℂ (Fock n) :=
  ∑ a, number a

/-- **Creating a fermion raises the number by one.** -/
theorem totalNumber_mul_cdag (a : n) :
    totalNumber n * cdag a = cdag a * (totalNumber n + 1) := by
  have h : number a * cdag a = cdag a * (number a + 1) := by
    rw [number, mul_assoc, eq_sub_of_add_eq (c_cdag_self a), mul_add, ← mul_assoc,
      cdag_mul_self, mul_sub, ← mul_assoc, cdag_mul_self]
    simp
  have h' : (∑ b ∈ Finset.univ.erase a, number b) * cdag a =
      cdag a * ∑ b ∈ Finset.univ.erase a, number b :=
    Commute.sum_left _ _ _ fun b hb ↦ commute_number_cdag (Finset.ne_of_mem_erase hb)
  rw [totalNumber, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_mul, h, h']
  noncomm_ring

/-- **Annihilating a fermion lowers the number by one.** -/
theorem totalNumber_mul_c (a : n) : totalNumber n * c a = c a * (totalNumber n - 1) := by
  have h : number a * c a = c a * (number a - 1) := by
    rw [number, mul_assoc, c_mul_self, mul_sub, ← mul_assoc, eq_sub_of_add_eq (c_cdag_self a),
      sub_mul, mul_assoc, c_mul_self]
    simp
  have h' : (∑ b ∈ Finset.univ.erase a, number b) * c a =
      c a * ∑ b ∈ Finset.univ.erase a, number b :=
    Commute.sum_left _ _ _ fun b hb ↦ commute_number_c (Finset.ne_of_mem_erase hb)
  rw [totalNumber, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_mul, h, h']
  noncomm_ring

/-- The number of fermions commutes with the parity. -/
theorem commute_totalNumber_parity : Commute (totalNumber n) parity :=
  Commute.sum_left _ _ _ fun a _ ↦ (commute_parity_number a).symm

/-- **The number of fermions commutes with every second quantization** `Λ(M)`. -/
theorem commute_totalNumber_secondQ (M : Matrix n n ℂ) :
    Commute (totalNumber n) (secondQ M) := by
  change (∑ a, cdag a * c a) * secondQ M = secondQ M * ∑ a, cdag a * c a
  have h : ∀ a, secondQ M * (cdag a * c a) = ∑ b, cdag b * (M b a • (secondQ M * c a)) :=
    fun a ↦ by
      rw [← mul_assoc, secondQ_mul_cdag, mul_assoc, Finset.sum_mul]
      simp only [smul_mul_assoc, mul_smul_comm]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, c_mul_secondQ, ← Finset.mul_sum, Finset.mul_sum]
  simp only [mul_smul_comm]

/-- **The number of fermions is gauge invariant**, for every representation of every group. -/
theorem totalNumber_mem_invariants {G : Type*} [Group G] (D : G →* Matrix n n ℂ) :
    totalNumber n ∈ (matter D).invariants :=
  (Matter.mem_invariants_iff _).mpr fun g ↦ (commute_totalNumber_secondQ (D g)).symm

/-- `N |s⟩ = |s| |s⟩` for the occupation basis vector of the set `s` of colours. -/
theorem totalNumber_basis {n : Type*} [Fintype n] [LinearOrder n] (s : Finset n) :
    totalNumber n (basis n s) = (s.card : ℂ) • basis n s := by
  simp only [totalNumber, LinearMap.sum_apply, number_basis]
  simp [Nat.cast_smul_eq_nsmul]

end FermionFock

end LGT
