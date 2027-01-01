/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import LGTLean.Net.MinMaxProjection

/-!
# The energy of a state after the creation or annihilation of a fermion

Let `c_a`, `d_a`, `a ∈ n`, be the annihilation and creation operators of `N = |n|` fermionic modes.
For a state `Ψ` the `2 N` states `d_a Ψ`, `c_a Ψ` have together the norm `N ‖Ψ‖²`, and the mean
value of an operator `T` in them is

`Σ_a (⟨d_a Ψ, T d_a Ψ⟩ + ⟨c_a Ψ, T c_a Ψ⟩) = ⟨Ψ, S(T) Ψ⟩`, `S(T) = Σ_a (c_a T d_a + d_a T c_a)`

(`LGT.re_basisInner_carSum`). No property of `Ψ` is needed to compute `S(T)`:

* `S(T) = N T` if `T` commutes with the modes (`LGT.carSum_of_commute`);
* `S(T) = (N - 1) T` for `T = Σ_a d_a A_a` with operators `A_a` that anticommute with the modes, as
  for the hopping of a fermion to the modes from somewhere else (`LGT.carSum_dotProduct_add`);
* `S(T) = N T + Σ_a (c_a d_a - d_a c_a)` for the number of fermions `T` in the modes
  (`LGT.carSum_number`).

Hence the operators that contain the modes change the mean energy of the `2 N` states by a bounded
amount. A hopping term `t Σ_a d_a A_a + h.c.`, the `A_a` again annihilation operators of `N`
fermionic modes, is bounded by `N |t|` (`LGT.two_mul_norm_basisInner_hop_le`): one half of the
bound of its terms, since on every mode either the fermion or the hole gives the better estimate.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.IsCARFamily` — the canonical anticommutation relations of a family of modes.
* `LGT.carSum` — the sum `S(T)`.

## Main results

* `LGT.carSum_of_commute`, `LGT.carSum_dotProduct_add`, `LGT.carSum_dotProduct_add'`,
  `LGT.carSum_number` — the sum for the terms of a Hamiltonian.
* `LGT.re_basisInner_carSum` — the energies of the states `d_a Ψ` and `c_a Ψ`.
* `LGT.two_mul_norm_basisInner_hop_le` — **the bound of a hopping term**.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The sum over the modes -/

section Algebra

variable {𝒜 : Type*} [Ring 𝒜]

/-- **The canonical anticommutation relations** of the annihilation operators `c_a` and the creation
operators `d_a`. -/
structure IsCARFamily (c d : n → 𝒜) : Prop where
  c_c : ∀ a b, c a * c b + c b * c a = 0
  d_d : ∀ a b, d a * d b + d b * d a = 0
  c_d : ∀ a b, c a * d b + d b * c a = if a = b then 1 else 0

/-- **The sum over the modes** `S(T) = Σ_a (c_a T d_a + d_a T c_a)`. -/
def carSum (c d : n → 𝒜) (T : 𝒜) : 𝒜 := ∑ a, (c a * T * d a + d a * T * c a)

variable {c d : n → 𝒜}

omit [Fintype n] in
/-- Particles and holes are exchanged. -/
theorem IsCARFamily.symm (h : IsCARFamily c d) : IsCARFamily d c where
  c_c := h.d_d
  d_d := h.c_c
  c_d a b := by rw [add_comm, h.c_d]; simp only [eq_comm]

omit [DecidableEq n] in
theorem carSum_symm (T : 𝒜) : carSum d c T = carSum c d T :=
  sum_congr rfl fun _ _ ↦ add_comm _ _

omit [DecidableEq n] in
theorem carSum_add (T T' : 𝒜) : carSum c d (T + T') = carSum c d T + carSum c d T' := by
  rw [carSum, carSum, carSum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ by noncomm_ring

omit [DecidableEq n] in
theorem carSum_sum {ι : Type*} (s : Finset ι) (T : ι → 𝒜) :
    carSum c d (∑ i ∈ s, T i) = ∑ i ∈ s, carSum c d (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [carSum]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, carSum_add, ih]

omit [DecidableEq n] in
theorem carSum_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 𝒜] (z : 𝕜) (T : 𝒜) :
    carSum c d (z • T) = z • carSum c d T := by
  rw [carSum, carSum, smul_sum]
  exact sum_congr rfl fun a _ ↦ by
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_add]

/-- **An operator that commutes with the modes.** -/
theorem carSum_of_commute (h : IsCARFamily c d) {T : 𝒜} (hc : ∀ a, Commute T (c a))
    (hd : ∀ a, Commute T (d a)) : carSum c d T = Fintype.card n • T := by
  rw [carSum, ← card_univ, ← sum_const]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← (hc a).eq, ← (hd a).eq, mul_assoc, mul_assoc, ← mul_add, h.c_d, ite_eq_left rfl, mul_one]

/-- **The hopping of a fermion to the modes**: `S(T) = (N - 1) T` for `T = Σ_a d_a A_a`, with
operators `A_a` that anticommute with the modes. -/
theorem carSum_dotProduct_add (h : IsCARFamily c d) {A : n → 𝒜}
    (hc : ∀ a b, A a * c b = -(c b * A a)) (hd : ∀ a b, A a * d b = -(d b * A a)) :
    carSum c d (d ⬝ᵥ A) + d ⬝ᵥ A = Fintype.card n • (d ⬝ᵥ A) := by
  have key : ∀ a b, c b * (d a * A a) * d b + d b * (d a * A a) * c b =
      d a * A a - if a = b then d a * A a else 0 := fun a b ↦ by
    have h1 : d a * d b = -(d b * d a) := eq_neg_of_add_eq_zero_left (h.d_d a b)
    have h2 : d a * c b = (if a = b then 1 else 0) - c b * d a := by
      rw [eq_sub_iff_add_eq, add_comm, h.c_d]
      simp only [eq_comm]
    calc c b * (d a * A a) * d b + d b * (d a * A a) * c b
        = c b * d a * (A a * d b) + d b * d a * (A a * c b) := by noncomm_ring
      _ = -(c b * (d a * d b) * A a) - d b * (d a * c b) * A a := by rw [hc, hd]; noncomm_ring
      _ = (c b * d b + d b * c b) * (d a * A a) - d b * (if a = b then 1 else 0) * A a := by
          rw [h1, h2]; noncomm_ring
      _ = _ := by
          rw [h.c_d, ite_eq_left rfl, one_mul]
          split_ifs with hab
          · rw [hab, mul_one]
          · rw [mul_zero, zero_mul]
  rw [dotProduct, carSum_sum, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [carSum, sum_congr rfl fun b _ ↦ key a b, sum_sub_distrib, sum_const, card_univ,
    sum_ite_eq, ite_eq_left (mem_univ a), sub_add_cancel]

/-- The hopping of a fermion from the modes: `S(T) = (N - 1) T` for `T = Σ_a B_a c_a`, with
operators `B_a` that anticommute with the modes. -/
theorem carSum_dotProduct_add' (h : IsCARFamily c d) {B : n → 𝒜}
    (hc : ∀ a b, B a * c b = -(c b * B a)) (hd : ∀ a b, B a * d b = -(d b * B a)) :
    carSum c d (B ⬝ᵥ c) + B ⬝ᵥ c = Fintype.card n • (B ⬝ᵥ c) := by
  have h1 : B ⬝ᵥ c = c ⬝ᵥ (-B) := sum_congr rfl fun a _ ↦ by
    rw [Pi.neg_apply, mul_neg]
    exact hc a a
  rw [h1, ← carSum_symm]
  exact carSum_dotProduct_add h.symm (fun a b ↦ by simp [hd]) fun a b ↦ by simp [hc]

/-- **The number of fermions in the modes**, characterized by its commutators with them. -/
theorem carSum_number (h : IsCARFamily c d) {T : 𝒜} (hd : ∀ a, T * d a - d a * T = d a)
    (hc : ∀ a, T * c a - c a * T = -c a) :
    carSum c d T = Fintype.card n • T + ∑ a, (c a * d a - d a * c a) := by
  rw [carSum, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  calc c a * T * d a + d a * T * c a
      = (c a * d a + d a * c a) * T + c a * (T * d a - d a * T) + d a * (T * c a - c a * T) := by
        noncomm_ring
    _ = _ := by rw [h.c_d, ite_eq_left rfl, hd, hc]; noncomm_ring

end Algebra

/-! ### The mean values -/

section Inner

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}
  {c d : n → Module.End ℂ M}

/-- `2 |⟨u, v⟩| ≤ ‖u‖² + ‖v‖²`. -/
theorem two_mul_norm_basisInner_le (u v : M) :
    2 * ‖basisInner b u v‖ ≤ (basisInner b u u).re + (basisInner b v v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toL2 b u) (toL2 b v)
  rw [inner_toL2] at h
  rw [← norm_sq_toL2, ← norm_sq_toL2]
  nlinarith [sq_nonneg (‖toL2 b u‖ - ‖toL2 b v‖)]

omit [DecidableEq n] in
/-- **The mean value of an operator in the states `d_a Ψ` and `c_a Ψ`.** -/
theorem basisInner_carSum (hadj : ∀ a, IsAdjoint b (d a) (c a)) (T : Module.End ℂ M) (Ψ : M) :
    basisInner b Ψ (carSum c d T Ψ) =
      ∑ a, (basisInner b (d a Ψ) (T (d a Ψ)) + basisInner b (c a Ψ) (T (c a Ψ))) := by
  rw [carSum, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.add_apply, map_add, mul_assoc, mul_assoc, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hadj, (hadj a).symm]

omit [DecidableEq n] in
theorem re_basisInner_carSum (hadj : ∀ a, IsAdjoint b (d a) (c a)) (T : Module.End ℂ M) (Ψ : M) :
    (basisInner b Ψ (carSum c d T Ψ)).re =
      ∑ a, ((basisInner b (d a Ψ) (T (d a Ψ))).re + (basisInner b (c a Ψ) (T (c a Ψ))).re) := by
  rw [basisInner_carSum hadj, Complex.re_sum]
  exact sum_congr rfl fun a _ ↦ Complex.add_re _ _

omit [DecidableEq n] in
/-- **The norms of the states `d_a Ψ` and `c_a Ψ`** add up to `N ‖Ψ‖²`. -/
theorem sum_re_basisInner_self (hadj : ∀ a, IsAdjoint b (d a) (c a))
    (h1 : ∑ a, (c a * d a + d a * c a) = Fintype.card n • (1 : Module.End ℂ M)) (Ψ : M) :
    ∑ a, ((basisInner b (d a Ψ) (d a Ψ)).re + (basisInner b (c a Ψ) (c a Ψ)).re) =
      Fintype.card n * (basisInner b Ψ Ψ).re := by
  have h := re_basisInner_carSum hadj 1 Ψ
  simp only [one_apply_eq_self] at h
  rw [← h, carSum]
  simp only [mul_one]
  rw [h1, LinearMap.smul_apply, one_apply_eq_self, map_nsmul, Complex.re_nsmul, nsmul_eq_mul]

theorem IsCARFamily.sum_mul_add_mul (h : IsCARFamily c d) :
    ∑ a, (c a * d a + d a * c a) = Fintype.card n • (1 : Module.End ℂ M) := by
  rw [← card_univ, ← sum_const]
  exact sum_congr rfl fun a _ ↦ by rw [h.c_d, ite_eq_left rfl]

/-- The mean value of `Σ_a (c_a d_a - d_a c_a)`, the number of holes minus the number of fermions,
is at most `N` in absolute value. -/
theorem abs_re_basisInner_sum_sub_le (hadj : ∀ a, IsAdjoint b (d a) (c a)) (h : IsCARFamily c d)
    (Ψ : M) : |(basisInner b Ψ ((∑ a, (c a * d a - d a * c a)) Ψ)).re| ≤
      Fintype.card n * (basisInner b Ψ Ψ).re := by
  have h1 : (basisInner b Ψ ((∑ a, (c a * d a - d a * c a)) Ψ)).re =
      ∑ a, ((basisInner b (d a Ψ) (d a Ψ)).re - (basisInner b (c a Ψ) (c a Ψ)).re) := by
    rw [LinearMap.sum_apply, map_sum, Complex.re_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sub_apply, map_sub, mul_apply_eq_comp, mul_apply_eq_comp,
      ← hadj a Ψ (d a Ψ), ← (hadj a).symm Ψ (c a Ψ), Complex.sub_re]
  rw [h1, ← sum_re_basisInner_self hadj h.sum_mul_add_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  have h2 := re_basisInner_self_nonneg (b := b) (d a Ψ)
  have h3 := re_basisInner_self_nonneg (b := b) (c a Ψ)
  rw [abs_le]
  constructor <;> linarith

omit [DecidableEq n] in
/-- **The bound of a hopping term.** Let `c_a`, `d_a` and `A_a`, `A_a†` be two families with
`Σ_a (c_a d_a + d_a c_a) = N = Σ_a (A_a A_a† + A_a† A_a)`, and let `d_a A_a = - A_a d_a`. Then
`2 |⟨Ψ, Σ_a d_a A_a Ψ⟩| ≤ N ‖Ψ‖²`. -/
theorem two_mul_norm_basisInner_hop_le (hadj : ∀ a, IsAdjoint b (d a) (c a))
    (h1 : ∑ a, (c a * d a + d a * c a) = Fintype.card n • (1 : Module.End ℂ M))
    {A A' : n → Module.End ℂ M} (hA : ∀ a, IsAdjoint b (A' a) (A a))
    (h2 : ∑ a, (A a * A' a + A' a * A a) = Fintype.card n • (1 : Module.End ℂ M))
    (hanti : ∀ a, d a * A a = -(A a * d a)) (Ψ : M) :
    2 * ‖basisInner b Ψ ((d ⬝ᵥ A) Ψ)‖ ≤ Fintype.card n * (basisInner b Ψ Ψ).re := by
  have h3 : basisInner b Ψ ((d ⬝ᵥ A) Ψ) = ∑ a, basisInner b (c a Ψ) (A a Ψ) := by
    rw [dotProduct, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun a _ ↦ by rw [mul_apply_eq_comp, (hadj a).symm]
  have h4 : basisInner b Ψ ((d ⬝ᵥ A) Ψ) = -∑ a, basisInner b (A' a Ψ) (d a Ψ) := by
    rw [dotProduct, LinearMap.sum_apply, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [hanti, LinearMap.neg_apply, map_neg, mul_apply_eq_comp, hA]
  have h5 : 2 * ‖basisInner b Ψ ((d ⬝ᵥ A) Ψ)‖ ≤
      ∑ a, ((basisInner b (c a Ψ) (c a Ψ)).re + (basisInner b (A a Ψ) (A a Ψ)).re) := by
    rw [h3]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a _ ↦ two_mul_norm_basisInner_le _ _
  have h6 : 2 * ‖basisInner b Ψ ((d ⬝ᵥ A) Ψ)‖ ≤
      ∑ a, ((basisInner b (A' a Ψ) (A' a Ψ)).re + (basisInner b (d a Ψ) (d a Ψ)).re) := by
    rw [h4, norm_neg]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a _ ↦ two_mul_norm_basisInner_le _ _
  have h7 := sum_re_basisInner_self hadj h1 Ψ
  have h8 := sum_re_basisInner_self hA h2 Ψ
  simp only [sum_add_distrib] at h5 h6 h7 h8
  linarith

end Inner

end LGT
