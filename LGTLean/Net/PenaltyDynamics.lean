/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AveragedEvolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NoncommRing

/-!
# The dynamics of local observables under a strong local penalty

In a net of local algebras let

`H = Σ_v D_v + Σ_k h_k + Σ_k η_k + Γ Σ_x M_x`

with on-site terms `D_v`, local terms `h_k` that commute with the penalty `N = Σ_x M_x`, local
errors `η_k` that do not, and commuting local penalty terms `M_x` such that `N` has integer spectrum
(`ManyBody.LocalNet.IsPenaltySystem`). For large `Γ` the evolution of a local observable is that of
the effective Hamiltonian, in which `η_k` is replaced by its average over the evolution of the
penalty, `η̄_k = (1/2π) ∫_0^{2π} e^{iθN} η_k e^{-iθN} dθ`, up to an error

`‖B‖ errorConst (1 + t)^{2p+1}/Γ`

on a lattice of dimension `p` (`IsPenaltySystem.norm_conjEvolution_sub_le_of_growth`). The constant
is explicit and contains the norms of the terms, the numbers of neighbours and the size of the
support of `B`, but not the number of sites. The sum of all errors has a norm that grows with the
volume, so that a comparison of `Γ` with this norm, as in the perturbation theory of the spectrum,
gives nothing here.

*The argument.* `η_k - η̄_k = [N, A_k]` with a local `A_k`, and the derivative of the evolution of
`A = Σ_k A_k` contains `Γ [N, A]` and terms without the factor `Γ`. After an integration by parts
the error is `1/Γ` times commutators of the evolved observable with one or two local operators. By
the Lieb–Robinson bound only about `(1 + v t)^p` terms are seen by the observable, and pairs of
terms give the square. The on-site terms enter only through `δ ≥ ‖[Σ_v D_v, η_k]‖`.

That a local Hamiltonian with a term `Γ N` with integer spectrum has an effective local Hamiltonian
that commutes with `N`, with an error for local observables that does not depend on the volume and
for times exponentially long in `Γ`, up to logarithms, is the theorem of D. Abanin, W. De Roeck,
W. W. Ho and F. Huveneers, arXiv:1509.05386. Here only the first order is done: the error is of the
order `1/Γ` and the times are bounded by a power of `Γ`. The formulation in a net, the growth of the
on-site terms and the constants are the library's own.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.LocalNet.IsPenaltySystem` — the assumptions.
* `ManyBody.LocalNet.IsPenaltySystem.effective` — **the effective interaction**.
* `ManyBody.LocalNet.IsPenaltySystem.errorConst` — the constant.

## Main results

* `ManyBody.LocalNet.IsPenaltySystem.norm_conjEvolution_sub_le` — **the estimate** in terms of the
  number of terms reached by the observable.
* `ManyBody.LocalNet.IsPenaltySystem.norm_conjEvolution_sub_le_of_growth` — **the estimate on a
  lattice of polynomial growth**.
-/

open Finset
open scoped Real

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-- The evolution under a sum of commuting terms. -/
theorem conjEvolution_add_of_commute {H N : 𝒜} (h : Commute H N) (t : ℝ) (A : 𝒜) :
    conjEvolution (H + N) t A = conjEvolution H t (conjEvolution N t A) := by
  let : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ _
  have h1 : ∀ z : ℂ, NormedSpace.exp (z • (Complex.I • (H + N))) =
      NormedSpace.exp (z • (Complex.I • H)) * NormedSpace.exp (z • (Complex.I • N)) := fun z ↦ by
    rw [smul_add, smul_add, NormedSpace.exp_add_of_commute
      (((h.smul_left Complex.I).smul_right Complex.I).smul_left z |>.smul_right z)]
  have h2 : NormedSpace.exp ((-t : ℂ) • (Complex.I • (H + N))) =
      NormedSpace.exp ((-t : ℂ) • (Complex.I • N)) *
        NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) := by
    rw [add_comm, smul_add, smul_add, NormedSpace.exp_add_of_commute
      (((h.symm.smul_left Complex.I).smul_right Complex.I).smul_left _ |>.smul_right _)]
  rw [conjEvolution, conjEvolution, conjEvolution, h1, h2]
  simp only [mul_assoc]

namespace LocalNet

variable {V K I : Type*} [Fintype V] [Fintype K] [Fintype I] {𝔄 : LocalNet ℂ V 𝒜}
  {S : K → Finset V}

/-- **A local system with a penalty.** The Hamiltonian is
`Σ_v D_v + Σ_k (h_k + η_k) + Γ Σ_x M_x`, with on-site terms `D_v`, local terms `h_k` and `D_v` that
commute with the penalty `N = Σ_x M_x`, and local errors `η_k` that need not. The `M_x` commute with
one another and `N` has integer spectrum. The error `η_k` is localized in a region `S₀(k)`; the
region `S(k)` contains the regions `T(x)` of all `M_x` that meet `S₀(k)`. -/
structure IsPenaltySystem (𝔄 : LocalNet ℂ V 𝒜) (D : V → 𝒜) (Φ Ψ : 𝔄.Interaction S) (M : I → 𝒜)
    (T : I → Finset V) (S₀ : K → Finset V) (J ε δ : ℝ) (b : ℕ) : Prop where
  /-- the region algebras are closed -/
  isClosed : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜)
  /-- the on-site terms -/
  onSite_mem : ∀ v, D v ∈ 𝔄.region {v}
  /-- the on-site terms are self-adjoint -/
  isSelfAdjoint_onSite : ∀ v, IsSelfAdjoint (D v)
  /-- the local terms are self-adjoint -/
  isSelfAdjoint_term : ∀ k, IsSelfAdjoint (Φ.term k)
  /-- the errors are self-adjoint -/
  isSelfAdjoint_error : ∀ k, IsSelfAdjoint (Ψ.term k)
  /-- the penalty terms are self-adjoint -/
  isSelfAdjoint_penalty : ∀ x, IsSelfAdjoint (M x)
  /-- the penalty terms are local -/
  penalty_mem : ∀ x, M x ∈ 𝔄.region (T x)
  /-- the penalty terms commute with one another -/
  commute_penalty : ∀ x y, Commute (M x) (M y)
  /-- the penalty has integer spectrum -/
  exp_penalty : NormedSpace.exp (((2 * π : ℝ) : ℂ) • (Complex.I • ∑ x, M x)) = 1
  /-- the on-site terms commute with the penalty -/
  commute_onSite : Commute (∑ x, M x) (∑ v, D v)
  /-- the local terms commute with the penalty -/
  commute_term : ∀ k, Commute (∑ x, M x) (Φ.term k)
  /-- the errors are localized in `S₀ k` -/
  error_mem : ∀ k, Ψ.term k ∈ 𝔄.region (S₀ k)
  /-- the region of the error -/
  subset : ∀ k, S₀ k ⊆ S k
  /-- the penalty terms that meet the region of the error -/
  penalty_subset : ∀ k x, ¬Disjoint (T x) (S₀ k) → T x ⊆ S k
  /-- the norms of the local terms -/
  norm_term_le : ∀ k, ‖Φ.term k‖ ≤ J
  /-- the norms of the errors -/
  norm_error_le : ∀ k, ‖Ψ.term k‖ ≤ ε
  /-- the energy that an error transfers to the on-site terms -/
  norm_lie_onSite_le : ∀ k, ‖⁅∑ v, D v, Ψ.term k⁆‖ ≤ δ
  /-- the number of terms that meet a term -/
  card_near_le : ∀ k, (near S k).card ≤ b

namespace IsPenaltySystem

variable {D : V → 𝒜} {Φ Ψ : 𝔄.Interaction S} {M : I → 𝒜} {T : I → Finset V} {S₀ : K → Finset V}
  {J ε δ : ℝ} {b : ℕ}

theorem isSelfAdjoint_sum_penalty (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b) :
    IsSelfAdjoint (∑ x, M x) :=
  isSelfAdjoint_sum _ fun x _ ↦ h.isSelfAdjoint_penalty x

theorem conjEvolution_error_mem (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b) (k : K) (θ : ℝ) :
    conjEvolution (∑ x, M x) θ (Ψ.term k) ∈ 𝔄.region (S k) := by
  have h1 := conjEvolution_sum_mem h.penalty_mem h.commute_penalty (h.isClosed (S k)) (h.subset k)
    (h.penalty_subset k) (h.error_mem k) 1 θ
  rwa [one_smul] at h1

/-- **The effective interaction**: the errors are replaced by their averages over the evolution of
the penalty. -/
def effective (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b) : 𝔄.Interaction S where
  term k := Φ.term k + orbitAverage (∑ x, M x) (Ψ.term k)
  mem k := add_mem (Φ.mem k) (orbitAverage_mem (h.isClosed _) (h.conjEvolution_error_mem k))

variable (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b)
include h

theorem isSelfAdjoint_effective (k : K) : IsSelfAdjoint (h.effective.term k) :=
  (h.isSelfAdjoint_term k).add
    (isSelfAdjoint_orbitAverage h.isSelfAdjoint_sum_penalty (h.isSelfAdjoint_error k))

theorem norm_effective_le (k : K) : ‖h.effective.term k‖ ≤ J + ε :=
  (norm_add_le _ _).trans (add_le_add (h.norm_term_le k)
    ((norm_orbitAverage_le h.isSelfAdjoint_sum_penalty _).trans (h.norm_error_le k)))

theorem commute_effective (k : K) : Commute (∑ x, M x) (h.effective.term k) :=
  (h.commute_term k).add_right (commute_orbitAverage h.exp_penalty _)

/-- The effective Hamiltonian commutes with the penalty. -/
theorem commute_effective_hamiltonian :
    Commute (∑ x, M x) (∑ v, D v + h.effective.hamiltonian) :=
  h.commute_onSite.add_right (Commute.sum_right _ _ _ fun k _ ↦ h.commute_effective k)

theorem isSelfAdjoint_effective_hamiltonian :
    IsSelfAdjoint (∑ v, D v + h.effective.hamiltonian) :=
  (isSelfAdjoint_sum _ fun v _ ↦ h.isSelfAdjoint_onSite v).add
    (isSelfAdjoint_sum _ fun k _ ↦ h.isSelfAdjoint_effective k)

theorem potential_mem (k : K) : orbitPotential (∑ x, M x) (Ψ.term k) ∈ 𝔄.region (S k) :=
  orbitPotential_mem (h.isClosed _) (h.conjEvolution_error_mem k)

theorem norm_potential_le (k : K) : ‖orbitPotential (∑ x, M x) (Ψ.term k)‖ ≤ π * ε :=
  (norm_orbitPotential_le h.isSelfAdjoint_sum_penalty _).trans
    (mul_le_mul_of_nonneg_left (h.norm_error_le k) Real.pi_pos.le)

/-- The commutator of the on-site terms with the potential of an error is local. -/
theorem lie_onSite_mem (k : K) :
    ⁅∑ v, D v, orbitPotential (∑ x, M x) (Ψ.term k)⁆ ∈ 𝔄.region (S k) := by
  classical
  have h1 : ⁅∑ v, D v, orbitPotential (∑ x, M x) (Ψ.term k)⁆ =
      ⁅∑ v ∈ S k, D v, orbitPotential (∑ x, M x) (Ψ.term k)⁆ := by
    rw [lie_sum_left, lie_sum_left]
    refine (sum_subset (subset_univ _) fun v _ hv ↦ ?_).symm
    rw [Ring.lie_def, sub_eq_zero]
    exact 𝔄.commute_of_disjoint (disjoint_singleton_left.2 hv) (h.onSite_mem v) (h.potential_mem k)
  have h2 : ∑ v ∈ S k, D v ∈ 𝔄.region (S k) := sum_mem fun v hv ↦
    𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (h.onSite_mem v)
  rw [h1, Ring.lie_def]
  exact sub_mem (mul_mem h2 (h.potential_mem k)) (mul_mem (h.potential_mem k) h2)

theorem norm_lie_onSite_potential_le (k : K) :
    ‖⁅∑ v, D v, orbitPotential (∑ x, M x) (Ψ.term k)⁆‖ ≤ π * δ := by
  rw [lie_orbitPotential_of_commute h.commute_onSite]
  exact (norm_orbitPotential_le h.isSelfAdjoint_sum_penalty _).trans
    (mul_le_mul_of_nonneg_left (h.norm_lie_onSite_le k) Real.pi_pos.le)

end IsPenaltySystem

/-! ### Sums of commutators -/

section Sums

variable {X A : K → 𝒜} {B : 𝒜} {a a' β σ : ℝ} {b : ℕ} {g : K → ℝ}

omit [Fintype V] in
/-- The commutator with a sum of local terms. -/
theorem norm_lie_sum_le (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) (hσ : ∑ k, g k ≤ σ)
    (hβ : 0 ≤ β) (hA : ∀ k, ‖⁅A k, B⁆‖ ≤ β * g k ^ 2) : ‖⁅∑ k, A k, B⁆‖ ≤ β * σ := by
  rw [lie_sum_left]
  calc ‖∑ k, ⁅A k, B⁆‖ ≤ ∑ k, β * g k := norm_sum_le_of_le _ fun k _ ↦ (hA k).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [hg0 k, hg1 k]) hβ)
    _ ≤ β * σ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hσ hβ

omit [Fintype V] in
/-- **The double commutator with two sums of local terms.** If `‖[X_k, B]‖ ≤ 2 a' β g_k²` and
`‖[A_k, B]‖ ≤ 2 a β g_k²`, then `‖[Σ X, [Σ A, B]]‖ ≤ 4 a a' β (b σ + σ²)`, `σ ≥ Σ g`: for distant
terms `[X_i, [A_j, B]] = [A_j, [X_i, B]]` is small as soon as one of them is far from `B`. -/
theorem norm_lie_lie_sum_le (hX : ∀ k, X k ∈ 𝔄.region (S k)) (hA : ∀ k, A k ∈ 𝔄.region (S k))
    (hXa : ∀ k, ‖X k‖ ≤ a') (hAa : ∀ k, ‖A k‖ ≤ a) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hβ : 0 ≤ β)
    (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) (hσ : ∑ k, g k ≤ σ)
    (hXB : ∀ k, ‖⁅X k, B⁆‖ ≤ 2 * a' * β * g k ^ 2) (hAB : ∀ k, ‖⁅A k, B⁆‖ ≤ 2 * a * β * g k ^ 2)
    (hb : ∀ k, (near S k).card ≤ b) :
    ‖⁅∑ k, X k, ⁅∑ k, A k, B⁆⁆‖ ≤ 4 * a * a' * β * (b * σ + σ ^ 2) := by
  classical
  set c := 4 * a * a' * β with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ i j, ‖⁅X i, ⁅A j, B⁆⁆‖ ≤ c * g j ^ 2 := fun i j ↦ by
    refine (norm_lie_le _ _).trans ?_
    calc 2 * ‖X i‖ * ‖⁅A j, B⁆‖ ≤ 2 * a' * (2 * a * β * g j ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hXa i) zero_le_two) (hAB j) (norm_nonneg _)
            (by positivity)
      _ = c * g j ^ 2 := by rw [hc]; ring
  have h2 : ∀ i j, Disjoint (S j) (S i) → ‖⁅X i, ⁅A j, B⁆⁆‖ ≤ c * (g j * g i) := fun i j hij ↦ by
    have h3 : ⁅X i, ⁅A j, B⁆⁆ = ⁅A j, ⁅X i, B⁆⁆ := by
      have h4 : ⁅X i, A j⁆ = 0 := by
        rw [Ring.lie_def, sub_eq_zero]
        exact 𝔄.commute_of_disjoint hij.symm (hX i) (hA j)
      have h5 : ⁅X i, ⁅A j, B⁆⁆ = ⁅⁅X i, A j⁆, B⁆ + ⁅A j, ⁅X i, B⁆⁆ := by
        simp only [Ring.lie_def]
        noncomm_ring
      rw [h5, h4, Ring.lie_def, zero_mul, mul_zero, sub_zero, zero_add]
    have h4 : ‖⁅X i, ⁅A j, B⁆⁆‖ ≤ c * g i ^ 2 := by
      rw [h3]
      refine (norm_lie_le _ _).trans ?_
      calc 2 * ‖A j‖ * ‖⁅X i, B⁆‖ ≤ 2 * a * (2 * a' * β * g i ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hAa j) zero_le_two) (hXB i) (norm_nonneg _)
              (by positivity)
        _ = c * g i ^ 2 := by rw [hc]; ring
    rcases le_total (g i) (g j) with h5 | h5
    · exact h4.trans (mul_le_mul_of_nonneg_left (by nlinarith [hg0 i]) hc0)
    · exact (h1 i j).trans (mul_le_mul_of_nonneg_left (by nlinarith [hg0 j]) hc0)
  have h3 : ∀ i j, ‖⁅X i, ⁅A j, B⁆⁆‖ ≤ c * ((if i ∈ near S j then g j else 0) + g j * g i) :=
    fun i j ↦ by
      by_cases hij : i ∈ near S j
      · rw [ite_eq_left hij]
        refine (h1 i j).trans (mul_le_mul_of_nonneg_left ?_ hc0)
        nlinarith [hg0 i, hg0 j, hg1 j, mul_nonneg (hg0 j) (hg0 i)]
      · rw [ite_eq_right hij, zero_add]
        exact h2 i j (by simpa [mem_near] using hij)
  have hσ0 : 0 ≤ ∑ k, g k := sum_nonneg fun k _ ↦ hg0 k
  calc ‖⁅∑ k, X k, ⁅∑ k, A k, B⁆⁆‖ = ‖∑ j, ∑ i, ⁅X i, ⁅A j, B⁆⁆‖ := by
        rw [lie_sum_left (univ : Finset K) A B, lie_sum_right]
        simp only [lie_sum_left]
    _ ≤ ∑ j, ∑ i, c * ((if i ∈ near S j then g j else 0) + g j * g i) :=
        norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun i _ ↦ h3 i j
    _ = c * (∑ j, (near S j).card * g j + (∑ j, g j) * ∑ i, g i) := by
        simp only [← mul_sum, sum_add_distrib, sum_mul_sum, sum_ite_mem, univ_inter, sum_const,
          nsmul_eq_mul]
    _ ≤ c * (b * σ + σ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc0
        · calc ∑ j, ((near S j).card : ℝ) * g j ≤ ∑ j, b * g j := sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) (hg0 j)
            _ ≤ b * σ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg b)
        · nlinarith

omit [Fintype V] in
/-- **The commutator with the commutator of two sums of local terms**: distant terms commute, and
`‖[[Σ X, Σ A], B]‖ ≤ 8 a a' β b σ`. -/
theorem norm_lie_sum_lie_le (hX : ∀ k, X k ∈ 𝔄.region (S k)) (hA : ∀ k, A k ∈ 𝔄.region (S k))
    (hXa : ∀ k, ‖X k‖ ≤ a') (hAa : ∀ k, ‖A k‖ ≤ a) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hβ : 0 ≤ β)
    (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) (hσ : ∑ k, g k ≤ σ)
    (hXB : ∀ k, ‖⁅X k, B⁆‖ ≤ 2 * a' * β * g k ^ 2) (hAB : ∀ k, ‖⁅A k, B⁆‖ ≤ 2 * a * β * g k ^ 2)
    (hb : ∀ k, (near S k).card ≤ b) :
    ‖⁅⁅∑ k, X k, ∑ k, A k⁆, B⁆‖ ≤ 8 * a * a' * β * (b * σ) := by
  classical
  set c := 4 * a * a' * β with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ i j, ‖⁅⁅X i, A j⁆, B⁆‖ ≤ if i ∈ near S j then c * (g i + g j) else 0 := fun i j ↦ by
    by_cases hij : i ∈ near S j
    · have h0 : ⁅⁅X i, A j⁆, B⁆ = ⁅X i, ⁅A j, B⁆⁆ - ⁅A j, ⁅X i, B⁆⁆ := by
        simp only [Ring.lie_def]
        noncomm_ring
      rw [ite_eq_left hij, h0]
      refine (norm_sub_le _ _).trans ?_
      have h2 := norm_lie_le (X i) ⁅A j, B⁆
      have h3 := norm_lie_le (A j) ⁅X i, B⁆
      have h4 : 2 * ‖X i‖ * ‖⁅A j, B⁆‖ ≤ 2 * a' * (2 * a * β * g j ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hXa i) zero_le_two) (hAB j) (norm_nonneg _)
          (by positivity)
      have h5 : 2 * ‖A j‖ * ‖⁅X i, B⁆‖ ≤ 2 * a * (2 * a' * β * g i ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hAa j) zero_le_two) (hXB i) (norm_nonneg _)
          (by positivity)
      have h6 : 2 * a' * (2 * a * β * g j ^ 2) + 2 * a * (2 * a' * β * g i ^ 2) =
          c * (g i ^ 2 + g j ^ 2) := by rw [hc]; ring
      have h7 : c * (g i ^ 2 + g j ^ 2) ≤ c * (g i + g j) := mul_le_mul_of_nonneg_left
        (by nlinarith [hg0 i, hg0 j, hg1 i, hg1 j]) hc0
      linarith
    · have h2 : ⁅X i, A j⁆ = 0 := by
        rw [Ring.lie_def, sub_eq_zero]
        rw [mem_near, not_not] at hij
        exact 𝔄.commute_of_disjoint hij.symm (hX i) (hA j)
      rw [ite_eq_right hij, h2, Ring.lie_def, zero_mul, mul_zero, sub_zero, norm_zero]
  have h2 : ∑ j, ∑ i, (if i ∈ near S j then c * (g i + g j) else 0) =
      2 * c * ∑ j, (near S j).card * g j := by
    have h3 : ∑ j, ∑ i, (if i ∈ near S j then g i else 0) = ∑ j, (near S j).card * g j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [mem_near_comm (j := _) (k := i), sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have h4 : ∑ j, ∑ i, (if i ∈ near S j then g j else 0) = ∑ j, (near S j).card * g j := by
      simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have h5 : ∀ i j, (if i ∈ near S j then c * (g i + g j) else 0) =
        c * ((if i ∈ near S j then g i else 0) + if i ∈ near S j then g j else 0) := fun i j ↦ by
      split_ifs <;> ring
    simp only [h5, ← mul_sum, sum_add_distrib, h3, h4]
    ring
  calc ‖⁅⁅∑ k, X k, ∑ k, A k⁆, B⁆‖ = ‖∑ j, ∑ i, ⁅⁅X i, A j⁆, B⁆‖ := by
        simp only [lie_sum_left, lie_sum_right]
    _ ≤ ∑ j, ∑ i, (if i ∈ near S j then c * (g i + g j) else 0) :=
        norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun i _ ↦ h1 i j
    _ = 2 * c * ∑ j, (near S j).card * g j := h2
    _ ≤ 2 * c * (b * σ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j, ((near S j).card : ℝ) * g j ≤ ∑ j, b * g j := sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) (hg0 j)
          _ ≤ b * σ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg b)
    _ = 8 * a * a' * β * (b * σ) := by rw [hc]; ring

end Sums

/-! ### Polynomial growth -/

section Growth

/-- For `r ≥ e³ x` the terms of the exponential series are small. -/
theorem sqrt_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : Real.exp 3 * x ≤ r) :
    √(x ^ r / r.factorial) ≤ Real.exp (-r) := by
  have h1 : x ^ r / r.factorial ≤ Real.exp (-r) ^ 2 := by
    have h2 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
      Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r
    have h3 : x ≤ Real.exp (-3) * r := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 3), mul_comm]
      exact hr
    calc x ^ r / r.factorial ≤ (Real.exp (-3) * r) ^ r / r.factorial := by gcongr
      _ = Real.exp (-3) ^ r * ((r : ℝ) ^ r / r.factorial) := by rw [mul_pow, mul_div_assoc]
      _ ≤ Real.exp (-3) ^ r * Real.exp r := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-r) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)

private theorem pow_mul_exp_neg_le (p r : ℕ) :
    (2 + r : ℝ) ^ p * Real.exp (-r) ≤ 2 ^ p * p.factorial * 3 * (2 / 3) ^ r := by
  have h1 := Real.pow_div_factorial_le_exp ((2 + r : ℝ) / 2) (by positivity) p
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp ((2 + r : ℝ) / 2) * Real.exp (-r) = Real.exp 1 * Real.exp (-1 / 2) ^ r := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have h4 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
  calc (2 + r : ℝ) ^ p * Real.exp (-r)
      ≤ Real.exp ((2 + r : ℝ) / 2) * p.factorial * 2 ^ p * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ p * p.factorial * (Real.exp 1 * Real.exp (-1 / 2) ^ r) := by rw [← h2]; ring
    _ ≤ 2 ^ p * p.factorial * (3 * (2 / 3) ^ r) := by
        gcongr
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
    _ = _ := by ring

variable [IsLocallyFinite S] [DecidableEq K]

omit [Fintype V] in
/-- **The sum over a system of polynomial growth.** If at most `c (1 + r)^p` terms are reached from
`Z` in fewer than `r` steps, then
`Σ_k √(min(1, x^{r_k}/r_k!)) ≤ c ((2 + 21 x)^p + 9 · 2^p p!) + |K| e^{-R}` for every cutoff
`R ≥ 21 x` of the distances. The last term is the only one that depends on the number of terms. -/
theorem sum_sqrt_min_le {Z : Finset V} {c : ℝ} (hc : 0 ≤ c) {p : ℕ}
    (hgrow : ∀ r, ((ball S Z r).card : ℝ) ≤ c * (1 + r) ^ p) {x : ℝ} (hx : 0 ≤ x) {R : ℕ}
    (hR : 21 * x ≤ R) :
    ∑ k, √(min 1 (x ^ depth S Z R k / (depth S Z R k).factorial)) ≤
      c * ((2 + 21 * x) ^ p + 9 * 2 ^ p * p.factorial) + Fintype.card K * Real.exp (-R) := by
  classical
  have he : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      _ ≤ 21 := by norm_num
  set r₀ := ⌈21 * x⌉₊ with hr₀
  have h0 : 21 * x ≤ r₀ := Nat.le_ceil _
  have h0' : (r₀ : ℝ) ≤ 21 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr0R : r₀ ≤ R := Nat.ceil_le.2 hR
  -- the terms with `r₀ ≤ r`
  have hfar : ∀ r : ℕ, r₀ ≤ r → √(min 1 (x ^ r / r.factorial)) ≤ Real.exp (-r) := fun r hr ↦ by
    have h1 : (r₀ : ℝ) ≤ r := by exact_mod_cast hr
    refine (Real.sqrt_le_sqrt (min_le_right _ _)).trans (sqrt_pow_div_factorial_le hx ?_)
    exact (mul_le_mul_of_nonneg_right he hx).trans (h0.trans h1)
  have h1 : ∀ k, √(min 1 (x ^ depth S Z R k / (depth S Z R k).factorial)) ≤
      (if k ∈ ball S Z r₀ then 1 else 0) +
        (∑ r ∈ Ico r₀ R, (if k ∈ ball S Z (r + 1) then Real.exp (-r) else 0) + Real.exp (-R)) :=
    fun k ↦ by
      have h2 : ∀ r ∈ Ico r₀ R, 0 ≤ if k ∈ ball S Z (r + 1) then Real.exp (-r) else 0 :=
        fun r _ ↦ by split_ifs <;> positivity
      rcases lt_or_ge (depth S Z R k) r₀ with h3 | h3
      · have h4 : k ∈ ball S Z r₀ :=
          mem_ball.2 ⟨_, h3, mem_reach_depth (h3.trans_le hr0R)⟩
        rw [ite_eq_left h4]
        have h5 := (Real.sqrt_le_sqrt (min_le_left 1
          (x ^ depth S Z R k / (depth S Z R k).factorial))).trans_eq Real.sqrt_one
        linarith [sum_nonneg h2, Real.exp_pos (-R : ℝ)]
      · have h4 : (0 : ℝ) ≤ if k ∈ ball S Z r₀ then 1 else 0 := by split_ifs <;> norm_num
        rcases lt_or_ge (depth S Z R k) R with h5 | h5
        · have h6 := single_le_sum h2 (mem_Ico.2 ⟨h3, h5⟩)
          rw [ite_eq_left (mem_ball.2 ⟨_, Nat.lt_succ_self _, mem_reach_depth h5⟩)] at h6
          linarith [hfar _ h3, Real.exp_pos (-R : ℝ)]
        · rw [le_antisymm (depth_le R k) h5]
          linarith [hfar R hr0R, sum_nonneg h2]
  have h2 : ∑ r ∈ Ico r₀ R, ((ball S Z (r + 1)).card : ℝ) * Real.exp (-r) ≤
      c * (9 * 2 ^ p * p.factorial) := by
    calc ∑ r ∈ Ico r₀ R, ((ball S Z (r + 1)).card : ℝ) * Real.exp (-r)
        ≤ ∑ r ∈ Ico r₀ R, c * (2 ^ p * p.factorial * 3 * (2 / 3) ^ r) := by
          refine sum_le_sum fun r _ ↦ ?_
          have h3 := hgrow (r + 1)
          rw [Nat.cast_add_one, ← add_assoc, add_right_comm, one_add_one_eq_two] at h3
          calc ((ball S Z (r + 1)).card : ℝ) * Real.exp (-r)
              ≤ c * (2 + r) ^ p * Real.exp (-r) :=
                mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
            _ = c * ((2 + r) ^ p * Real.exp (-r)) := mul_assoc _ _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le p r) hc
      _ = c * (2 ^ p * p.factorial * 3) * ∑ r ∈ Ico r₀ R, (2 / 3 : ℝ) ^ r := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ ↦ by ring
      _ ≤ c * (2 ^ p * p.factorial * 3) * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : ∑ r ∈ Ico r₀ R, (2 / 3 : ℝ) ^ r ≤ ∑ r ∈ range R, (2 / 3 : ℝ) ^ r :=
            sum_le_sum_of_subset_of_nonneg (fun r hr ↦ mem_range.2 (mem_Ico.1 hr).2)
              fun _ _ _ ↦ by positivity
          have h4 := geom_sum_eq (show (2 / 3 : ℝ) ≠ 1 by norm_num) R
          have h5 : (0 : ℝ) ≤ (2 / 3) ^ R := by positivity
          have h6 : ((2 / 3 : ℝ) ^ R - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3) ^ R) := by ring
          rw [h4, h6] at h3
          linarith
      _ = _ := by ring
  have h3 : ((ball S Z r₀).card : ℝ) ≤ c * (2 + 21 * x) ^ p :=
    (hgrow r₀).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) p) hc)
  calc ∑ k, √(min 1 (x ^ depth S Z R k / (depth S Z R k).factorial))
      ≤ ∑ k, ((if k ∈ ball S Z r₀ then 1 else 0) +
        (∑ r ∈ Ico r₀ R, (if k ∈ ball S Z (r + 1) then Real.exp (-r) else 0) + Real.exp (-R))) :=
        sum_le_sum fun k _ ↦ h1 k
    _ = (ball S Z r₀).card + (∑ r ∈ Ico r₀ R, ((ball S Z (r + 1)).card : ℝ) * Real.exp (-r) +
          Fintype.card K * Real.exp (-R)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm]
        simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, card_univ]
    _ ≤ _ := by linarith

end Growth

/-! ### The dynamics -/

namespace IsPenaltySystem

variable {D : V → 𝒜} {Φ Ψ : 𝔄.Interaction S} {M : I → 𝒜} {T : I → Finset V} {S₀ : K → Finset V}
  {J ε δ : ℝ} {b : ℕ} (h : IsPenaltySystem 𝔄 D Φ Ψ M T S₀ J ε δ b)
include h

/-- The evolution under the effective Hamiltonian and the penalty. -/
theorem conjEvolution_effective_add (Γ t : ℝ) (B : 𝒜) :
    conjEvolution (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B =
      conjEvolution (∑ v, D v + h.effective.hamiltonian) t
        (conjEvolution ((Γ : ℂ) • ∑ x, M x) t B) :=
  conjEvolution_add_of_commute (h.commute_effective_hamiltonian.symm.smul_right _) t B

variable (J ε δ b) in
omit h in
/-- The numerator `4 π ε σ + 2 π (δ σ + 4 ε (J + 2 ε) b σ + 4 ε² σ²) t` of the error of the
effective dynamics. Here `σ` bounds the number of terms that an observable feels up to the time `t`.
-/
def errorBound (σ t : ℝ) : ℝ :=
  4 * π * ε * σ + 2 * π * (δ * σ + 4 * ε * (J + 2 * ε) * b * σ + 4 * ε ^ 2 * σ ^ 2) * t

variable (J ε δ b) in
omit h in
/-- The constant in the error `errorConst (1 + t)^{2 p + 1}/Γ` of the effective dynamics, for a
system with at most `c (1 + r)^p` terms in fewer than `r` steps from the support of the observable.
It vanishes for `ε = δ = 0` and does not contain the size of the system. -/
def errorConst (p : ℕ) (c : ℝ) : ℝ :=
  errorBound J ε δ b (c * ((2 + 42 * b * (J + ε)) ^ p + 9 * 2 ^ p * p.factorial) + 1) 1

omit h in
theorem errorConst_nonneg {c : ℝ} (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c) {p : ℕ} :
    0 ≤ errorConst J ε δ b p c := by
  rw [errorConst, errorBound]
  positivity

variable (J ε δ b) in
omit h in
theorem errorBound_le {t c : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (p : ℕ) :
    errorBound J ε δ b (c * ((2 + 42 * b * (J + ε) * t) ^ p + 9 * 2 ^ p * p.factorial) + 1) t ≤
      errorConst J ε δ b p c * (1 + t) ^ (2 * p + 1) := by
  set σ := c * ((2 + 42 * b * (J + ε) * t) ^ p + 9 * 2 ^ p * p.factorial) + 1 with hσ
  set σ₀ := c * ((2 + 42 * b * (J + ε)) ^ p + 9 * 2 ^ p * p.factorial) + 1 with hσ₀
  set u := 1 + t with hu
  have hu1 : 1 ≤ u := by linarith
  have ha : 0 ≤ 42 * b * (J + ε) := by positivity
  have h1 : 1 ≤ u ^ p := one_le_pow₀ hu1
  have h0 : 0 ≤ σ := by positivity
  have h2 : σ ≤ σ₀ * u ^ p := by
    have h3 : (2 + 42 * b * (J + ε) * t) ^ p ≤ (2 + 42 * b * (J + ε)) ^ p * u ^ p := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [hu]
      nlinarith
    have h4 : (9 * 2 ^ p * p.factorial : ℝ) ≤ 9 * 2 ^ p * p.factorial * u ^ p :=
      le_mul_of_one_le_right (by positivity) h1
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hc
    calc σ ≤ c * ((2 + 42 * b * (J + ε)) ^ p * u ^ p + 9 * 2 ^ p * p.factorial * u ^ p) + u ^ p :=
          add_le_add h5 h1
      _ = σ₀ * u ^ p := by rw [hσ₀]; ring
  have h3 : σ₀ * u ^ p ≤ σ₀ * u ^ (2 * p + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
  have h4 : σ * t ≤ σ₀ * u ^ (2 * p + 1) := by
    calc σ * t ≤ σ₀ * u ^ p * u := mul_le_mul h2 (by linarith) ht (by positivity)
      _ = σ₀ * u ^ (p + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
  have h5 : σ ^ 2 * t ≤ σ₀ ^ 2 * u ^ (2 * p + 1) := by
    calc σ ^ 2 * t ≤ (σ₀ * u ^ p) ^ 2 * u :=
          mul_le_mul (pow_le_pow_left₀ h0 h2 2) (by linarith) ht (by positivity)
      _ = _ := by ring
  have h6 : 0 ≤ δ + 4 * ε * (J + 2 * ε) * b := by positivity
  have h7 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 4 * π * ε)
  have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity : 0 ≤ 2 * π) h6)
  have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * π * (4 * ε ^ 2))
  rw [errorConst, errorBound, errorBound]
  linarith

/-- **A strong penalty enforces the effective dynamics, with an error that does not depend on the
size of the system.** Let `B` be localized in `Y`, let `Z` contain `Y` and the regions `T(x)` that
meet it, and let `r_k` be the distance of the term `k` from `Z` in steps through overlapping
supports, cut off at `R`. If `σ ≥ Σ_k √(min(1, (2 b (J + ε) t)^{r_k}/r_k!))`, then the evolution of
`B` under `Σ_v D_v + Σ_k (h_k + η_k) + Γ Σ_x M_x` differs from that under the effective Hamiltonian
and the penalty by at most
`(‖B‖/Γ) (4 π ε σ + 2 π (δ σ + 4 ε (J + 2 ε) b σ + 4 ε² σ²) t)`. -/
theorem norm_conjEvolution_sub_le [DecidableEq K] {Γ t σ : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {Y Z : Finset V} {B : 𝒜} (hB : B ∈ 𝔄.region Y)
    (hYZ : Y ⊆ Z) (hZ : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z) (R : ℕ)
    (hσ : ∑ k, √(min 1 ((2 * (b * (J + ε)) * t) ^ depth S Z R k / (depth S Z R k).factorial)) ≤
      σ) :
    ‖conjEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B -
        conjEvolution (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B‖ ≤
      ‖B‖ * errorBound J ε δ b σ t / Γ := by
  classical
  have hπ := Real.pi_pos
  have hJε : 0 ≤ J + ε := add_nonneg hJ hε
  set N := ∑ x, M x with hN
  have hNs : IsSelfAdjoint N := h.isSelfAdjoint_sum_penalty
  set H₁ := ∑ v, D v + h.effective.hamiltonian with hH₁
  have hH₁s : IsSelfAdjoint H₁ := h.isSelfAdjoint_effective_hamiltonian
  set H₀ := H₁ + (Γ : ℂ) • N with hH₀
  have hΓN : IsSelfAdjoint ((Γ : ℂ) • N) := by
    rw [IsSelfAdjoint, star_smul, hNs.star_eq]
    congr 1
    exact Complex.conj_ofReal Γ
  -- the errors without their averages, and their potentials
  set W : K → 𝒜 := fun k ↦ Ψ.term k - orbitAverage N (Ψ.term k) with hW
  set A : K → 𝒜 := fun k ↦ orbitPotential N (Ψ.term k) with hA
  have hWm : ∀ k, W k ∈ 𝔄.region (S k) := fun k ↦
    sub_mem (Ψ.mem k) (orbitAverage_mem (h.isClosed _) (h.conjEvolution_error_mem k))
  have hWn : ∀ k, ‖W k‖ ≤ 2 * ε := fun k ↦ by
    have h1 := norm_orbitAverage_le hNs (Ψ.term k)
    have h2 := h.norm_error_le k
    exact (norm_sub_le _ _).trans (by linarith)
  have hAn : ∀ k, ‖A k‖ ≤ π * ε := h.norm_potential_le
  have hsum : ∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • N = H₀ + ∑ k, W k := by
    have h1 : h.effective.hamiltonian = Φ.hamiltonian + ∑ k, orbitAverage N (Ψ.term k) :=
      sum_add_distrib
    rw [hH₀, hH₁, h1, hW, sum_sub_distrib]
    change _ = _ + (Ψ.hamiltonian - _)
    abel
  have hself : IsSelfAdjoint (H₀ + ∑ k, W k) :=
    (hH₁s.add hΓN).add (isSelfAdjoint_sum _ fun k _ ↦
      (h.isSelfAdjoint_error k).sub (isSelfAdjoint_orbitAverage hNs (h.isSelfAdjoint_error k)))
  have hlie : ⁅H₀, ∑ k, A k⁆ = (Γ : ℂ) • ∑ k, W k + ⁅H₁, ∑ k, A k⁆ := by
    have h1 : ⁅N, ∑ k, A k⁆ = ∑ k, W k := by
      rw [lie_sum_right]
      exact sum_congr rfl fun k _ ↦ lie_orbitPotential h.exp_penalty _
    rw [← h1, hH₀]
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  -- the Lieb–Robinson bound for the effective Hamiltonian
  set g : K → ℝ := fun k ↦
    √(min 1 ((2 * (b * (J + ε)) * t) ^ depth S Z R k / (depth S Z R k).factorial)) with hg
  have hmin0 : ∀ k, 0 ≤ min 1
      ((2 * (b * (J + ε)) * t) ^ depth S Z R k / (depth S Z R k).factorial) :=
    fun k ↦ le_min zero_le_one (by positivity)
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ Real.sqrt_nonneg _
  have hg1 : ∀ k, g k ≤ 1 := fun k ↦
    (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one
  have hσ0 : 0 ≤ σ := (sum_nonneg fun k _ ↦ hg0 k).trans hσ
  have hLR : ∀ u ∈ Set.Icc 0 t, ∀ k, ∀ X ∈ 𝔄.region (S k),
      ‖⁅X, conjEvolution H₀ u B⁆‖ ≤ 2 * ‖X‖ * ‖B‖ * g k ^ 2 := fun u hu k X hX ↦ by
    rw [hg, Real.sq_sqrt (hmin0 k), hH₀, hH₁, hN, h.conjEvolution_effective_add]
    set B' := conjEvolution ((Γ : ℂ) • ∑ x, M x) u B with hB'
    have h1 : B' ∈ 𝔄.region Z :=
      conjEvolution_sum_mem h.penalty_mem h.commute_penalty (h.isClosed Z) hYZ hZ hB Γ u
    have h2 : ‖B'‖ = ‖B‖ := norm_conjEvolution hΓN u B
    have hv : ∀ j, ∑ k ∈ near S j, ‖h.effective.term k‖ ≤ b * (J + ε) := fun j ↦
      calc _ ≤ ∑ _k ∈ near S j, (J + ε) := sum_le_sum fun k _ ↦ h.norm_effective_le k
        _ = (near S j).card * (J + ε) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_near_le j) hJε
    have h3 := h.effective.norm_lie_conjEvolution_le h.isSelfAdjoint_effective h.onSite_mem
      h.isSelfAdjoint_onSite hv hX h1 R u
    have h4 := norm_lie_conjEvolution_le_two_mul hH₁s X B' u
    rw [h2] at h3 h4
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine le_min h4 (h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [abs_of_nonneg hu.1]
    have h5 : 0 ≤ 2 * (b * (J + ε)) * u := mul_nonneg (by positivity) hu.1
    have h6 : 2 * (b * (J + ε)) * u ≤ 2 * (b * (J + ε)) * t :=
      mul_le_mul_of_nonneg_left hu.2 (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h5 h6 _) (by positivity)
  have hAB : ∀ u ∈ Set.Icc 0 t, ∀ k,
      ‖⁅A k, conjEvolution H₀ u B⁆‖ ≤ 2 * (π * ε) * ‖B‖ * g k ^ 2 := fun u hu k ↦
    (hLR u hu k _ (h.potential_mem k)).trans (by gcongr; exact hAn k)
  have hWB : ∀ u ∈ Set.Icc 0 t, ∀ k,
      ‖⁅W k, conjEvolution H₀ u B⁆‖ ≤ 2 * (2 * ε) * ‖B‖ * g k ^ 2 := fun u hu k ↦
    (hLR u hu k _ (hWm k)).trans (by gcongr; exact hWn k)
  have hKB : ∀ u ∈ Set.Icc 0 t, ∀ k,
      ‖⁅h.effective.term k, conjEvolution H₀ u B⁆‖ ≤ 2 * (J + ε) * ‖B‖ * g k ^ 2 := fun u hu k ↦
    (hLR u hu k _ (h.effective.mem k)).trans (by gcongr; exact h.norm_effective_le k)
  have hbound : ∀ u ∈ Set.Icc 0 t, ‖⁅⁅H₁, ∑ k, A k⁆, conjEvolution H₀ u B⁆‖ +
      ‖⁅∑ k, W k, ⁅∑ k, A k, conjEvolution H₀ u B⁆⁆‖ ≤
        ‖B‖ * (2 * π * (δ * σ + 4 * ε * (J + 2 * ε) * b * σ + 4 * ε ^ 2 * σ ^ 2)) := fun u hu ↦ by
    have h1 := norm_lie_lie_sum_le (𝔄 := 𝔄) hWm h.potential_mem hWn hAn (by positivity)
      (by positivity) (norm_nonneg B) hg0 hg1 hσ (hWB u hu) (hAB u hu) h.card_near_le
    have h2 := norm_lie_sum_lie_le (𝔄 := 𝔄) h.effective.mem h.potential_mem h.norm_effective_le
      hAn (by positivity) hJε (norm_nonneg B) hg0 hg1 hσ (hKB u hu) (hAB u hu) h.card_near_le
    have h3 : ‖⁅⁅∑ v, D v, ∑ k, A k⁆, conjEvolution H₀ u B⁆‖ ≤ 2 * (π * δ) * ‖B‖ * σ := by
      rw [lie_sum_right]
      refine norm_lie_sum_le hg0 hg1 hσ (by positivity) fun k ↦
        (hLR u hu k _ (h.lie_onSite_mem k)).trans ?_
      gcongr
      exact h.norm_lie_onSite_potential_le k
    have h4 : ⁅⁅H₁, ∑ k, A k⁆, conjEvolution H₀ u B⁆ =
        ⁅⁅∑ v, D v, ∑ k, A k⁆, conjEvolution H₀ u B⁆ +
          ⁅⁅∑ k, h.effective.term k, ∑ k, A k⁆, conjEvolution H₀ u B⁆ := by
      rw [hH₁, Interaction.hamiltonian]
      simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub]
      abel
    have h5 := norm_add_le ⁅⁅∑ v, D v, ∑ k, A k⁆, conjEvolution H₀ u B⁆
      ⁅⁅∑ k, h.effective.term k, ∑ k, A k⁆, conjEvolution H₀ u B⁆
    rw [← h4] at h5
    linarith
  have h1 := norm_conjEvolution_add_sub_le_of_lie (B := B) hΓ hself hlie ht hbound
  have h2 : ∀ u ∈ Set.Icc 0 t, ‖⁅∑ k, A k, conjEvolution H₀ u B⁆‖ ≤ 2 * (π * ε) * ‖B‖ * σ :=
    fun u hu ↦ norm_lie_sum_le hg0 hg1 hσ (by positivity) (hAB u hu)
  have h3 := h2 0 ⟨le_rfl, ht⟩
  have h4 := h2 t ⟨ht, le_rfl⟩
  rw [conjEvolution_zero] at h3
  rw [hsum]
  refine h1.trans ?_
  rw [div_le_div_iff_of_pos_right hΓ, errorBound]
  linarith

/-- **The error in a system of polynomial growth**: if at most `c (1 + r)^p` terms are reached from
`Z` in fewer than `r` steps, as in a lattice of dimension `p`, then the evolution of a local
operator `B` is that of the effective Hamiltonian and the penalty up to
`errorConst (1 + t)^{2p+1}/Γ`, whatever the size of the system. -/
theorem norm_conjEvolution_sub_le_of_growth [DecidableEq K] {Γ t c : ℝ} (hΓ : 0 < Γ)
    (ht : 0 ≤ t) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hc : 0 ≤ c) {p : ℕ} {Y Z : Finset V}
    {B : 𝒜} (hB : B ∈ 𝔄.region Y) (hYZ : Y ⊆ Z) (hZ : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z)
    (hgrow : ∀ r, ((ball S Z r).card : ℝ) ≤ c * (1 + r) ^ p) :
    ‖conjEvolution (∑ v, D v + Φ.hamiltonian + Ψ.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B -
        conjEvolution (∑ v, D v + h.effective.hamiltonian + (Γ : ℂ) • ∑ x, M x) t B‖ ≤
      ‖B‖ * (errorConst J ε δ b p c * (1 + t) ^ (2 * p + 1)) / Γ := by
  have hx : 0 ≤ 2 * (b * (J + ε)) * t := by positivity
  obtain ⟨R₁, hR₁⟩ := exists_nat_ge (21 * (2 * (b * (J + ε)) * t))
  obtain ⟨R₂, hR₂⟩ := exists_nat_ge (Real.log (Fintype.card K + 1))
  have h1 := sum_sqrt_min_le (S := S) hc hgrow hx (R := max R₁ R₂)
    (hR₁.trans (by exact_mod_cast le_max_left _ _))
  have h2 : Fintype.card K * Real.exp (-(max R₁ R₂ : ℕ)) ≤ 1 := by
    have h3 : (Fintype.card K + 1 : ℝ) ≤ Real.exp (max R₁ R₂ : ℕ) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hR₂.trans (by exact_mod_cast le_max_right _ _)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  refine (h.norm_conjEvolution_sub_le hΓ ht hJ hε hδ hB hYZ hZ (max R₁ R₂)
    (σ := c * ((2 + 42 * b * (J + ε) * t) ^ p + 9 * 2 ^ p * p.factorial) + 1)
      (h1.trans ?_)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (errorBound_le J ε δ b ht hJ hε hδ hc p) (norm_nonneg B)) hΓ.le)
  have h3 : 2 + 21 * (2 * (b * (J + ε)) * t) = 2 + 42 * b * (J + ε) * t := by ring
  rw [h3]
  linarith

end IsPenaltySystem

end LocalNet

end ManyBody
