/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FinsuppOperator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The perturbation series of a truncated Hamiltonian

Let `H(ε) = H₀ + ε V` act on the finitely supported functions on a set `X` of basis states, with
`H₀` diagonal with values `h`, and let `x₀` be a nondegenerate basis state, `h x ≠ h x₀` for
`x ≠ x₀`. The Rayleigh–Schrödinger series of the eigenvector that starts at `x₀` consists of
vectors `ψ_n` and numbers `E_n` with `(H₀ + ε V) Σ ε^n ψ_n = (Σ ε^n E_n) Σ ε^n ψ_n` order by
order, normalized by `ψ_0 = |x₀⟩` and `⟨x₀|ψ_n⟩ = 0` for `n ≥ 1`. It exists and is unique.

Let every basis state have a size, the largest flux in absolute value for a lattice gauge theory,
and let `V` raise the size by at most `m`. If another `Ṽ` agrees with `V` on the basis states of
size at most `l - m`, in particular if `Ṽ` is the truncation of `V` to the states of size at most
`l`, then the two series agree in every order `n` with `n₀ + n m ≤ l`, `n₀` the size of `x₀`.

This is the theorem of Zohar, Cirac and Reznik, arXiv:1204.6574, supplementary material,
"Accuracy of `H_l` eigenstates in perturbation theory". The hypothesis that the two operators have
equal matrix elements below the cutoff is used in the source when the theorem is applied: the last
paragraph there remarks that the spin-`l` ladder operators satisfy it for `l = 1` only. Nothing is
assumed on the convergence of the series.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`).

## Main definitions

* `LGT.PerturbationSeries.IsSeries` — the equations of the Rayleigh–Schrödinger series.
* `LGT.PerturbationSeries.state`, `LGT.PerturbationSeries.energy` — its solution.

## Main results

* `LGT.PerturbationSeries.isSeries` — the series exists.
* `LGT.PerturbationSeries.IsSeries.eq_of_agree` — **the series of the truncated Hamiltonian agrees
  with that of the Hamiltonian in every order `n` with `n₀ + n m ≤ l`**.
* `LGT.PerturbationSeries.IsSeries.unique` — the series is unique.
-/

noncomputable section

namespace LGT

namespace PerturbationSeries

variable {𝕜 : Type*} [Field 𝕜] {X : Type*} (h : X → 𝕜) (V : Module.End 𝕜 (X →₀ 𝕜)) (x₀ : X)

/-- **The Rayleigh–Schrödinger series** of the eigenvector of `H₀ + ε V` that starts at the basis
state `x₀`: the equation of order `n + 1` is `H₀ ψ_{n+1} + V ψ_n = Σ_{j ≤ n+1} E_j ψ_{n+1-j}`.
Source: arXiv:1204.6574, supplementary material, lines 291–299. -/
structure IsSeries (ψ : ℕ → X →₀ 𝕜) (E : ℕ → 𝕜) : Prop where
  state_zero : ψ 0 = Finsupp.single x₀ 1
  energy_zero : E 0 = h x₀
  normalized : ∀ n, ψ (n + 1) x₀ = 0
  equation : ∀ n, diagEnd h (ψ (n + 1)) + V (ψ n) =
    ∑ j ∈ Finset.range (n + 2), E j • ψ (n + 1 - j)

variable {h V x₀}

namespace IsSeries

variable {ψ : ℕ → X →₀ 𝕜} {E : ℕ → 𝕜}

/-- The equation of order `n + 1` in coordinates. -/
theorem equation_apply (hs : IsSeries h V x₀ ψ E) (n : ℕ) (x : X) :
    (h x - h x₀) * ψ (n + 1) x + V (ψ n) x =
      ∑ j ∈ Finset.range n, E (j + 1) * ψ (n - j) x + E (n + 1) * ψ 0 x := by
  have h1 := DFunLike.congr_fun (hs.equation n) x
  rw [Finsupp.add_apply, diagEnd_apply, Finsupp.finsetSum_apply, Finset.sum_range_succ,
    Finset.sum_range_succ', hs.energy_zero, Nat.sub_self, Nat.sub_zero] at h1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.add_sub_add_right] at h1
  linear_combination h1

/-- The energy of order `n + 1` is `⟨x₀|V|ψ_n⟩`. -/
theorem energy_succ (hs : IsSeries h V x₀ ψ E) (n : ℕ) : E (n + 1) = V (ψ n) x₀ := by
  have h1 := hs.equation_apply n x₀
  rw [Finset.sum_eq_zero fun j hj ↦ ?_, hs.state_zero, Finsupp.single_eq_same] at h1
  · linear_combination -h1
  · obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by have := Finset.mem_range.mp hj; omega⟩
    rw [hk, hs.normalized, mul_zero]

/-- The state of order `n + 1` off `x₀`. -/
theorem state_succ (hs : IsSeries h V x₀ ψ E) (n : ℕ) {x : X} (hx : x ≠ x₀) :
    (h x - h x₀) * ψ (n + 1) x =
      ∑ j ∈ Finset.range n, E (j + 1) * ψ (n - j) x - V (ψ n) x := by
  have h1 := hs.equation_apply n x
  rw [hs.state_zero, Finsupp.single_eq_of_ne hx, mul_zero, add_zero] at h1
  linear_combination h1

variable {V' : Module.End 𝕜 (X →₀ 𝕜)} {ψ' : ℕ → X →₀ 𝕜} {E' : ℕ → 𝕜}

/-- Two operators that agree on the basis states in the support of `φ` agree on `φ`. -/
private theorem apply_eq_of_support {φ : X →₀ 𝕜}
    (hφ : ∀ x, φ x ≠ 0 → V (Finsupp.single x 1) = V' (Finsupp.single x 1)) : V φ = V' φ := by
  rw [← Finsupp.sum_single φ, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun x hx ↦ ?_
  have hx' : Finsupp.single x (φ x) = φ x • Finsupp.single x (1 : 𝕜) := by simp
  rw [hx', map_smul, map_smul, hφ x (Finsupp.mem_support_iff.mp hx)]

/-- If `V` raises the size by at most `m`, it maps vectors of size at most `k` to vectors of size
at most `k + m`. -/
private theorem size_le_of_apply_ne_zero {size : X → ℕ} {m k : ℕ}
    (hV : ∀ x y, V (Finsupp.single x 1) y ≠ 0 → size y ≤ size x + m) {φ : X →₀ 𝕜}
    (hφ : ∀ x, φ x ≠ 0 → size x ≤ k) {y : X} (hy : V φ y ≠ 0) : size y ≤ k + m := by
  rw [← Finsupp.sum_single φ, map_finsuppSum, Finsupp.sum_apply] at hy
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hx' : Finsupp.single x (φ x) = φ x • Finsupp.single x (1 : 𝕜) := by simp
  dsimp only at hne
  rw [hx', map_smul, Finsupp.smul_apply] at hne
  exact (hV x y (right_ne_zero_of_smul hne)).trans
    (Nat.add_le_add_right (hφ x (Finsupp.mem_support_iff.mp hx)) m)

/-- **The series of a truncated Hamiltonian.** Let `x₀` be nondegenerate for `H₀`, let `V` raise
the size by at most `m`, and let `Ṽ` agree with `V` on the basis states of size at most `l - m`.
Then the states and the energies of the two series agree in every order `n` with
`size x₀ + n m ≤ l`, and the states of order `n` have size at most `size x₀ + n m`. Source:
arXiv:1204.6574, supplementary material, lines 271–316 (`n ≤ (l - n₀)/m`). -/
theorem eq_of_agree (hs : IsSeries h V x₀ ψ E) (hs' : IsSeries h V' x₀ ψ' E')
    (hh : ∀ x, x ≠ x₀ → h x ≠ h x₀) {size : X → ℕ} {m l : ℕ}
    (hV : ∀ x y, V (Finsupp.single x 1) y ≠ 0 → size y ≤ size x + m)
    (hVV' : ∀ x, size x + m ≤ l → V (Finsupp.single x 1) = V' (Finsupp.single x 1)) (n : ℕ)
    (hn : size x₀ + n * m ≤ l) :
    ψ n = ψ' n ∧ E n = E' n ∧ ∀ x, ψ n x ≠ 0 → size x ≤ size x₀ + n * m := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨hs.state_zero.trans hs'.state_zero.symm, hs.energy_zero.trans hs'.energy_zero.symm,
        fun x hx ↦ ?_⟩
      rw [hs.state_zero, Finsupp.single_apply] at hx
      rw [(ite_ne_right_iff.mp hx).1, Nat.zero_mul, Nat.add_zero]
    | succ n =>
      rw [Nat.succ_mul] at hn ⊢
      have hle : ∀ j ≤ n, size x₀ + j * m ≤ l := fun j hj ↦ by
        have := Nat.mul_le_mul_right m hj
        omega
      have ih' := fun j (hj : j ≤ n) ↦ ih j (Nat.lt_succ_of_le hj) (hle j hj)
      obtain ⟨hψn, -, hsup⟩ := ih' n le_rfl
      have hVn : V (ψ n) = V' (ψ' n) := by
        rw [← hψn]
        exact apply_eq_of_support fun x hx ↦ hVV' x (by have := hsup x hx; omega)
      refine ⟨?_, by rw [hs.energy_succ, hs'.energy_succ, hVn], ?_⟩
      · ext x
        by_cases hx : x = x₀
        · rw [hx, hs.normalized, hs'.normalized]
        · refine mul_left_cancel₀ (sub_ne_zero.mpr (hh x hx)) ?_
          rw [hs.state_succ n hx, hs'.state_succ n hx, hVn]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj := Finset.mem_range.mp hj
          rw [(ih' (j + 1) hj).2.1, (ih' (n - j) (Nat.sub_le _ _)).1]
      · intro x hx
        by_contra hlt
        rw [not_le] at hlt
        have hx0 : x ≠ x₀ := by
          rintro rfl
          omega
        refine hx (mul_left_cancel₀ (sub_ne_zero.mpr (hh x hx0)) ?_)
        rw [hs.state_succ n hx0, mul_zero, sub_eq_zero]
        have h0 : ∀ j ≤ n, ψ j x = 0 := fun j hj ↦ by
          by_contra hne
          have := (ih' j hj).2.2 x hne
          have := Nat.mul_le_mul_right m hj
          omega
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [h0 _ (Nat.sub_le _ _), mul_zero]]
        by_contra hne
        have := size_le_of_apply_ne_zero hV hsup (Ne.symm hne)
        omega

/-- **The series is unique.** -/
theorem unique (hs : IsSeries h V x₀ ψ E) (hs' : IsSeries h V x₀ ψ' E')
    (hh : ∀ x, x ≠ x₀ → h x ≠ h x₀) : ψ = ψ' ∧ E = E' := by
  have := fun n ↦ hs.eq_of_agree hs' hh (size := fun _ ↦ 0) (m := 0) (l := 0) (by simp) (by simp)
    n (by simp)
  exact ⟨funext fun n ↦ (this n).1, funext fun n ↦ (this n).2.1⟩

end IsSeries

/-! ### Existence -/

variable (h V x₀)

open scoped Classical in
/-- The states of the series, by recursion on the order: `ψ_{n+1}` is the reduced resolvent of
`H₀` applied to `Σ_{1 ≤ j ≤ n} E_j ψ_{n+1-j} - V ψ_n` with `E_{j+1} = ⟨x₀|V|ψ_j⟩`. -/
def state : ℕ → X →₀ 𝕜
  | 0 => Finsupp.single x₀ 1
  | n + 1 => diagEnd (fun x ↦ if x = x₀ then 0 else (h x - h x₀)⁻¹)
      (∑ j : Fin n, V (state j) x₀ • state (n - j) - V (state n))
decreasing_by all_goals omega

/-- The energies of the series. -/
def energy : ℕ → 𝕜
  | 0 => h x₀
  | n + 1 => V (state h V x₀ n) x₀

/-- **The Rayleigh–Schrödinger series of a nondegenerate basis state exists.** -/
theorem isSeries (hh : ∀ x, x ≠ x₀ → h x ≠ h x₀) :
    IsSeries h V x₀ (state h V x₀) (energy h V x₀) := by
  have hnorm : ∀ n, state h V x₀ (n + 1) x₀ = 0 := fun n ↦ by
    rw [state, diagEnd_apply, ite_eq_left rfl, zero_mul]
  refine ⟨by rw [state], rfl, hnorm, fun n ↦ ?_⟩
  ext x
  rw [Finsupp.add_apply, diagEnd_apply, Finsupp.finsetSum_apply, Finset.sum_range_succ,
    Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero]
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.add_sub_add_right, energy]
  by_cases hx : x = x₀
  · subst hx
    rw [hnorm, Finset.sum_eq_zero fun j hj ↦ ?_, state, Finsupp.single_eq_same]
    · ring
    · obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 :=
        ⟨n - j - 1, by have := Finset.mem_range.mp hj; omega⟩
      rw [hk, hnorm, mul_zero]
  · have h0 : state h V x₀ 0 x = 0 := by rw [state, Finsupp.single_eq_of_ne hx]
    have hne := sub_ne_zero.mpr (hh x hx)
    have h1 : (h x - h x₀) * state h V x₀ (n + 1) x =
        ∑ j ∈ Finset.range n, V (state h V x₀ j) x₀ * state h V x₀ (n - j) x -
          V (state h V x₀ n) x := by
      rw [state, diagEnd_apply, ite_eq_right hx, mul_inv_cancel_left₀ hne, Finsupp.sub_apply,
        Finsupp.finsetSum_apply, Finset.sum_range]
      rfl
    rw [h0]
    linear_combination h1

end PerturbationSeries

end LGT

end
