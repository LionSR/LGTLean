/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterEquation
import LGTLean.Reduction.GroundStateGap

/-!
# The gap of a Hamiltonian that is a weakly coupled system on a sector

Let `H = d + T` on `ℓ²(X)`, let `S` be a finite set of configurations that `T` preserves, and let
`j` identify `S` with a set `Q` of configurations of finitely many sites with finitely many states
each. Suppose that in these variables, and after multiplication of the basis states with phases
`θ(x)`, `H` is on `S` a system `c₀ + ν + Σ_i V_i` of local terms that is weakly coupled above the
vacuum (`LGT.ClusterAlgebra.IsClusterSystem`). Then the ground state `χ` of `H` on `S` is unique
and the gap above it is at least the least value `m` of `ν(l) - 2 e n v |l|` over the
configurations `l ≠ 0` in `Q`; in the form that is suitable for limits,

`(E₀ + m) ‖y‖² ≤ ⟨y, H y⟩ + m |⟨χ, y⟩|²`   for all states `y` on `S`

(`LGT.ClusterAlgebra.IsClusterSystem.exists_gap`). The bound does not depend on the number of
sites.

The statement is the library's own and mentions no gauge theory; the file moves to QICLean.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter NormedSpace FluxTail

namespace ClusterAlgebra

variable {X I B ι : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Zero B]
  [Fintype ι] {ν : (I → B) → ℝ} {V : ι → ClusterAlgebra I B →ₗ[ℂ] ClusterAlgebra I B}
  {p : ι → Finset I} {Q : (I → B) → Prop} {v Δ : ℝ} {n k : ℕ} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The gap of a Hamiltonian that is a weakly coupled system on a sector.** -/
theorem IsClusterSystem.exists_gap (h : IsClusterSystem ν V p Q v Δ n k)
    (hd : Tendsto d cofinite atTop) (hT : IsSelfAdjoint T) {S : Set X}
    (hTS : ∀ y : ℓ²(X, ℂ), (∀ x ∉ S, y x = 0) → ∀ x ∉ S, T y x = 0) {j : X → I → B}
    (hj : Set.InjOn j S) (hjQ : ∀ l, Q l ↔ ∃ x ∈ S, j x = l) {c₀ : ℝ}
    (hdj : ∀ x ∈ S, d x = c₀ + ν (j x)) {θ : X → ℂ} (hθ : ∀ x, ‖θ x‖ = 1)
    (hV : ∀ (y : ℓ²(X, ℂ)) (f : ClusterAlgebra I B), (∀ x ∉ S, y x = 0) →
      (∀ x ∈ S, f (j x) = θ x * y x) → (∀ l, ¬Q l → f l = 0) →
        ∀ x ∈ S, (∑ i, V i f) (j x) = θ x * T y x) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ l, l ≠ 0 → Q l → m ≤ ν l - 2 * Real.exp 1 * n * v * size l) :
    ∃ χ : ℓ²(X, ℂ), ‖χ‖ = 1 ∧ ∀ y ∈ trialStates S,
      (groundEnergy d T S + m) * ‖y‖ ^ 2 ≤ energy d T y + m * ‖inner ℂ χ y‖ ^ 2 := by
  classical
  obtain ⟨x₀, hx₀, -⟩ := (hjQ 0).1 h.neutral_zero
  have hSfin : S.Finite := Set.Finite.of_injOn (Set.mapsTo_univ _ _) hj Set.finite_univ
  have hθ0 : ∀ x, θ x ≠ 0 := fun x ↦ norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero)
  have hθc : ∀ x, θ x * conj (θ x) = 1 := fun x ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ, one_pow, Complex.ofReal_one]
  -- the ground state
  obtain ⟨χ, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd hT ⟨x₀, hx₀⟩ hTS
  refine ⟨χ, h1, ?_⟩
  set E₁ := groundEnergy d T S with hE₁
  -- the exponential
  obtain ⟨s, hs, hF⟩ := h.exists_clusterMap_eq
  set ε : ℂ := (∑ i, exp (-s) * V i (exp s)) 0 with hε
  -- the functions of the sites
  have hpush : ∀ ψ : ℓ²(X, ℂ), ∃ f : ClusterAlgebra I B, (∀ x ∈ S, f (j x) = θ x * ψ x) ∧
      ∀ l, ¬Q l → f l = 0 := fun ψ ↦ by
    refine ⟨fun l ↦ if hl : Q l then θ ((hjQ l).1 hl).choose * ψ ((hjQ l).1 hl).choose else 0,
      fun x hx ↦ ?_, fun l hl ↦ dite_eq_right hl⟩
    have hl : Q (j x) := (hjQ _).2 ⟨x, hx, rfl⟩
    have h4 := ((hjQ (j x)).1 hl).choose_spec
    have h5 := hj h4.1 hx h4.2
    refine (dite_eq_left hl).trans ?_
    rw [h5]
  have heq : ∀ (ψ : ℓ²(X, ℂ)) (f : ClusterAlgebra I B), (∀ x ∉ S, ψ x = 0) →
      (∀ x ∈ S, f (j x) = θ x * ψ x) → (∀ l, ¬Q l → f l = 0) → ∀ z : ℂ,
        (∀ x, d x * ψ x + T ψ x = z * ψ x) → weight ν f + ∑ i, V i f = (z - c₀) • f := by
    intro ψ f hψ hf1 hf2 z hz
    ext l
    rw [add_apply, weight_apply, smul_apply]
    by_cases hl : Q l
    · obtain ⟨x, hx, rfl⟩ := (hjQ l).1 hl
      have h4 := hz x
      rw [hdj x hx] at h4
      push_cast at h4
      rw [hV ψ f hψ hf1 hf2 x hx, hf1 x hx]
      linear_combination θ x * h4
    · rw [hf2 l hl, mul_zero, mul_zero, zero_add, sum_apply]
      refine sum_eq_zero fun i _ ↦ ?_
      by_contra h4
      exact hl (h.neutral_map i f (fun l' hl' ↦ by_contra fun h5 ↦ hl' (hf2 l' h5)) l h4)
  -- the exponential is a trial state
  have hEε : E₁ ≤ ε.re + c₀ := by
    have hQe : ∀ l, exp s l ≠ 0 → Q l := h.exp_mem_neutral hs.neutral
    set y₀ : X → ℂ := fun x ↦ if x ∈ S then conj (θ x) * exp s (j x) else 0 with hy₀
    have hfin : (Function.support y₀).Finite := hSfin.subset fun x hx ↦ by
      by_contra h4
      exact hx (ite_eq_right h4)
    set y : ℓ²(X, ℂ) := ⟨y₀, memℓp_two_iff.2 (summable_of_hasFiniteSupport
      (hfin.subset fun l hl h ↦ hl (by simp [h])))⟩ with hy
    have hy1 : ∀ x ∈ S, y x = conj (θ x) * exp s (j x) := fun x hx ↦ ite_eq_left hx
    have hy2 : ∀ x ∉ S, y x = 0 := fun x hx ↦ ite_eq_right hx
    have hyS : y ∈ trialStates S := ⟨hfin, fun x hx ↦ by_contra fun h4 ↦ hx (hy2 x h4)⟩
    have hf1 : ∀ x ∈ S, exp s (j x) = θ x * y x := fun x hx ↦ by
      rw [hy1 x hx, ← mul_assoc, hθc, one_mul]
    have hyE : ∀ x, d x * y x + T y x = (ε + c₀) * y x := fun x ↦ by
      by_cases hx : x ∈ S
      · have h4 := congrFun (h.weight_add_sum_exp hs hF) (j x)
        rw [add_apply, weight_apply, smul_apply, hV y (exp s) hy2 hf1
          (fun l hl ↦ by_contra fun h5 ↦ hl (hQe l h5)) x hx, hf1 x hx] at h4
        rw [hdj x hx]
        push_cast
        refine mul_left_cancel₀ (hθ0 x) ?_
        linear_combination h4
      · rw [hy2 x hx, hTS y hy2 x hx]
        ring
    have hy0 : y ≠ 0 := fun h0 ↦ by
      have h4 : exp s = 0 := by
        ext l
        by_contra h5
        obtain ⟨x, hx, rfl⟩ := (hjQ l).1 (hQe l h5)
        exact h5 (by rw [hf1 x hx, h0]; simp)
      have h5 : exp (-s) * exp s = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      rw [h4, mul_zero] at h5
      simpa using congrArg norm h5
    have : Nonempty X := ⟨x₀⟩
    obtain ⟨x₁, hx₁⟩ := hd.exists_forall_le
    have h4 := groundEnergy_mul_le (d := d) hx₁ T hyS
    rw [energy_eq_of_apply_eq hyE, Complex.add_re, Complex.ofReal_re] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  -- the alternative for the eigenvectors
  have key : ∀ ψ : ℓ²(X, ℂ), (∀ x ∉ S, ψ x = 0) → ∀ z : ℝ,
      (∀ x, d x * ψ x + T ψ x = z * ψ x) →
        (∃ a : ℂ, ∀ x ∈ S, θ x * ψ x = a * exp s (j x)) ∨ E₁ + m ≤ z := by
    intro ψ hψ z hz
    obtain ⟨f, hf1, hf2⟩ := hpush ψ
    rcases h.eq_smul_or_exists hs hF (heq ψ f hψ hf1 hf2 z hz) with ⟨a, ha⟩ | ⟨l, hl0, hl, hE⟩
    · left
      refine ⟨a, fun x hx ↦ ?_⟩
      rw [← hf1 x hx, ha, smul_apply]
    · right
      have h4 : Q l := (h.neutral.mul_mem (h.exp_mem_neutral (neg_mem hs.neutral))
        (h.mem_neutral.2 fun l hl ↦ by_contra fun h5 ↦ hl (hf2 l h5))) l hl
      have h5 := hm l hl0 h4
      rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hE
      linarith
  obtain ⟨a₀, ha₀⟩ := (key χ h2 E₁ h3).resolve_right (by linarith)
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    have h4 : χ = 0 := lp.ext (funext fun x ↦ by
      by_cases hx : x ∈ S
      · have h5 := ha₀ x hx
        rw [zero_mul] at h5
        exact (mul_eq_zero.1 h5).resolve_left (hθ0 x)
      · exact h2 x hx)
    rw [h4, norm_zero] at h1
    exact zero_ne_one h1
  refine fun y hy ↦ add_mul_norm_sq_le_energy_of_alternative hd hT hTS h1 h2 h3
    (fun ψ hψ z hz ↦ (key ψ hψ z hz).imp_left ?_) hy
  rintro ⟨a, ha⟩
  refine ⟨a / a₀, lp.ext (funext fun x ↦ ?_)⟩
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ S
  · refine mul_left_cancel₀ (hθ0 x) ?_
    rw [ha x hx, mul_left_comm, ha₀ x hx]
    field_simp
  · rw [hψ x hx, h2 x hx, mul_zero]

end ClusterAlgebra

end LGT
