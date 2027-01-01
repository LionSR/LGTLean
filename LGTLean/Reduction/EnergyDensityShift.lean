/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.LocalComparison

/-!
# The energy density of a truncated theory: Hamiltonians given by permutations, two theories

For the Hamiltonians `d + Σ_k (A_k + A_k†)` of `LGT.FluxTail.HopData`, with the `A_k` weighted
permutations of the configurations, let the value `m_e(x)` of the index `e` lie in a commutative
group `F` and let the permutations `τ_{e,s}` shift it by `s` and leave the values of the other
indices unchanged. This is the case of the lattice gauge theories with an abelian gauge group, with
or without matter. The operators `|0⟩⟨z|` of the index `e` are `1_{m_e = 0} τ_{e,z}`
(`LGT.FluxTail.Resets.ofShift`), and the terms are local in the sense of
`LGT.FluxTail.Resets.IsLocal` if the shifts of the indices `e ∉ S k` commute with the `k`-th term
(`LGT.FluxTail.isLocal_ofShift`).

Two theories, on `ℓ²(X)` and on `ℓ²(X')`, whose bounded terms have the same matrix elements between
the configurations of a register `B ⊆ X` and those of its image `r(B) ⊆ X'`, and whose diagonal
terms differ there by at most `δ`, have ground state energies on the register that differ by at most
`δ` (`LGT.FluxTail.abs_groundEnergy_sub_le_of_kernel`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.IsShiftSystem` — the shifts of the values of the indices.
* `LGT.FluxTail.Resets.ofShift` — the reset operators given by the shifts.
* `LGT.FluxTail.HopData.groundEnergy` — the ground state energy on a set of configurations.

## Main results

* `LGT.FluxTail.isLocal_ofShift` — the terms are local.
* `LGT.FluxTail.HopData.groundEnergy_sub_le` — **the truncation error of the ground state energy per
  index does not depend on the volume**.
* `LGT.FluxTail.abs_groundEnergy_sub_le_of_kernel` — two theories that agree on a register.
* `LGT.FluxTail.exists_split` — the number of levels for a given accuracy.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {X E K F : Type*} [DecidableEq X] [AddCommGroup F]

/-- **The shifts of the values of the indices**: `τ e s` adds `s` to the value `m e` of the index
`e` and does not change the values of the other indices. -/
structure IsShiftSystem (m : E → X → F) (τ : E → F → Equiv.Perm X) : Prop where
  value : ∀ e s x, m e (τ e s x) = m e x + s
  value_of_ne : ∀ e e' s x, e' ≠ e → m e' (τ e s x) = m e' x
  neg : ∀ e s x, τ e (-s) (τ e s x) = x

variable {m : E → X → F} {τ : E → F → Equiv.Perm X}

omit [DecidableEq X] in
theorem IsShiftSystem.apply_neg (h : IsShiftSystem m τ) (e : E) (s : F) (x : X) :
    τ e s (τ e (-s) x) = x := by
  simpa using h.neg e (-s) x

/-- The operator `(ψ ↦ 1_B ψ ∘ σ)` has the matrix elements `1` between `x ∈ B` and `σ x`. -/
theorem kernel_cut_mul_hopOp (B : Set X) (σ : Equiv.Perm X) (x₀ x : X) :
    kernel (cut B * hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) σ) x₀ x =
      (B.indicator 1 x₀ : ℂ) * (lp.single 2 x (1 : ℂ) : ℓ²(X, ℂ)) (σ x₀) := by
  change cut B (hopOp _ _ σ (lp.single 2 x 1)) x₀ = _
  by_cases hx : x₀ ∈ B
  · rw [cut_apply_of_mem hx, Set.indicator_of_mem hx]
    rfl
  · rw [cut_apply_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

/-- **The reset operators given by the shifts**: `|0⟩⟨z| = 1_{m_e = 0} τ_{e,z}`. -/
def Resets.ofShift (h : IsShiftSystem m τ) : Resets E F X where
  reset e x := τ e (-m e x) x
  label := m
  unit e z := cut {x | m e x = 0} * hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (τ e z)
  eq_of_reset_eq e x x' h1 h2 := by
    rw [h2] at h1
    exact (τ e _).injective h1
  kernel_unit_eq_one e x := by
    rw [kernel_cut_mul_hopOp, h.apply_neg, lp.single_apply_self, Set.indicator_of_mem]
    · simp
    · change m e _ = 0
      rw [h.value, add_neg_cancel]
  kernel_unit_eq_zero e z x₀ x h1 := by
    rw [kernel_cut_mul_hopOp]
    by_cases h2 : x₀ ∈ {x | m e x = 0}
    · rw [lp.single_apply_ne, mul_zero]
      rintro rfl
      have h3 : m e (τ e z x₀) = z := by rw [h.value, show m e x₀ = 0 from h2, zero_add]
      exact h1 h3 (by rw [h3, h.neg])
    · rw [Set.indicator_of_notMem h2, zero_mul]

variable [Fintype K] {𝓗 : HopData X K} {S : K → Finset E}

omit [Fintype K] in
/-- **The terms of a Hamiltonian given by permutations are local** if the shifts of the indices
outside the support commute with them. -/
theorem isLocal_ofShift (h : IsShiftSystem m τ) {n : F → ℕ} (hn0 : n 0 = 0)
    (hstep : ∀ k e x, n (m e (𝓗.perm k x)) ≤ n (m e x) + 1 ∧ n (m e x) ≤ n (m e (𝓗.perm k x)) + 1)
    (hm : ∀ k e x, e ∉ S k → m e (𝓗.perm k x) = m e x)
    (hperm : ∀ k e s x, e ∉ S k → 𝓗.perm k (τ e s x) = τ e s (𝓗.perm k x))
    (hcoeff : ∀ k e s x, e ∉ S k → 𝓗.coeff k (τ e s x) = 𝓗.coeff k x) :
    (Resets.ofShift h).IsLocal (hop 𝓗) S fun e x ↦ n (m e x) where
  level_eq e x x' h1 := congrArg n h1
  level_reset e x := by
    change n (m e (τ e (-m e x) x)) = 0
    rw [h.value, add_neg_cancel, hn0]
  level_reset_of_ne e e' x he := by
    change n (m e' (τ e (-m e x) x)) = _
    rw [h.value_of_ne e e' _ x he]
  level_le k e x x' h1 := by
    rw [kernel, hop_apply] at h1
    by_cases h2 : 𝓗.perm k x = x'
    · rw [← h2]
      exact (hstep k e x).symm
    · by_cases h3 : (𝓗.perm k).symm x = x'
      · have h4 := hstep k e x'
        rwa [← h3, Equiv.apply_symm_apply, h3] at h4
      · rw [lp.single_apply_ne _ _ _ h2, lp.single_apply_ne _ _ _ h3] at h1
        simp at h1
  commute_mulOp k e he G C hG h1 := by
    have h2 : ∀ x, G ((𝓗.perm k).symm x) = G x := fun x ↦ by
      refine (h1 _ _ ?_)
      change m e _ = m e _
      rw [← hm k e _ he, Equiv.apply_symm_apply]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    change hop 𝓗 k (mulOp G C hG ψ) x = mulOp G C hG (hop 𝓗 k ψ) x
    rw [hop_apply, mulOp_apply, mulOp_apply, mulOp_apply, hop_apply, h2,
      show G (𝓗.perm k x) = G x from h1 _ _ (hm k e x he)]
    ring
  commute_unit k e he z := by
    classical
    have h3 : ∀ x, (𝓗.perm k).symm (τ e z x) = τ e z ((𝓗.perm k).symm x) := fun x ↦ by
      rw [Equiv.symm_apply_eq, hperm k e z _ he, Equiv.apply_symm_apply]
    have h4 : ∀ x, m e ((𝓗.perm k).symm x) = m e x := fun x ↦ by
      rw [← hm k e _ he, Equiv.apply_symm_apply]
    have h5 : ∀ (ψ : ℓ²(X, ℂ)) x, (Resets.ofShift h).unit e z ψ x =
        if m e x = 0 then ψ (τ e z x) else 0 := fun ψ x ↦ by
      change cut {x | m e x = 0} (hopOp _ _ (τ e z) ψ) x = _
      split_ifs with hx
      · rw [cut_apply_of_mem (B := {x | m e x = 0}) hx]
        exact one_mul _
      · rw [cut_apply_of_notMem (B := {x | m e x = 0}) hx]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    change hop 𝓗 k ((Resets.ofShift h).unit e z ψ) x = (Resets.ofShift h).unit e z (hop 𝓗 k ψ) x
    rw [hop_apply, h5, h5, h5, hop_apply, hm k e x he, h4, hperm k e z x he, h3, hcoeff k e z x he,
      hcoeff k e z _ he]
    split_ifs <;> simp

/-- **The ground state energy** on the states supported in a set of configurations. -/
def HopData.groundEnergy (𝓗 : HopData X K) (T : Set X) : ℝ :=
  FluxTail.groundEnergy 𝓗.diag (hoppingPart 𝓗) T

/-- **The truncation error of the ground state energy per index does not depend on the volume**, for
a Hamiltonian given by permutations with total bound `Σ_{k : e ∈ S k} 2 B_k ≤ v` at every index. -/
theorem HopData.groundEnergy_sub_le [Fintype E] [DecidableEq E] (h : IsShiftSystem m τ)
    {n : F → ℕ} (hn0 : n 0 = 0)
    (hstep : ∀ k e x, n (m e (𝓗.perm k x)) ≤ n (m e x) + 1 ∧ n (m e x) ≤ n (m e (𝓗.perm k x)) + 1)
    (hm : ∀ k e x, e ∉ S k → m e (𝓗.perm k x) = m e x)
    (hperm : ∀ k e s x, e ∉ S k → 𝓗.perm k (τ e s x) = τ e s (𝓗.perm k x))
    (hcoeff : ∀ k e s x, e ∉ S k → 𝓗.coeff k (τ e s x) = 𝓗.coeff k x) {d₀ : ℝ}
    (hd0 : ∀ x, d₀ ≤ 𝓗.diag x) {L w : ℕ} {G v : ℝ} (hv0 : 0 < v)
    (hd : ∀ e x, L < n (m e x) → 𝓗.diag (τ e (-m e x) x) + G ≤ 𝓗.diag x)
    (hv : ∀ e, ∑ k with e ∈ S k, 2 * |𝓗.bound k| ≤ v) (hG : 4 * v ≤ G)
    (hne : {x | ∀ e, n (m e x) ≤ L + w}.Nonempty) :
    𝓗.groundEnergy Set.univ ≤ 𝓗.groundEnergy {x | ∀ e, n (m e x) ≤ L + w} ∧
      𝓗.groundEnergy {x | ∀ e, n (m e x) ≤ L + w} ≤ 𝓗.groundEnergy Set.univ +
        Fintype.card E * (4 * v * (4 * v / G) ^ w) :=
  (isLocal_ofShift h hn0 hstep hm hperm hcoeff).groundEnergy_sub_le hd0 hv0 hd
    (fun e ↦ (sum_le_sum fun k _ ↦ norm_hop_le 𝓗 k).trans (hv e)) hG hne

/-! ### The shifts of the links -/

omit [DecidableEq X] in
/-- The translations of the fluxes of single links. -/
theorem isShiftSystem_links [DecidableEq E] : IsShiftSystem (fun (e : E) (l : E → F) ↦ l e)
    fun e s ↦ Equiv.addRight (Pi.single e s) where
  value e s l := by simp
  value_of_ne e e' s l he := by simp [Pi.single_eq_of_ne he]
  neg e s l := by
    rw [Equiv.coe_addRight, Equiv.coe_addRight, Pi.single_neg]
    exact add_neg_cancel_right _ _

/-! ### Two theories that agree on a register -/

section Compare

variable {X' : Type*} [DecidableEq X'] {r : X → X'} {B : Set X} {d : X → ℝ} {d' : X' → ℝ}
  {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}

omit [DecidableEq X] in
theorem commute_cut_cut_conj (C : Set X) (Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    Commute (cut C) (cut C * Q * cut C) := by
  have hidem : cut C * cut C = cut C := ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    change cut C (cut C ψ) x = _
    by_cases hx : x ∈ C
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  rw [Commute, SemiconjBy, ← mul_assoc, ← mul_assoc, hidem, mul_assoc _ (cut C), hidem]

omit [DecidableEq X] in
theorem inner_conj_cut {C : Set X} (Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {u : ℓ²(X, ℂ)}
    (hu : cut C u = u) : inner ℂ u ((cut C * Q * cut C) u) = inner ℂ u (Q u) := by
  change inner ℂ u (cut C (Q (cut C u))) = _
  have hs : IsSelfAdjoint (cut C) := isSelfAdjoint_mulOp _ _ _
  rw [← ContinuousLinearMap.adjoint_inner_left (cut C), hs.adjoint_eq, hu]

theorem groundEnergy_le_of_kernel (hr : Set.InjOn r B) (hB : B.Nonempty) {d₀ δ : ℝ}
    (hd0 : ∀ x, d₀ ≤ d x) (hA : ∀ x ∈ B, ∀ z ∈ B, kernel A' (r x) (r z) = kernel A x z)
    (hd : ∀ x ∈ B, d x ≤ d' (r x) + δ) :
    groundEnergy d A B ≤ groundEnergy d' A' (r '' B) + δ := by
  rw [← sub_le_iff_le_add]
  refine le_groundEnergy (hB.image r) fun y hy ↦ ?_
  have hcut : cut (r '' B) y = y := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ r '' B
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx]
      by_contra h
      exact hx (hy.2 (Ne.symm h))
  have hWy : ∀ x, pull hr y x ≠ 0 → x ∈ B ∧ y (r x) ≠ 0 := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact ⟨hxB, by rwa [pull_apply_of_mem hr y hxB] at hx⟩
    · exact absurd (pull_apply_of_notMem hr y hxB) hx
  have hWt : pull hr y ∈ trialStates B :=
    ⟨Set.Finite.of_finite_image (hy.1.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hWy x hx).2)) (hr.mono fun x hx ↦ (hWy x hx).1), fun x hx ↦ (hWy x hx).1⟩
  have hn : ‖pull hr y‖ ^ 2 = ‖y‖ ^ 2 := by
    have h := congrArg Complex.re (inner_pull hr y y)
    rw [hcut] at h
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using h
  -- the bounded terms
  have hin : inner ℂ (pull hr y) (A (pull hr y)) = inner ℂ y (A' y) := by
    have h1 := pull_comp_of_kernel hr (commute_cut_cut_conj (r '' B) A')
      (commute_cut_cut_conj B A) fun x hx z hz ↦ by
      rw [kernel_conj_cut _ (Set.mem_image_of_mem r hx) (Set.mem_image_of_mem r hz),
        kernel_conj_cut _ hx hz, hA x hx z hz]
    have h3 : cut B (pull hr y) = pull hr y := lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ B
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx, pull_apply_of_notMem hr y hx]
    rw [← inner_conj_cut A h3, ← inner_conj_cut A' hcut]
    change inner ℂ (pull hr y) (((cut B * A * cut B) ∘L pull hr) y) = _
    rw [← h1]
    change inner ℂ (pull hr y) (pull hr ((cut (r '' B) * A' * cut (r '' B)) y)) = _
    rw [inner_pull, hcut]
  -- the diagonal terms
  have hdiag : ∑' x, d x * ‖pull hr y x‖ ^ 2 ≤ ∑' x', (d' x' + δ) * ‖y x'‖ ^ 2 := by
    have h1 : ∑' x', (d' x' + δ) * ‖y x'‖ ^ 2 = ∑' x, B.indicator
        (fun x ↦ (d' (r x) + δ) * ‖y (r x)‖ ^ 2) x := by
      rw [← _root_.tsum_subtype B fun x ↦ (d' (r x) + δ) * ‖y (r x)‖ ^ 2,
        ← tsum_image (fun x' ↦ (d' x' + δ) * ‖y x'‖ ^ 2) hr,
        _root_.tsum_subtype (r '' B) fun x' ↦ (d' x' + δ) * ‖y x'‖ ^ 2]
      refine tsum_congr fun x' ↦ ?_
      by_cases hx : x' ∈ r '' B
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, show y x' = 0 by
          by_contra h
          exact hx (hy.2 h)]
        simp
    rw [h1]
    refine Summable.tsum_le_tsum (fun x ↦ ?_)
      (summable_of_mem_trialStates hWt fun x hx ↦ by simp [hx])
      (summable_of_mem_trialStates hWt fun x hx ↦ ?_)
    · by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, pull_apply_of_mem hr y hx]
        exact mul_le_mul_of_nonneg_right (hd x hx) (by positivity)
      · rw [Set.indicator_of_notMem hx, pull_apply_of_notMem hr y hx]
        simp
    · by_cases hxB : x ∈ B
      · rw [pull_apply_of_mem hr y hxB] at hx
        rw [Set.indicator_of_mem hxB, hx]
        simp
      · rw [Set.indicator_of_notMem hxB]
  have hsplit : ∑' x', (d' x' + δ) * ‖y x'‖ ^ 2 = ∑' x', d' x' * ‖y x'‖ ^ 2 + δ * ‖y‖ ^ 2 := by
    rw [← tsum_norm_sq, ← tsum_mul_left, ← Summable.tsum_add
      (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
      ((summable_norm_sq y).mul_left _)]
    exact tsum_congr fun x ↦ by ring
  have h := groundEnergy_mul_le hd0 A hWt
  rw [hn, energy, hin] at h
  rw [energy]
  linarith

/-- **Two theories that agree on a register**: if the bounded terms have the same matrix elements
between the configurations of the register and the diagonal terms differ there by at most `δ`, the
ground state energies on the register differ by at most `δ`. -/
theorem abs_groundEnergy_sub_le_of_kernel (hr : Set.InjOn r B) (hB : B.Nonempty) {d₀ d₀' δ : ℝ}
    (hd0 : ∀ x, d₀ ≤ d x) (hd0' : ∀ x, d₀' ≤ d' x)
    (hA : ∀ x ∈ B, ∀ z ∈ B, kernel A' (r x) (r z) = kernel A x z)
    (hd : ∀ x ∈ B, |d x - d' (r x)| ≤ δ) :
    |groundEnergy d A B - groundEnergy d' A' (r '' B)| ≤ δ := by
  have h1 := groundEnergy_le_of_kernel (d' := d') (A' := A') hr hB hd0 hA fun x hx ↦ by
    linarith [(abs_le.1 (hd x hx)).2]
  have : Nonempty X := ⟨hB.some⟩
  set s := Function.invFunOn r B
  have hs : ∀ x ∈ B, s (r x) = x := fun x hx ↦ hr.leftInvOn_invFunOn hx
  have h2 : s '' (r '' B) = B := by
    rw [Set.image_image]
    exact (Set.image_congr hs).trans (Set.image_id' B)
  have h3 : Set.InjOn s (r '' B) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ h
    rw [hs x hx, hs z hz] at h
    rw [h]
  have h4 := groundEnergy_le_of_kernel (r := s) (d := d') (A := A') (d' := d) (A' := A) (δ := δ) h3
    (hB.image r) hd0' (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      rw [hs x hx, hs z hz, hA x hx z hz]) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hs x hx]
      linarith [(abs_le.1 (hd x hx)).1])
  rw [h2] at h4
  rw [abs_le]
  constructor <;> linarith

end Compare

/-- **The number of levels for a given accuracy**: a register of `M ≥ R + log(1 + κ/ε)` levels is
split as `M = L + w` with `R < L + 1` and `κ x^w ≤ ε` for `0 ≤ x ≤ 1/e`. -/
theorem exists_split {R κ ε : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hε : 0 < ε) {M : ℕ}
    (hM : R + Real.log (1 + κ / ε) ≤ M) :
    ∃ L w : ℕ, M = L + w ∧ R < L + 1 ∧ ∀ x : ℝ, 0 ≤ x → x * Real.exp 1 ≤ 1 → κ * x ^ w ≤ ε := by
  have hlog : 0 ≤ Real.log (1 + κ / ε) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hL1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show ⌊R⌋₊ ≤ M by
    exact_mod_cast hL1.trans ((le_add_of_nonneg_right hlog).trans hM))
  refine ⟨⌊R⌋₊, w, hw, Nat.lt_floor_add_one R, fun x hx0 hx ↦ ?_⟩
  have h1 : Real.log (1 + κ / ε) ≤ w := by
    rw [hw] at hM
    push_cast at hM
    linarith
  have h2 : κ / ε ≤ Real.exp w := by
    have := (Real.log_le_iff_le_exp (by positivity)).1 h1
    linarith
  have h3 : x ^ w * Real.exp w ≤ 1 := by
    rw [show (w : ℝ) = (w : ℝ) * 1 by ring, Real.exp_natCast_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) hx
  rw [div_le_iff₀ hε] at h2
  calc κ * x ^ w ≤ Real.exp w * ε * x ^ w := by gcongr
    _ = ε * (x ^ w * Real.exp w) := by ring
    _ ≤ ε := mul_le_of_le_one_right hε.le h3

end FluxTail

end LGT
