/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FiniteVolume
import LGTLean.Reduction.GroundStateBox

/-!
# The gap of a finite volume in an infinite system

Let `H_F = Σ_e φ(l_e) - c Σ_{k ∈ F} (T_{w_k} + T_{-w_k})` with finitely many terms `F` on the
configurations `l : E → B` of finite support on an infinite set `E` of links, and let the finite set
`Y` contain the supports of the shifts `w_k`, `k ∈ F`. If the finite system on the links of `Y` has
a ground state with the gap `m`, and a flux costs at least `m`, `φ(b) ≥ m` for `b ≠ 0`, then `H_F`
has the gap `m` above the extension by zero of this state
(`LGT.FluxTail.IsFinsuppFluxSystem.isGappedGroundState_extendZero`).

*The argument.* The Hamiltonian does not connect the configurations with all fluxes in `Y` to the
others. On the former it is the finite system. On the latter it is at least the least energy of the
finite system and the energy of a flux outside `Y`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsFinsuppFluxSystem.isGappedGroundState_extendZero` — **the gap of a finite volume
  in the infinite system**.
-/

open Finset
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

section Split

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem cut_add_cut_compl (R : Set X) (y : ℓ²(X, ℂ)) : cut R y + cut Rᶜ y = y := by
  rw [← sub_cut_apply, add_sub_cancel]

theorem inner_cut_cut_compl (R : Set X) (y z : ℓ²(X, ℂ)) :
    inner ℂ (cut R y) (cut Rᶜ z) = (0 : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : x ∈ R
  · rw [cut_apply_of_notMem (Set.notMem_compl_iff.2 hx), inner_zero_right]
  · rw [cut_apply_of_notMem hx, inner_zero_left]

theorem norm_cut_sq_add_norm_cut_compl_sq (R : Set X) (y : ℓ²(X, ℂ)) :
    ‖cut R y‖ ^ 2 + ‖cut Rᶜ y‖ ^ 2 = ‖y‖ ^ 2 := by
  conv_rhs => rw [← cut_add_cut_compl R y]
  rw [@norm_add_sq ℂ, inner_cut_cut_compl, map_zero, mul_zero, add_zero]

/-- The energy of a state of finite support is the sum over two sets of configurations that the
bounded operator does not connect. -/
theorem energy_cut_add_energy_cut_compl {R : Set X} (hT : ∀ y, T (cut R y) = cut R (T y))
    {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) :
    energy d T (cut R y) + energy d T (cut Rᶜ y) = energy d T y := by
  have hT' : T (cut Rᶜ y) = cut Rᶜ (T y) := by
    have h1 := congrArg T (cut_add_cut_compl R y)
    rw [map_add, hT] at h1
    exact add_left_cancel (h1.trans (cut_add_cut_compl R (T y)).symm)
  have hs : ∀ S : Set X, Summable fun x ↦ d x * ‖cut S y x‖ ^ 2 := fun S ↦
    summable_of_hasFiniteSupport (hy.subset fun x hx hx' ↦ hx (by
      by_cases h : x ∈ S
      · simp [cut_apply_of_mem h, hx']
      · simp [cut_apply_of_notMem h]))
  have h1 : inner ℂ y (T y) = inner ℂ (cut R y) (T (cut R y)) +
      inner ℂ (cut Rᶜ y) (T (cut Rᶜ y)) := by
    conv_lhs => rw [← cut_add_cut_compl R y, map_add, hT, hT', inner_add_left, inner_add_right,
      inner_add_right, inner_cut_cut_compl]
    have h2 : inner ℂ (cut Rᶜ y) (cut R (T y)) = (0 : ℂ) := by
      rw [← inner_conj_symm, inner_cut_cut_compl, map_zero]
    rw [h2, hT, hT', add_zero, zero_add]
  rw [energy, energy, energy, h1, Complex.add_re, add_add_add_comm, ← (hs R).tsum_add (hs Rᶜ)]
  congr 1
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ R
  · rw [cut_apply_of_mem hx, cut_apply_of_notMem (Set.notMem_compl_iff.2 hx), norm_zero]
    ring
  · rw [cut_apply_of_notMem hx, cut_apply_of_mem hx, norm_zero]
    ring

end Split

namespace IsFinsuppFluxSystem

variable {B E K : Type*} [AddCommGroup B] {𝓗 : HopData (E →₀ B) K} {φ : B → ℝ} {c : ℝ}
  {w : K → E →₀ B} (h : IsFinsuppFluxSystem 𝓗 φ c w) {F : Finset K} {Y : Finset E}
  {𝓗₁ : HopData (Y → B) F} (h₁ : IsFluxSystem 𝓗₁ φ c fun (k : F) (e : Y) ↦ w k e)
  (hY : ∀ k ∈ F, (w k).support ⊆ Y) [DecidableEq E]

include h h₁ hY

/-- **The gap of a finite volume in the infinite system.** Let the finite set `Y` of links contain
the supports of the shifts `w_k`, `k ∈ F`, and let `Ω` be a ground state of the finite system on the
links of `Y` with the terms of `F` and the gap `m`. If `φ ≥ 0` and `φ(b) ≥ m` for `b ≠ 0`, the
extension of `Ω` by zero is a ground state of `H_F` with the gap `m`. -/
theorem isGappedGroundState_extendZero (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0) {m : ℝ}
    (hm : ∀ b ≠ 0, m ≤ φ b) {Ω : ℓ²(Y → B, ℂ)}
    (hΩ : 𝓗₁.IsGappedGroundState Ω (𝓗₁.groundEnergy Set.univ) m) :
    IsGappedGroundState 𝓗.diag (∑ k ∈ F, hop 𝓗 k) (extendZero (injective_extendLinks Y) Ω)
      (𝓗₁.groundEnergy Set.univ) m where
  norm_eq_one := (norm_extendZero _ Ω).trans hΩ.norm_eq_one
  eigen := h.act_extendZero h₁ hY hφ0 hΩ.eigen
  gap y hy hy' := by
    have hj := injective_extendLinks (B := B) Y
    set R := Set.range (extendLinks Y : (Y → B) → E →₀ B) with hR
    have hw : ∀ k ∈ F, ∀ x, x + w k ∈ R ↔ x ∈ R := fun k hk x ↦ by
      have h1 : extendLinks Y (fun e : Y ↦ w k e) = w k := extendLinks_restrict (hY k hk)
      constructor
      · rintro ⟨l, hl⟩
        exact ⟨l - fun e : Y ↦ w k e, by rw [map_sub, hl, h1, add_sub_cancel_right]⟩
      · rintro ⟨l, rfl⟩
        exact ⟨l + fun e : Y ↦ w k e, by rw [map_add, h1]⟩
    -- the Hamiltonian does not connect `R` to its complement
    have hT : ∀ y, (∑ k ∈ F, hop 𝓗 k) (cut R y) = cut R ((∑ k ∈ F, hop 𝓗 k) y) := fun y ↦ by
      rw [_root_.sum_apply, _root_.sum_apply, map_sum]
      refine sum_congr rfl fun k hk ↦ lp.ext <| funext fun x ↦ ?_
      have h1 : x - w k ∈ R ↔ x ∈ R := by rw [← hw k hk (x - w k), sub_add_cancel]
      by_cases hx : x ∈ R
      · rw [cut_apply_of_mem hx, h.hop_apply, h.hop_apply, cut_apply_of_mem ((hw k hk x).2 hx),
          cut_apply_of_mem (h1.2 hx)]
      · rw [cut_apply_of_notMem hx, h.hop_apply, cut_apply_of_notMem (mt (hw k hk x).1 hx),
          cut_apply_of_notMem (mt h1.1 hx), add_zero, mul_zero]
    have hfin : ∀ S : Set (E →₀ B), (Function.support (cut S y)).Finite := fun S ↦
      hy.subset fun x hx hx' ↦ hx (by
        by_cases h : x ∈ S
        · simp [cut_apply_of_mem h, hx']
        · simp [cut_apply_of_notMem h])
    -- the state of the finite system
    let y₀ : ℓ²(Y → B, ℂ) := ⟨fun l ↦ y (extendLinks Y l),
      memℓp_two_iff.2 ((summable_norm_sq y).comp_injective hj)⟩
    have hy₀ : cut R y = extendZero hj y₀ := lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ R
      · obtain ⟨l, rfl⟩ := hx
        rw [cut_apply_of_mem (Set.mem_range_self l), extendZero_apply]
      · rw [cut_apply_of_notMem hx, extendZero_of_notMem hj _ hx]
    have h1 : inner ℂ Ω y₀ = (0 : ℂ) := by
      rw [← hy', lp.inner_eq_tsum, lp.inner_eq_tsum, ← hj.tsum_eq
        (f := fun x ↦ inner ℂ (extendZero hj Ω x) (y x)) fun x hx ↦ by
          by_contra hr
          exact hx (by simp [extendZero_of_notMem hj Ω hr])]
      exact tsum_congr fun l ↦ by rw [extendZero_apply]
    have h2 := hΩ.isGappedGroundState.gap y₀ (hy.preimage hj.injOn) h1
    change _ ≤ energy 𝓗₁.diag (hoppingPart 𝓗₁) y₀ at h2
    rw [← h.energy_extendZero h₁ hY hφ0, ← norm_extendZero hj, ← hy₀] at h2
    -- the configurations with a flux outside `Y`
    have h3 := h.groundEnergy_mul_norm_sq_add_le h₁ hY hφ (y := cut Rᶜ y)
      ⟨hfin _, Set.subset_univ _⟩
    have h4 : m * ‖cut Rᶜ y‖ ^ 2 ≤
        ∑' x, (𝓗.diag x - ∑ e ∈ Y, φ (x e)) * ‖cut Rᶜ y x‖ ^ 2 := by
      have hs : ∀ G : (E →₀ B) → ℝ, Summable fun x ↦ G x * ‖cut Rᶜ y x‖ ^ 2 := fun G ↦
        summable_of_hasFiniteSupport ((hfin Rᶜ).subset fun x hx h ↦ hx (by simp [h]))
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine (hs fun _ ↦ m).tsum_le_tsum (fun x ↦ ?_) (hs _)
      by_cases hx : x ∈ R
      · rw [cut_apply_of_notMem (Set.notMem_compl_iff.2 hx)]
        simp
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨e, he, heY⟩ := Finset.not_subset.1 (mt mem_range_extendLinks.2 hx)
      have h5 := h.sum_le_diag (Y := insert e Y) hφ hφ0 x
      rw [sum_insert heY] at h5
      linarith [hm _ (Finsupp.mem_support_iff.1 he)]
    have h5 := norm_cut_sq_add_norm_cut_compl_sq R y
    change _ ≤ energy 𝓗.diag (∑ k ∈ F, hop 𝓗 k) y
    rw [← energy_cut_add_energy_cut_compl hT hy, ← h5]
    linarith

end IsFinsuppFluxSystem

end FluxTail

end LGT
