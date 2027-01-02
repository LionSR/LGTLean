/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Moments

/-!
# Two operations on correlation functions of Ising graphs

For a finite set `J`, subsets of `J` are written as indicator functions `u : J → ZMod 2`.
`Realized h` says that `h u = ⟨∏_{u x = 1} σ_x⟩` for the spins at `J` in some finite zero-field
Ising model with bond parameters in `[0, 1]` and with a vertex set containing `J`.

For `0 ≤ s ≤ 1` two operations preserve such functions up to a positive normalization:

* `h u + s h (u + δ_x + δ_y)` is obtained by adding a bond with parameter `s` between `x` and `y`;
* `h u + s (−1)^{u x} h u` is obtained by attaching a new vertex to `x` by a bond with parameter
  `(1 − s)/(1 + s)` and observing the new vertex in place of `x`.

On wave functions in the basis of spin products these are the operators `1 + s Z_x Z_y` and
`1 + s X_x`, the factors of a small imaginary-time step of the transverse-field Ising model.

## Main results

* `LGT.Ising.Boundary.Realized.add_pair`: a new bond between two observed vertices.
* `LGT.Ising.Boundary.Realized.move`: moving an observed vertex through a new bond.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J V E : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [Fintype E] {h : (J → ZMod 2) → ℝ} {s : ℝ}

local notation "𝕁" => J → ZMod 2

/-- For `0 ≤ s ≤ 1`, the function `u ↦ h u + s * h (u + δ_x + δ_y)` is a multiple of a correlation
function of a finite ferromagnetic Ising graph, obtained by adding a bond with parameter `s`. -/
theorem Realized.add_pair (hr : Realized h) (x y : J) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ (g : 𝕁 → ℝ) (r : ℝ), Realized g ∧
      ∀ u, h u + s * h (u + pairCharge x y) = r * g u := by
  let r := 1 + s * h (pairCharge x y)
  have hp := hr.bounds.1.1 (pairCharge x y)
  have hr' : 0 < r := by unfold r; positivity
  let g (u : 𝕁) := (h u + s * h (u + pairCharge x y)) / r
  have hg (u) : h u + s * h (u + pairCharge x y) = r * g u :=
    (mul_div_cancel₀ _ hr'.ne').symm
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, c, hc, ht, ht', he⟩ := hr
  let a := fun i : Option E ↦ i.elim (e x) src
  let b := fun i : Option E ↦ i.elim (e y) dst
  let t' := fun i : Option E ↦ i.elim s t
  refine ⟨g, r, ⟨?_, V, Option E, fV, dV, inferInstance, e, a, b, t', c * r, mul_pos hc hr', ?_,
    ?_, ?_⟩, hg⟩
  · simp only [g, zero_add, h₀]
    exact div_self hr'.ne'
  · rintro (_ | i)
    · exact hs
    exact ht i
  · rintro (_ | i)
    · exact hs'
    exact ht' i
  intro u
  rw [mul_assoc, ← hg, mul_add, mul_left_comm c s, he, he, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hw : weight a b t' σ =
      (1 + s * (((σ (e x) : ℤ) : ℝ) * ((σ (e y) : ℤ) : ℝ))) * weight src dst t σ := by
    rw [weight_apply, Fintype.prod_option, weight_apply, bond_apply]
    simp only [bond_apply]
    rfl
  rw [hw, chi_add, pairCharge, chi_add, chi_single, chi_single]
  simp only [Function.comp_apply]
  ring

private theorem new_spin (x : J) (u : 𝕁) (σ : J → ℤˣ) (k : ℝ) :
    (∑ z : ℤˣ, chi u (Function.update σ x z) * (1 + k * (((z : ℤ) : ℝ) *
      ((σ x : ℤ) : ℝ)))) = 2 * (if u x = 0 then 1 else k) * chi u σ := by
  let c := ∏ j ∈ univ.erase x, if u j = 0 then 1 else ((σ j : ℤ) : ℝ)
  have he (z : ℤˣ) : chi u (Function.update σ x z) =
      (if u x = 0 then 1 else ((z : ℤ) : ℝ)) * c := by
    rw [chi, ← mul_prod_erase _ _ (mem_univ x), Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hu : (univ : Finset ℤˣ) = {1, -1} := by
    ext z
    simp [Int.units_eq_one_or z]
  have hn : (1 : ℤˣ) ≠ -1 := by decide
  have he' := he (σ x)
  rw [Function.update_eq_self] at he'
  rw [hu, sum_pair hn, he, he, he']
  split_ifs <;> push_cast <;> ring

private def extra (σ : V → ℤˣ) (z : ℤˣ) (i : Option V) : ℤˣ := i.elim z σ

private theorem sum_extra (F : (Option V → ℤˣ) → ℝ) :
    (∑ σ, F σ) = ∑ σ : V → ℤˣ, ∑ z : ℤˣ, F (extra σ z) := by
  let e : (Option V → ℤˣ) ≃ ℤˣ × (V → ℤˣ) := Equiv.piOptionEquivProd
  rw [← Equiv.sum_comp e.symm F, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun z _ ↦ congrArg _ ?_
  funext i
  cases i <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype J] in
private def moved (e : J ↪ V) (x : J) : J ↪ Option V where
  toFun := Function.update (some ∘ e) x none
  inj' := by
    intro i j h
    by_cases hi : i = x <;> by_cases hj : j = x <;>
      simp_all [Function.update_of_ne, e.injective.eq_iff]

omit [Fintype V] [DecidableEq V] [Fintype J] in
private theorem extra_moved (e : J ↪ V) (x : J) (σ : V → ℤˣ) (z : ℤˣ) :
    extra σ z ∘ moved e x = Function.update (σ ∘ e) x z := by
  funext j
  by_cases hj : j = x
  · subst j
    rw [Function.update_self]
    change extra σ z (Function.update (some ∘ e) x none x) = z
    rw [Function.update_self]
    rfl
  change extra σ z (Function.update (some ∘ e) x none j) = _
  rw [Function.update_of_ne hj, Function.update_of_ne hj]
  rfl

omit [DecidableEq J] in
/-- For `0 ≤ s ≤ 1`, the function `u ↦ h u + s * (−1)^{u x} * h u` is a multiple of a correlation
function of a finite ferromagnetic Ising graph, in which a new vertex joined to `x` is observed
instead of `x`. -/
theorem Realized.move (hr : Realized h) (x : J) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ (g : 𝕁 → ℝ) (r : ℝ), Realized g ∧
      ∀ u, h u + s * ((if u x = 0 then 1 else -1) * h u) = r * g u := by
  classical
  let k := (1 - s) / (1 + s)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hs') (by positivity)
  have hk' : k ≤ 1 := (div_le_one (by positivity : 0 < 1 + s)).2 (by linarith)
  let g (u : 𝕁) := (if u x = 0 then 1 else k) * h u
  have hg (u) : h u + s * ((if u x = 0 then 1 else -1) * h u) = (1 + s) * g u := by
    unfold g
    split_ifs
    · ring
    rw [← mul_assoc (1 + s), show (1 + s) * k = 1 - s from mul_div_cancel₀ _ (by positivity)]
    ring
  obtain ⟨h₀, V, E, fV, dV, fE, e, src, dst, t, c, hc, ht, ht', he⟩ := hr
  let a := fun i : Option E ↦ i.elim none (some ∘ src)
  let b := fun i : Option E ↦ i.elim (some (e x)) (some ∘ dst)
  let t' := fun i : Option E ↦ i.elim k t
  refine ⟨g, 1 + s, ⟨?_, Option V, Option E, inferInstance, inferInstance, inferInstance,
    moved e x, a, b, t', 2 * c, by positivity, ?_, ?_, ?_⟩, hg⟩
  · simp [g, h₀]
  · rintro (_ | i)
    · exact hk
    exact ht i
  · rintro (_ | i)
    · exact hk'
    exact ht' i
  intro u
  rw [sum_extra]
  have hw (σ : V → ℤˣ) (z : ℤˣ) : weight a b t' (extra σ z) =
      (1 + k * (((z : ℤ) : ℝ) * ((σ (e x) : ℤ) : ℝ))) * weight src dst t σ := by
    rw [weight_apply, Fintype.prod_option, weight_apply, bond_apply]
    simp only [bond_apply]
    rfl
  unfold g
  rw [mul_mul_mul_comm, he, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [extra_moved, hw, ← mul_assoc _ _ (weight src dst t σ), ← sum_mul]
  exact congrArg (· * weight src dst t σ) (new_spin x u (σ ∘ e) k).symm

end LGT.Ising.Boundary
