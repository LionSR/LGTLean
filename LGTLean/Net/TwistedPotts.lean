/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The quantum Potts model of a finite abelian group on a torus, with twisted boundary conditions

Spins `s v ∈ K`, `K` a finite abelian group, sit at the vertices `v` of the torus `ℤ/M × ℤ/N`. The
bond `(v, false)` joins `v - (0, 1)` and `v`, and `(v, true)` joins `v - (1, 0)` and `v`. For
`γ ∈ K × K` the Hamiltonian on **all** functions of the spins is

`H_γ = a Σ_e (1 - B_e) + b Σ_v (1 - E_v)`,

`B_e` the multiplication with `1{(ratio of the two spins of e) · (seam of γ at e) = 1}`, and `E_v`
the mean over the value of the spin `v` (`LGT.TwistedPotts.hamiltonian`). The seam is `γ.1` at the
bonds `((x, 0), false)`, `γ.2` at the bonds `((0, y), true)`, and `1` at all others. For `γ = 1`
this is the Potts model with `|K|` colours; it depends on the group only through its order.

* `LGT.TwistedPotts.invariant`: the functions that are invariant under the multiplication of all
  spins with one element of `K`, preserved by `H_γ` (`hamiltonian_mem_invariant`).
* `LGT.TwistedPotts.ratio_eq_iff`: two configurations have the same ratios at all bonds if and only
  if they differ by such a multiplication.

The bonds are numbered in this way since `LGT.TwistedPotts` is the dual of a gauge theory on the
torus: the vertex `v` is the plaquette with the corner `v`, and the bond `e` crosses the link `e`.
The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

noncomputable section

namespace LGT.TwistedPotts

variable {K : Type*} [CommGroup K] {M N : ℕ}

/-- The ratio of the two spins of a bond. -/
def ratio (s : ZMod M × ZMod N → K) (e : (ZMod M × ZMod N) × Bool) : K :=
  if e.2 then s (e.1.1 - 1, e.1.2) * (s e.1)⁻¹ else s e.1 * (s (e.1.1, e.1.2 - 1))⁻¹

/-- The seam of a twist. -/
def seam (γ : K × K) (e : (ZMod M × ZMod N) × Bool) : K :=
  if e.2 then (if e.1.1 = 0 then γ.2 else 1) else if e.1.2 = 0 then γ.1 else 1

theorem ratio_mul (k : K) (s : ZMod M × ZMod N → K) (e : (ZMod M × ZMod N) × Bool) :
    ratio (fun v ↦ k * s v) e = ratio s e := by
  have h : ∀ a b : K, k * a * (k * b)⁻¹ = a * b⁻¹ := fun a b ↦ by
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  unfold ratio
  split_ifs <;> exact h _ _

open scoped Classical in
/-- The projection on the configurations with an ordered bond `e`, for the twist `γ`. -/
def bondProj (γ : K × K) (e : (ZMod M × ZMod N) × Bool) :
    Module.End ℂ ((ZMod M × ZMod N → K) → ℂ) where
  toFun φ s := if ratio s e * seam γ e = 1 then φ s else 0
  map_add' φ φ' := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c φ := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

open scoped Classical in
theorem bondProj_apply (γ : K × K) (e : (ZMod M × ZMod N) × Bool)
    (φ : (ZMod M × ZMod N → K) → ℂ) (s : ZMod M × ZMod N → K) :
    bondProj γ e φ s = if ratio s e * seam γ e = 1 then φ s else 0 := rfl

open scoped Classical in
/-- The projection on the configurations with an ordered bond `e`, for any twists `t` of the
bonds. -/
def linkProj (t : (ZMod M × ZMod N) × Bool → K) (e : (ZMod M × ZMod N) × Bool) :
    Module.End ℂ ((ZMod M × ZMod N → K) → ℂ) where
  toFun φ s := if ratio s e * t e = 1 then φ s else 0
  map_add' φ φ' := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c φ := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

open scoped Classical in
theorem linkProj_apply (t : (ZMod M × ZMod N) × Bool → K) (e : (ZMod M × ZMod N) × Bool)
    (φ : (ZMod M × ZMod N → K) → ℂ) (s : ZMod M × ZMod N → K) :
    linkProj t e φ s = if ratio s e * t e = 1 then φ s else 0 := rfl

theorem linkProj_seam (γ : K × K) (e : (ZMod M × ZMod N) × Bool) :
    linkProj (seam γ) e = bondProj γ e := rfl

variable [Fintype K]

/-- The mean over the values of the spin at `v`. -/
def siteMean (v : ZMod M × ZMod N) : Module.End ℂ ((ZMod M × ZMod N → K) → ℂ) where
  toFun φ s := (Fintype.card K : ℂ)⁻¹ * ∑ k, φ (update s v k)
  map_add' φ φ' := by
    funext s
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' c φ := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

theorem siteMean_apply (v : ZMod M × ZMod N) (φ : (ZMod M × ZMod N → K) → ℂ)
    (s : ZMod M × ZMod N → K) :
    siteMean v φ s = (Fintype.card K : ℂ)⁻¹ * ∑ k, φ (update s v k) := rfl

variable [NeZero M] [NeZero N]

/-- **The Potts Hamiltonian with the twists `t` of the bonds**, on all functions of the spins. -/
def linkHamiltonian (t : (ZMod M × ZMod N) × Bool → K) (a b : ℂ) :
    Module.End ℂ ((ZMod M × ZMod N → K) → ℂ) :=
  a • ∑ e, (1 - linkProj t e) + b • ∑ v, (1 - siteMean v)

theorem linkHamiltonian_apply (t : (ZMod M × ZMod N) × Bool → K) (a b : ℂ)
    (φ : (ZMod M × ZMod N → K) → ℂ) (s : ZMod M × ZMod N → K) : linkHamiltonian t a b φ s =
      a * ∑ e, (φ s - linkProj t e φ s) + b * ∑ v, (φ s - siteMean v φ s) := by
  simp only [linkHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, one_apply_eq_self, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    Pi.sub_apply, smul_eq_mul]

/-- **The Potts Hamiltonian with the twist `γ`**, on all functions of the spins. -/
def hamiltonian (γ : K × K) (a b : ℂ) : Module.End ℂ ((ZMod M × ZMod N → K) → ℂ) :=
  a • ∑ e, (1 - bondProj γ e) + b • ∑ v, (1 - siteMean v)

theorem linkHamiltonian_seam (γ : K × K) (a b : ℂ) :
    linkHamiltonian (M := M) (N := N) (seam γ) a b = hamiltonian γ a b := rfl

theorem hamiltonian_apply (γ : K × K) (a b : ℂ) (φ : (ZMod M × ZMod N → K) → ℂ)
    (s : ZMod M × ZMod N → K) : hamiltonian γ a b φ s =
      a * ∑ e, (φ s - bondProj γ e φ s) + b * ∑ v, (φ s - siteMean v φ s) :=
  linkHamiltonian_apply (seam γ) a b φ s

/-- The functions that are invariant under the global group. -/
def invariant (K : Type*) [CommGroup K] (M N : ℕ) :
    Submodule ℂ ((ZMod M × ZMod N → K) → ℂ) where
  carrier := {φ | ∀ (k : K) s, φ (fun v ↦ k * s v) = φ s}
  add_mem' h h' k s := by rw [Pi.add_apply, Pi.add_apply, h, h']
  zero_mem' _ _ := rfl
  smul_mem' c φ h k s := by rw [Pi.smul_apply, Pi.smul_apply, h]

theorem linkHamiltonian_mem_invariant (t : (ZMod M × ZMod N) × Bool → K) (a b : ℂ)
    {φ : (ZMod M × ZMod N → K) → ℂ} (h : φ ∈ invariant K M N) :
    linkHamiltonian t a b φ ∈ invariant K M N := fun k s ↦ by
  have h1 : ∀ e, linkProj t e φ (fun v ↦ k * s v) = linkProj t e φ s := fun e ↦ by
    rw [linkProj_apply, linkProj_apply, ratio_mul, h k s]
  have h2 : ∀ v, siteMean v φ (fun v ↦ k * s v) = siteMean v φ s := fun v ↦ by
    rw [siteMean_apply, siteMean_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ fun l ↦ ?_
    rw [← h k (update s v ((Equiv.mulLeft k⁻¹) l))]
    congr 1
    funext v'
    by_cases hv : v' = v
    · subst hv
      simp
    · simp [update_of_ne hv]
  rw [linkHamiltonian_apply, linkHamiltonian_apply, h k s]
  simp only [h1, h2]

theorem hamiltonian_mem_invariant (γ : K × K) (a b : ℂ) {φ : (ZMod M × ZMod N → K) → ℂ}
    (h : φ ∈ invariant K M N) : hamiltonian γ a b φ ∈ invariant K M N :=
  linkHamiltonian_mem_invariant (seam γ) a b h

omit [Fintype K] in
/-- **The ratios determine the spins** up to a global multiplication. -/
theorem ratio_eq_iff {s s' : ZMod M × ZMod N → K} :
    ratio s' = ratio s ↔ ∃ k, s' = fun v ↦ k * s v := by
  constructor
  · intro h
    have hc : ∀ a b c d : K, a * b⁻¹ = c * d⁻¹ → b * d⁻¹ = a * c⁻¹ := fun a b c d h ↦ by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at h ⊢
      rw [h, mul_comm]
    -- a function on a cycle that does not change in a step is constant
    have hZ : ∀ {n : ℕ} [NeZero n] (f : ZMod n → K), (∀ x, f (x - 1) = f x) → ∀ x, f x = f 0 :=
      fun {n} _ f hf x ↦ by
        rw [← ZMod.natCast_zmod_val x]
        generalize x.val = a
        induction a with
        | zero => rw [Nat.cast_zero]
        | succ a ih => rw [← ih, ← hf, Nat.cast_succ, add_sub_cancel_right]
    set t : ZMod M × ZMod N → K := fun v ↦ s' v * (s v)⁻¹ with ht
    have h1 : ∀ x y, t (x, y - 1) = t (x, y) := fun x y ↦ by
      have h2 := congrFun h ((x, y), false)
      simp only [ratio, Bool.false_eq_true, ite_false] at h2
      exact hc _ _ _ _ h2
    have h2 : ∀ x y, t (x - 1, y) = t (x, y) := fun x y ↦ by
      have h2 := congrFun h ((x, y), true)
      simp only [ratio, ite_true] at h2
      exact (hc _ _ _ _ h2).symm
    refine ⟨t (0, 0), funext fun v ↦ ?_⟩
    have h3 : t v = t (0, 0) := (hZ (fun y ↦ t (v.1, y)) (h1 v.1) v.2).trans
      (hZ (fun x ↦ t (x, 0)) (fun x ↦ h2 x 0) v.1)
    rw [← h3, ht]
    exact (inv_mul_cancel_right _ _).symm
  · rintro ⟨k, rfl⟩
    exact funext fun e ↦ ratio_mul k s e

end LGT.TwistedPotts

end
