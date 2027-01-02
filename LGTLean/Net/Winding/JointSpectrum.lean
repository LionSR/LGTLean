/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.TranslationSpectrum

/-!
# Resolving both momenta of a twisted spin system

A trial vector which transforms by two translation characters gives
a true eigenvector with the same two characters, provided the joint
eigenspace is invariant. Distinct pairs are orthogonal. We use a
nontrivial first character to exclude the simple ground state.
-/

open Finset AddChar
open scoped InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T S : Equiv.Perm Ω} {b E u : ℝ}
  {L N : ℕ} [NeZero N]

/-- The Hamiltonian preserves the translation eigenspaces. -/
def PreservesMomenta (H : Module.End ℂ (EuclideanSpace ℂ Ω)) (T : Equiv.Perm Ω) : Prop :=
  ∀ (z : ℂ) (v : EuclideanSpace ℂ Ω), (∀ x, v (T x) = z * v x) →
    ∀ x, H v (T x) = z * H v x

/-- At least `C` orthonormal even eigenstates strictly above `E`, with
energy increment at most `u`. All pairs of momenta are distinct and
the first momentum is nontrivial. -/
def HasMomentumStates (H : Module.End ℂ (EuclideanSpace ℂ Ω)) (U : Ω → Ω)
    (T S : Equiv.Perm Ω) (E C u : ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ) (z w : Fin m → ℂ),
    C ≤ m ∧ Orthonormal ℂ v ∧ Function.Injective (fun i ↦ (z i, w i)) ∧
    ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧ e i ≤ E + u ∧
      H (v i) = (e i : ℂ) • v i ∧ z i ≠ 1 ∧
      (∀ x, v i (T x) = z i * v i x) ∧ ∀ x, v i (S x) = w i * v i x

theorem IsFlipHamiltonian.exists_joint_state
    (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (ht : ∀ x, T^[L] x = U x) (hHT : PreservesMomenta H T) (hHS : PreservesMomenta H S)
    {z w : ℂ} (hz : z ≠ 1) (hzL : z ^ L = 1) {f : Ω → ℂ}
    (hf : ∀ x, f (T x) = z * f x) (hg : ∀ x, f (S x) = w * f x)
    (hn : 0 < ‖trial ψ f‖ ^ 2)
    (he : b * flipForm ψ τ f ≤ u * ‖trial ψ f‖ ^ 2) :
    ∃ (v : EuclideanSpace ℂ Ω) (e : ℝ),
      ‖v‖ = 1 ∧ (∀ x, v (U x) = v x) ∧ E < e ∧ e ≤ E + u ∧
      H v = (e : ℂ) • v ∧ (∀ x, v (T x) = z * v x) ∧ ∀ x, v (S x) = w * v x := by
  let V := translationSpace T z ⊓ translationSpace S w
  have inv : ∀ y ∈ V, H y ∈ V := fun y hy ↦ ⟨hHT z y hy.1, hHS w y hy.2⟩
  have hx : trial ψ f ∈ V := ⟨fun x ↦ by simp [hf, hT, mul_assoc],
    fun x ↦ by simp [hg, hS, mul_assoc]⟩
  obtain ⟨v, e, hv, hv', hel, heu, heig⟩ := A.exists_state_in hT hz V inv inf_le_left hx hn he
  have hvT := (translationSpace_mem.mp hv'.1)
  refine ⟨v, e, hv, ?_, hel, heu, heig, hvT, hv'.2⟩
  intro x
  rw [← ht, perm_iterate hvT, hzL, one_mul]

/-- A set of distinct pairs of principal arguments with a normalized
eigenvector at each pair gives the full count, with no projection loss. -/
theorem hasMomentumStates_of_args (D : Finset (ℝ × ℝ)) {C : ℝ} (hc : C ≤ #D)
    (h : ∀ a ∈ D, ∃ (v : EuclideanSpace ℂ Ω) (e : ℝ) (z w : ℂ),
      a = (z.arg, w.arg) ∧ ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ x, v (U x) = v x) ∧ E < e ∧ e ≤ E + u ∧
      H v = (e : ℂ) • v ∧ z ≠ 1 ∧ (∀ x, v (T x) = z * v x) ∧ ∀ x, v (S x) = w * v x) :
    HasMomentumStates H U T S E C u := by
  let a (i : Fin #D) := D.equivFin.symm i
  choose v e z w he hz hw hv hspec using fun i ↦ h (a i) (a i).property
  have hi : Function.Injective (fun i ↦ (z i, w i)) := by
    intro i j hij
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    apply D.equivFin.symm.injective
    apply Subtype.ext
    change (a i).val = (a j).val
    rw [he i, he j, h₁, h₂]
  refine ⟨#D, v, e, z, w, hc, ⟨hv, ?_⟩, hi, hspec⟩
  intro i j hij
  have hT (i) := (hspec i).2.2.2.2.2.1
  have hS (i) := (hspec i).2.2.2.2.2.2
  by_cases h : z i = z j
  · have hh : w i ≠ w j := fun hh ↦ hij (hi (Prod.ext h hh))
    exact perm_orthogonal (hS i) (hS j) (hw i) hh
  exact perm_orthogonal (hT i) (hT j) (hz i) h

end LGT.Winding
