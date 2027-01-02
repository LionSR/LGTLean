/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.TranslationSpectrum

/-!
# Eigenstates with prescribed momenta in two directions

Let `H` be a Hamiltonian on `ℓ²(Ω)`, `Ω` a finite set of spin configurations, with simple ground
state `ψ` and energy `E` (`LGT.Winding.IsFlipHamiltonian`). Let `H` commute with two translations
`T` and `S` that leave `ψ` invariant, in the sense that it preserves their eigenspaces
(`PreservesMomenta`), and let `T^L` be the global spin flip `U`. A function `f` with
`f ∘ T = z f`, `f ∘ S = w f`, `z ≠ 1`, `z^L = 1`, `f ψ ≠ 0` and `b flipForm ψ τ f ≤ u ‖f ψ‖²`
gives a normalized eigenvector of `H` with the same eigenvalues `z`, `w` under the translations,
invariant under `U`, and with energy in `(E, E + u]`.

Eigenvectors with different pairs `(z, w)` are orthogonal. `HasMomentumStates H U T S E C u`
expresses that there are at least `C` orthonormal eigenvectors of this kind with distinct pairs
`(z, w)`, `z ≠ 1`. We show that it suffices to give one eigenvector for each element of a set of
at least `C` pairs of arguments.

## Main definitions

* `LGT.Winding.PreservesMomenta`, `LGT.Winding.HasMomentumStates`.

## Main results

* `LGT.Winding.IsFlipHamiltonian.exists_joint_state`: an eigenvector for a given pair of momenta.
* `LGT.Winding.hasMomentumStates_of_args`: many eigenvectors from distinct pairs of arguments.
-/

open Finset AddChar
open scoped InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T S : Equiv.Perm Ω} {b E u : ℝ}
  {L N : ℕ} [NeZero N]

/-- The operator `H` maps every eigenspace `{v : v ∘ T = z v}` of the translation `T` into itself.
-/
def PreservesMomenta (H : Module.End ℂ (EuclideanSpace ℂ Ω)) (T : Equiv.Perm Ω) : Prop :=
  ∀ (z : ℂ) (v : EuclideanSpace ℂ Ω), (∀ x, v (T x) = z * v x) →
    ∀ x, H v (T x) = z * H v x

/-- There are at least `C` orthonormal eigenvectors of `H`, invariant under the global flip `U`,
with energies in `(E, E + u]`, which are eigenvectors of the translations `T` and `S` with
distinct pairs of eigenvalues `(z, w)` and `z ≠ 1`. -/
def HasMomentumStates (H : Module.End ℂ (EuclideanSpace ℂ Ω)) (U : Ω → Ω)
    (T S : Equiv.Perm Ω) (E C u : ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ) (z w : Fin m → ℂ),
    C ≤ m ∧ Orthonormal ℂ v ∧ Function.Injective (fun i ↦ (z i, w i)) ∧
    ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧ e i ≤ E + u ∧
      H (v i) = (e i : ℂ) • v i ∧ z i ≠ 1 ∧
      (∀ x, v i (T x) = z i * v i x) ∧ ∀ x, v i (S x) = w i * v i x

/-- Let `z ≠ 1`, `z^L = 1`, and let `f` have the eigenvalues `z` under `T` and `w` under `S`, with
`f ψ ≠ 0` and `b flipForm ψ τ f ≤ u ‖f ψ‖²`. Then `H` has a normalized eigenvector with the same
eigenvalues, invariant under `U`, with energy in `(E, E + u]`. -/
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

/-- Let `D` be a set of at least `C` pairs of real numbers, each the pair of arguments of unit
complex numbers `z ≠ 1` and `w` for which `H` has a normalized eigenvector with these eigenvalues
under `T` and `S`, invariant under `U`, with energy in `(E, E + u]`. Then
`HasMomentumStates H U T S E C u`. -/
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
