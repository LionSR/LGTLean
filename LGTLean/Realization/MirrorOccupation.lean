/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.MirrorPhase

/-!
# The mirror image of a function of the occupied modes

The exchange of particles and holes maps the state with the occupied modes `t` to a multiple of the
state with the occupied modes `tᶜ` (`LGT.FermionFock.fockMatrix_mirrorVertex_eq_zero`). So the
mirror image of the multiplication with a function `f(t)` of the occupied modes of one half is the
multiplication with `f(tᶜ)‾` (`LGT.RepFunctions.isReflected_diagonal`). For the numbers of fermions
this is `n_v ↦ N - n_v`.
-/

open Matrix ManyBody
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The reflection maps the occupied modes to their complement.** -/
theorem fockMatrix_mirrorVertex_eq_zero (σ : Bool) {s t : Finset n} (h : s ≠ tᶜ) :
    fockMatrix (mirrorVertex n σ) s t = 0 := by
  -- the operators of a mode under the reflection
  have h1 : ∀ a, mirrorVertex n σ * (c a * cdag a) = cdag a * c a * mirrorVertex n σ := fun a ↦ by
    rw [← mul_assoc, mirrorVertex_mul_c, mul_assoc, mirrorVertex_mul_cdag, ← mul_assoc]
    cases σ <;> simp
  have h2 : ∀ a, mirrorVertex n σ * (cdag a * c a) = c a * cdag a * mirrorVertex n σ := fun a ↦ by
    rw [← mul_assoc, mirrorVertex_mul_cdag, mul_assoc, mirrorVertex_mul_c, ← mul_assoc]
    cases σ <;> simp
  -- the diagonal operators in the occupation basis
  have hn : ∀ (a : n) (x : Fock n), (basis n).repr ((cdag a * c a) x) s =
      if a ∈ s then (basis n).repr x s else 0 := fun a x ↦ by
    have h3 : Finsupp.lapply s ∘ₗ (basis n).repr.toLinearMap ∘ₗ number a =
        (if a ∈ s then (1 : ℂ) else 0) • (Finsupp.lapply s ∘ₗ (basis n).repr.toLinearMap) :=
      (basis n).ext fun u ↦ by
        change (basis n).repr (number a (basis n u)) s =
          (if a ∈ s then (1 : ℂ) else 0) * (basis n).repr (basis n u) s
        rw [number_basis]
        by_cases hu : u = s
        · subst hu
          split_ifs <;> simp
        · split_ifs <;> simp [hu]
    have h4 := LinearMap.congr_fun h3 x
    change (basis n).repr (number a x) s =
      (if a ∈ s then (1 : ℂ) else 0) * (basis n).repr x s at h4
    rw [number] at h4
    rw [h4]
    split_ifs <;> simp
  have hn' : ∀ (a : n) (x : Fock n), (basis n).repr ((c a * cdag a) x) s =
      if a ∈ s then 0 else (basis n).repr x s := fun a x ↦ by
    have h3 : (c a * cdag a) x = x - (cdag a * c a) x := by
      rw [eq_sub_iff_add_eq, ← LinearMap.add_apply, c_cdag_self, one_apply_eq_self]
    rw [h3, map_sub, Finsupp.sub_apply, hn]
    split_ifs <;> simp
  rw [fockMatrix_apply]
  obtain ⟨a, ha⟩ : ∃ a, ¬(a ∈ s ↔ a ∉ t) := by
    by_contra h0
    push Not at h0
    exact h (Finset.ext fun a ↦ by rw [Finset.mem_compl]; exact h0 a)
  by_cases hs : a ∈ s
  · have ht : a ∈ t := by
      by_contra ht
      exact ha ⟨fun _ ↦ ht, fun _ ↦ hs⟩
    have h3 := LinearMap.congr_fun (h1 a) (basis n t)
    rw [mul_apply_eq_comp, mul_apply_eq_comp (c a), cdag_basis_of_mem ht, map_zero, map_zero,
      mul_apply_eq_comp] at h3
    have h4 := hn a (mirrorVertex n σ (basis n t))
    rw [← h3, map_zero, ite_eq_left hs] at h4
    exact h4.symm
  · have ht : a ∉ t := fun ht ↦ ha ⟨fun h5 ↦ absurd h5 hs, fun h5 ↦ absurd ht h5⟩
    have h3 := LinearMap.congr_fun (h2 a) (basis n t)
    rw [mul_apply_eq_comp, mul_apply_eq_comp (cdag a), c_basis_of_notMem ht, map_zero, map_zero,
      mul_apply_eq_comp] at h3
    have h4 := hn' a (mirrorVertex n σ (basis n t))
    rw [← h3, map_zero, ite_eq_right hs] at h4
    exact h4.symm

variable {V : Type*} [Fintype V] [DecidableEq V] (r : V → ℕ)

/-- **The mirror image of a function of the occupied modes.** -/
theorem mirrorVertices_mul_diagonal (f : (V → Finset n) → ℂ) :
    conjMatrix (diagonal f) * mirrorVertices n r =
      mirrorVertices n r * diagonal fun t ↦ star (f fun v ↦ (t v)ᶜ) := by
  have h1 : conjMatrix (diagonal f) = diagonal fun s ↦ star (f s) := by
    ext s t
    by_cases hst : s = t <;> simp [hst]
  ext s t
  rw [h1, Matrix.diagonal_mul, Matrix.mul_diagonal, mirrorVertices, piKronecker_apply]
  by_cases h : ∀ v, s v = (t v)ᶜ
  · rw [funext h, mul_comm]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (fockMatrix_mirrorVertex_eq_zero _ hv), mul_zero,
      zero_mul]

/-- The parity commutes with the functions of the occupied modes. -/
theorem parityMatrix_mul_diagonal (f : (V → Finset n) → ℂ) :
    parityMatrix n V * diagonal f = diagonal f * parityMatrix n V := by
  have h : fockMatrix (parity : Module.End ℂ (Fock n)) = diagonal fun s ↦ (-1 : ℂ) ^ s.card := by
    ext s t
    rw [fockMatrix_apply, parity_apply, involute_basis, map_smul, Finsupp.smul_apply,
      (basis n).repr_self, Finsupp.single_apply, diagonal_apply]
    by_cases hst : s = t
    · simp [hst]
    · simp [hst, Ne.symm hst]
  rw [parityMatrix]
  simp only [h, piKronecker_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

end FermionFock

namespace RepFunctions

open FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ev : κ → ℝ} {r : ℝ} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ}
  [Fintype {k // ev k ≤ r}]

/-- **The mirror image of a function of the occupied modes of one half**, with phases. -/
theorem isReflected_diagonal (f : (V → Finset n) → ℂ) :
    IsReflected (mirrorHalfPhase (E := E) b hU ev r rk σ ζ) (vertexPart ev r (diagonal f))
      (vertexPart ev r (diagonal fun t ↦ star (f fun v ↦ (t v)ᶜ))) :=
  (isReflected_vertexPart (mirrorVertices_mul_diagonal rk f)).mul_right_of_eq (by
    have h : phaseMatrix n ζ = diagonal fun s : V → Finset n ↦ ∏ v, ζ v ^ (s v).card := by
      rw [phaseMatrix]
      simp only [cardPhase, piKronecker_diagonal]
    rw [← vertexPart_mul, ← vertexPart_mul, h, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext s
    exact mul_comm _ _)

end RepFunctions

end LGT

end
