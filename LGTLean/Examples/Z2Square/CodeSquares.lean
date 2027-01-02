/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CodeRectangle
import LGTLean.Examples.Z2Square.LongRangeEntanglement

/-!
# Macroscopic local order for the toric code in two fields

Alongside the exponential square estimate in `MacroscopicOrder.lean`, we give a
version on the same code that controls readout and circuit preparation. Fix a fraction
of the side strictly below one. The error in operator norm for all smaller squares is
almost exponential in `L`,
uniform up to any strictly subcritical first-field cutoff. We keep the spectral splitting
exponential and use the original definitions of states, squares and the operator norm.

The argument passes only the two link generators through the coordinate map.
No count of Pauli words on the square enters any bound.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

open ManyBody

variable {O : Module.End ℂ (StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))}
  {ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
  {B η : ℝ} {v : ZMod L × ZMod L} {r : ℕ}

theorem coordinateMatrix_linkZ (e : ℰ) :
    coordinateMatrix (linkEquiv L) (linkZ L e) =
      diagonal (fun x : 𝒞 ↦ ((x e : ℤ) : ℂ)) := by
  refine coordinateMatrix_ext _ fun φ ↦ funext fun x ↦ ?_
  rw [mulVec_diagonal]
  exact linkFun_linkZ e φ x

theorem coordinateMatrix_linkX (e : ℰ) :
    coordinateMatrix (linkEquiv L) (linkX L e) = regularRep ℂ 𝒞 (Pi.mulSingle e (-1)) := by
  refine coordinateMatrix_ext _ fun φ ↦ funext fun x ↦ ?_
  rw [regularRep_mulVec, linkEquiv_apply, linkFun_linkX, linkEquiv_apply, mul_comm x,
    ← Pi.mulSingle_inv, Int.units_inv_eq_self]

/-- **Locality from the two generators.** The statement works for arbitrary sets. -/
theorem coordinateMatrix_supported {S : Set ℰ} {R : Finset ℰ}
    (hS : ∀ e ∈ S, e ∈ R) (hO : O ∈ linkAlgebra S) :
    coordinateMatrix (linkEquiv L) O ∈ (linkNet ℤˣ L).region R := by
  let A := (supportedOperators (fun _ : ℰ ↦ ℤˣ) R).toSubalgebra
  suffices linkAlgebra S ≤ A.comap (coordinateMatrix (linkEquiv L)).toAlgHom from this hO
  refine Algebra.adjoin_le fun P ⟨e, he, hp⟩ ↦ ?_
  change coordinateMatrix (linkEquiv L) P ∈ supportedOperators (fun _ : ℰ ↦ ℤˣ) R
  rcases hp with rfl | rfl
  · rw [coordinateMatrix_linkZ]
    apply ManyBody.diagonal_mem_supportedOperators
    intro x y h
    rw [h e (hS e he)]
  rw [coordinateMatrix_linkX]
  exact regularRep_mem_supportedOperators fun i hi ↦
    Pi.mulSingle_eq_of_ne (by rintro rfl; exact hi (hS _ he)) _

theorem HasNormLE.matrix (hO : HasNormLE O B) (hB : 0 ≤ B) :
    ‖coordinateMatrix (linkEquiv L) O‖ ≤ B :=
  norm_coordinateMatrix_le _ hB hO

theorem IsLowStates.nearlyScalar (hψ : IsLowStates L κ b J h C c g ψ) {ε : ℝ}
    (hs : ScalarCompression (linkCode ψ) (coordinateMatrix (linkEquiv L) O) ε) :
    IsNearlyScalar ψ O ε := by
  have ho := hψ.1
  simp only [stateInner_eq_dot] at ho
  obtain ⟨z, hz⟩ := hs.coordinates ho
  refine ⟨z, fun i j ↦ ?_⟩
  rw [stateInner_eq_dot]
  have h1 := hz i j
  rw [← linkEquiv_apply (ψ j), coordinateMatrix_mulVec, linkEquiv_apply] at h1
  exact h1

/-- **Uniform local indistinguishability throughout a macroscopic square.** -/
theorem IsLowStates.macroscopic (hψ : IsLowStates L κ b J h C c g ψ)
    (hcode : HasUniformCodeBounds (linkCode ψ) g M)
    (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (hr : (r : ℝ) + η * L ≤ L)
    (hO : O ∈ squareAlgebra v r) (hB : 0 ≤ B) (hn : HasNormLE O B) :
    IsNearlyScalar ψ O (B * (regionCost (g / 4) M η *
      Real.exp (-(regionRate (g / 4) M η * nearLinear L)))) := by
  classical
  let R := Finset.univ.filter (InSquare v r)
  have h1 : coordinateMatrix (linkEquiv L) O ∈ (linkNet ℤˣ L).region R :=
    coordinateMatrix_supported (S := {e | InSquare v r e})
      (fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩) hO
  refine hψ.nearlyScalar ((hcode.macroscopic hη hη' hL v hr ?_ h1).mono ?_)
  · intro e he
    obtain ⟨i, j, hi, hj, h⟩ := (Finset.mem_filter.1 he).2
    exact ⟨i, j, hi.le, hj.le, h⟩
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hn.matrix hB)
    (mul_nonneg (regionCost_pos ..).le (Real.exp_pos _).le)

/-- **Macroscopic local order at nonzero second field.** Choose `0 < η ≤ 1`.
The side can grow up to `(1-η)L`. A single four-state family works for
every such choice and every square. Constants are uniform over the signed rectangle,
and the same states obey the distance, readout and preparation bounds. For the
exchanged rectangle apply `IsLowStates.macroscopic` to `exists_codeRectangle`. -/
theorem exists_uniformMacroscopicOrder : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g M : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧ 0 ≤ M ∧
      ∃ L₀ : ℕ, ∃ A a : ℝ → ℝ, (∀ η, 0 < η → 0 < A η ∧ 0 < a η) ∧
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
          ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
            IsLowStates L κ b J h C c g ψ ∧ HasUniformCodeBounds (linkCode ψ) g M ∧
            ∀ η : ℝ, 0 < η → η ≤ 1 → 8 ≤ η * L → ∀ r : ℕ, (r : ℝ) + η * L ≤ L →
              ∀ v : ZMod L × ZMod L, ∀ O ∈ squareAlgebra v r, ∀ B : ℝ, 0 ≤ B → HasNormLE O B →
                IsNearlyScalar ψ O (B * (A η * Real.exp (-(a η * nearLinear L)))) := by
  obtain ⟨l, hl, hcrit, H⟩ := exists_codeRectangle
  refine ⟨l, hl, hcrit, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  obtain ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, h0⟩ := H hb hJ hκ₀
  refine ⟨h₀, C, c, g, M, hh₀, hC, hc, hg, hM, L₀, regionCost (g / 4) M,
    regionRate (g / 4) M, fun η hη ↦ ⟨regionCost_pos .., regionRate_pos (by positivity) hM hη⟩,
    fun L _ hL κ h hκ hh ↦ ?_⟩
  obtain ⟨ψ, hψ, hcode⟩ := ((h0 L hL).2 κ h hκ hh).1.states
  exact ⟨ψ, hψ, hcode, fun _ hη hη' h8 _ hr _ _ hO _ hB hn ↦
    hψ.macroscopic hcode hη hη' h8 hr hO hB hn⟩

end LGT.Z2

end
