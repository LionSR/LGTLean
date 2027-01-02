/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Homogeneity
import LGTLean.Examples.IsingBoundary.SectorMap

/-!
# Internal gaps in the zero-charge zero-winding physical sector

The ordinary Hamiltonian has a simple lowest state separated by an
inverse polynomial at every coupling, including the transition. A
single reversal of the plaquette sign leads to the same conclusion
at and above the threshold. In the latter statement all energies are
measured from the minimum for that reversal.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b d : ℝ}

theorem sign_trivial :
    (torusSign (l := L) ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) = fun _ ↦ 1 := by
  have he : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext j
    fin_cases j <;> rfl
  rw [he, torusSign_one]

theorem hasUntwistedGap_of_even (hb : 0 < b) (h : HasEvenGap L a b d) :
    HasUntwistedGap L (couplings (L := L) a b).interaction.hamiltonian d := by
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  obtain ⟨i, hi⟩ := Finite.exists_max M.eigenvalues
  have hq : M.eigenfunction i ≠ 0 := by
    intro he
    have hu := sum_eigenfunction_sq a b i
    change ∑ U, M.eigenfunction i U ^ 2 = 1 at hu
    simp [he] at hu
  refine hasUntwistedGap_of_parity (a := a) (b := b) (ε := 1) hq
    (by simpa only [one_mul] using (twistedMatrix_top _ a hb hi).2)
    (M.mulVec_eigenfunction i) (fun f hf ho ↦ h i hi f (by simpa only [one_mul] using hf) ho)
    (fun _ ↦ 1) (by simp) (by simp) (by simp) fun x hx ↦ ?_
  refine ⟨_, twistedDualHamiltonian_mem_dualConstraint 1 a b hx,
    LinearMap.congr_fun (hamiltonian_comp_torusDualityMap 1 a b) x, fun U ↦ ?_⟩
  have he := congrFun (dualFourier_twistedDualHamiltonian 1 a b x) U
  simpa only [one_mul, sign_trivial, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] using he

theorem hasUntwistedGap_of_odd (h : HasGapAboveOdd L a b d) (p : ZMod L × ZMod L) :
    HasUntwistedGap L (frustratedHamiltonian L a b p) d := by
  obtain ⟨s, q, hq, hp, hs, hg⟩ := h
  let P := vertexEquiv L p
  refine hasUntwistedGap_of_parity (a := a) (b := b) (ε := -1) hq
    (by simpa only [neg_one_mul] using hp) hs
    (fun f hf ↦ (hg f (by simpa only [neg_one_mul] using hf)).2)
    (fun U ↦ (sgn (U P) : ℂ)) (fun _ ↦ signR_mul_self _) ?_ (by norm_num) fun x hx ↦ ?_
  · intro U
    have he : sgn (flipAll U P) = -sgn (U P) := signR_ofAdd_mul _
    simp [he]
  refine ⟨_, Submodule.add_mem _ (twistedDualHamiltonian_mem_dualConstraint 1 a b hx)
    (Submodule.smul_mem _ _ (dualZ_mem_dualConstraint p hx)),
    frustratedHamiltonian_torusDualityMap 1 a b p x, fun U ↦ ?_⟩
  simpa only [sign_trivial] using dualFourier_frustrated 1 a b p x U

/-- All relative electric couplings, with a universal constant. -/
theorem uniform_untwisted_gap : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
    ∀ a b : ℝ, 0 ≤ a → 0 < b →
      HasUntwistedGap L (couplings (L :=
        L) a b).interaction.hamiltonian (c * b / (L : ℝ) ^ 38) := by
  obtain ⟨c, hc, h⟩ := uniform_even
  exact ⟨c, hc, fun L _ a b ha hb ↦ hasUntwistedGap_of_even hb (h L a b ha hb)⟩

/-- At the sharp topological transition and on its confined side
the first spacing for a single reversed plaquette has the same
inverse-polynomial lower bound in each position. -/
theorem exists_sharp_untwisted_gaps : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β| : ℝ) ↔ a < l * |β|) ∧
    (l * |β| ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      HasUntwistedGap L (couplings (L := L) a (2 * |β| : ℝ)).interaction.hamiltonian
        (c / (L : ℝ) ^ 38) ∧ ∀ p : ZMod L × ZMod L,
      HasUntwistedGap L (frustratedHamiltonian L a (2 * |β| : ℝ) p) (c / (L : ℝ) ^ 38)) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_internal_gaps
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun hu ↦ ?_⟩⟩
  obtain ⟨c, hc, hg⟩ := (h ha hβ).2 hu
  exact ⟨c, hc, fun L _ ↦ ⟨hasUntwistedGap_of_even
    (mul_pos two_pos (abs_pos.mpr hβ.ne)) (hg L).1, hasUntwistedGap_of_odd (hg L).2⟩⟩

end LGT.Z2
