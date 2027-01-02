/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Homogeneity
import LGTLean.Examples.IsingBoundary.SectorMap

/-!
# Gaps of the ℤ₂ gauge theory in the sector without charges and winding

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector. `HasUntwistedGap L H d`
says that `H` has in this sector an eigenvector `ψ` with a real eigenvalue `E`, and that every
eigenvector there is a multiple of `ψ` or has a real eigenvalue at least `E + d`. For `d > 0` the
lowest energy `E` is therefore simple, and all others are larger by at least `d`.

On the untwisted sector the gauge Hamiltonian is unitarily equivalent, up to an additive constant,
to the transverse-field Ising Hamiltonian `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)` of the
periodic square `(ℤ/L)²` on functions that are even under the flip of all spins.
`periodicMatrix L a b` is the matrix `M = −H`. Hence the inverse polynomial bounds for the Ising
model carry over.

* There is a universal `c > 0` such that the gauge Hamiltonian has a gap at least `c b/L³⁸` in the
  untwisted sector, for all `a ≥ 0`, `b > 0` and `L ≥ 1`.
* Reverse the sign of the plaquette term at one plaquette `p` (`frustratedHamiltonian L a b p`).
  This corresponds to the functions that are odd under the flip of all spins. At and above the
  transition the lowest energy in the untwisted sector is again simple, with a gap at least `c/L³⁸`
  above it. The gap is measured from the lowest energy of this operator, not from that of the gauge
  Hamiltonian.

## Main results

* `LGT.Z2.hasUntwistedGap_of_even`, `LGT.Z2.hasUntwistedGap_of_odd`: the transfer from the Ising
  model.
* `LGT.Z2.uniform_untwisted_gap`: the bound for all couplings.
* `LGT.Z2.exists_sharp_untwisted_gaps`: the bounds at and above the transition.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b d : ℝ}

/-- In the trivial winding sector all signs of the bonds of the dual Ising model are `+1`. -/
theorem sign_trivial :
    (torusSign (l := L) ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) = fun _ ↦ 1 := by
  have he : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext j
    fin_cases j <;> rfl
  rw [he, torusSign_one]

/-- For `b > 0`, if the dual Ising matrix has a gap `d` on even functions above its ground state
(`HasEvenGap L a b d`), then the gauge Hamiltonian has the gap `d` in the untwisted sector. -/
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

/-- If the dual Ising matrix has a gap `d` above its lowest odd state (`HasGapAboveOdd L a b d`),
then the gauge Hamiltonian with the reversed sign at one plaquette `p` has the gap `d` in the
untwisted sector, for every `p`. -/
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

/-- **A gap at all couplings.** There is `c > 0` such that for all `L ≥ 1`, `a ≥ 0` and `b > 0` the
lowest energy of the gauge Hamiltonian in the untwisted sector is simple and lies at least `c b/L³⁸`
below all other energies of this sector. -/
theorem uniform_untwisted_gap : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
    ∀ a b : ℝ, 0 ≤ a → 0 < b →
      HasUntwistedGap L (couplings (L :=
        L) a b).interaction.hamiltonian (c * b / (L : ℝ) ^ 38) := by
  obtain ⟨c, hc, h⟩ := uniform_even
  exact ⟨c, hc, fun L _ a b ha hb ↦ hasUntwistedGap_of_even hb (h L a b ha hb)⟩

/-- There is `ℓ > 0` such that for `a > 0` and `β < 0` the gauge theory has topological order at
`(a, 2|β|)` if and only if `a < ℓ |β|`. For `a ≥ ℓ |β|` there is `c > 0` such that for all `L ≥ 1`
the gauge Hamiltonian, and also the Hamiltonian with the reversed sign at any one plaquette, has a
simple lowest energy in the untwisted sector with a gap at least `c/L³⁸` above it. -/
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
