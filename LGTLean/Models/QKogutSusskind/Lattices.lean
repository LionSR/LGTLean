/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QKogutSusskind.Defs
import Mathlib.Tactic.Abel

/-!
# The lattices of the `q`-deformed Kogut–Susskind model

* `squareLattice`: the periodic square lattice of T. V. Zache, D. González-Cuadra and P. Zoller,
  arXiv:2304.02527, with every vertex split into two (Fig. 1b, c of the source). At the vertex `s`
  the links to the right and up meet at one of the two new vertices, those to the left and down at
  the other, and a link without electric energy joins them. Every plaquette becomes a hexagon.
* `singlePlaquette`: one square plaquette with an outer link at every corner. With zero flux on the
  outer links it is the example of the source, whose Hamiltonian has the matrix elements `1` of
  `U_□` between neighbouring spins `j`; this is checked in `qPlaquetteAmp_singlePlaquette`.
-/

open Finset TauCeti.SU2

namespace LGT.QDeformed

/-- **The periodic square lattice with split vertices** on a finite group `G` of translations with
the generators `x` and `y`, for example `ZMod L₁ × ZMod L₂`. The link `(0, s)` leads from `s` to
`s + x`, the link `(1, s)` from `s` to `s + y`, and `(2, s)` is the additional link at `s`. -/
def squareLattice {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (x y : G) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x ≠ y) : SpinNetworkLattice (Fin 2 × G) (Fin 3 × G) G where
  vertex v := if v.1 = 0 then ![(2, v.2), (0, v.2), (1, v.2)]
    else ![(2, v.2), (0, v.2 - x), (1, v.2 - y)]
  length _ := 6
  loop s := ![(0, s), (2, s + x), (1, s + x), (0, s + y), (2, s + y), (1, s)]
  leg s := ![(1, s + x - y), (0, s + x), (2, s + x + y), (1, s + y), (0, s + y - x), (2, s)]
  electric := univ.filter fun e ↦ e.1 ≠ 2
  loop_injective s i i' h := by
    fin_cases i <;> fin_cases i' <;>
      simp [Prod.ext_iff, hx, hy, hxy, hxy.symm] at h ⊢
  leg_ne_loop s i i' h := by
    fin_cases i <;> fin_cases i' <;>
      simp [Prod.ext_iff, add_assoc, add_sub_assoc, sub_eq_zero, hx, hy, hxy, hxy.symm] at h
  corner s i := by
    fin_cases i
    · refine ⟨(1, s + x), Equiv.swap 0 2, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | (simp; abel)
    · refine ⟨(0, s + x), Equiv.swap 0 1, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | rfl
    · refine ⟨(1, s + x + y), Equiv.swap 1 2, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | rfl | (simp; abel)
    · refine ⟨(0, s + y), Equiv.swap 0 2, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | rfl
    · refine ⟨(1, s + y), Equiv.swap 0 1, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | (simp; abel)
    · refine ⟨(0, s), Equiv.swap 1 2, ?_⟩
      funext m; fin_cases m <;> first | (simp; done) | rfl
  exists_vertex := by
    rintro ⟨i, s⟩
    fin_cases i
    · exact ⟨(0, s), 1, rfl⟩
    · exact ⟨(0, s), 2, rfl⟩
    · exact ⟨(0, s), 0, rfl⟩
  exists_electric := by
    rintro ⟨i, s⟩ h
    have hi : i = 2 := by simpa using h
    subst hi
    exact ⟨(0, s), 1, rfl, by simp, by simp⟩

/-- **One plaquette with outer links**: the links `Sum.inl i` form the plaquette, and the outer link
`Sum.inr i` is attached between the links `i` and `i + 1`. -/
def singlePlaquette : SpinNetworkLattice (Fin 4) (Fin 4 ⊕ Fin 4) Unit where
  vertex v := ![.inr v, .inl v, .inl (finRotate _ v)]
  length _ := 4
  loop _ := Sum.inl
  leg _ := Sum.inr
  electric := univ.map ⟨Sum.inl, Sum.inl_injective⟩
  loop_injective _ := Sum.inl_injective
  leg_ne_loop _ _ _ := Sum.inr_ne_inl
  corner _ i := ⟨i, 1, rfl⟩
  exists_vertex := by
    rintro (i | i)
    · exact ⟨i, 1, rfl⟩
    · exact ⟨i, 0, rfl⟩
  exists_electric := by
    rintro (i | i) h
    · simp at h
    · exact ⟨i, 1, rfl, by simp, by simp⟩

/-- The labelling of `singlePlaquette` with the spin `n / 2` on the plaquette and zero flux on the
outer links. -/
def plaquetteState (n : ℕ) : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim (fun _ ↦ n) fun _ ↦ 0

/-- For zero flux through the corner the `F`-matrix element is `± 1`. -/
theorem qF_zero_half_sq {k n : ℕ} (h : n + 1 ≤ k) : qF k 0 n n 1 (n + 1) (n + 1) ^ 2 = 1 := by
  have h1 := qF_half_sq_up_up (k := k) (x := n) (y := 0) (z := 0) h
  simp only [add_zero] at h1
  rw [h1]
  exact div_self (mul_ne_zero (qNum_pos (by omega) (by omega)).ne'
    (qNum_pos (by omega) (by omega)).ne')

/-- **The matrix elements of the plaquette operator of the single plaquette** with zero flux through
its corners are `1` between `j` and `j + 1/2`, for all `j ≤ (k - 1) / 2`; arXiv:2304.02527, section
"Single Plaquette" of the supplemental material. -/
theorem qPlaquetteAmp_singlePlaquette {k n : ℕ} (h : n + 1 ≤ k) :
    singlePlaquette.qPlaquetteAmp k () (plaquetteState (n + 1)) (plaquetteState n) = 1 := by
  have hoff : ∀ e, e ∉ singlePlaquette.loopLinks () →
      plaquetteState (n + 1) e = plaquetteState n e := by
    rintro (i | i) hi
    · exact absurd (mem_image.mpr ⟨i, mem_univ _, rfl⟩) hi
    · rfl
  rw [SpinNetworkLattice.qPlaquetteAmp, ite_eq_left hoff]
  change ∏ _i : Fin 4, qF k 0 n n 1 (n + 1) (n + 1) = 1
  rw [prod_const, card_univ, Fintype.card_fin, show 4 = 2 * 2 from rfl, pow_mul, qF_zero_half_sq h,
    one_pow]

end LGT.QDeformed
