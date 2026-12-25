/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Models.Schwinger.Defs
import Mathlib.Order.Fin.Basic

/-!
# The Schwinger model with fermions on an open chain has no Jordan–Wigner signs

In the order of the chain, the hopping term `ψ†_l U_l ψ_{l+1}` of a link has no sign: the
Jordan–Wigner strings of two neighbouring sites cancel up to the parity of one site, which is `1` on
the states that the hop does not annihilate. Hence the Hamiltonian with global fermions
(`LGT.FluxMatter.fermionicHamiltonian`) and the spin formulation of the library
(`LGT.Schwinger.hamiltonian`) are the same operator
(`LGT.Schwinger.fermionicHamiltonian_eq_hamiltonian`). This is the step from `eq:Hferm` to
`eq:Hspin` in arXiv:1305.3765v2, lines 243–276, with the link variables kept.

In the basis of occupations and integer fluxes the untruncated model is
`LGT.Schwinger.hopData`, the instance on the open chain of `LGT.FluxMatter.hopData`; the hopping
term of the link `l` moves a particle between the sites `l` and `l + 1`, with amplitude `t_l` or its
conjugate, and depends only on the occupations of these two sites (`LGT.Schwinger.hopData_coeff`):
it couples nearest neighbours of the chain.

## Main definitions

* `LGT.Schwinger.hopData` — the untruncated model in the basis of occupations and fluxes.

## Main results

* `LGT.FluxMatter.fermionHopping_eq_hopping` — a hop between neighbours in the order of the
  vertices has no sign.
* `LGT.Schwinger.fermionicHamiltonian_eq_hamiltonian` — **the Jordan–Wigner transformation of the
  Schwinger model**.
* `LGT.Schwinger.hopData_coeff` — the amplitude of a hop.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
theorem paritySign_congr {S : Finset V} {occ occ' : V → Bool} (h : ∀ v ∈ S, occ v = occ' v) :
    paritySign 𝕜 S occ = paritySign 𝕜 S occ' :=
  Finset.prod_congr rfl fun v hv ↦ by rw [h v hv]

variable [DecidableEq V]

/-- The sites below `y` are those below `x` and `x` itself, if `y` follows `x`. -/
theorem filter_lt_eq_insert {x y : V} (h : x ⋖ y) :
    Finset.univ.filter (· < y) = insert x (Finset.univ.filter (· < x)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun hv ↦ (lt_or_ge v x).symm.imp_left fun hxv ↦
    (hxv.eq_or_lt.resolve_right fun h' ↦ h.2 h' hv).symm, by
      rintro (rfl | hv)
      exacts [h.1, hv.trans h.1]⟩

/-- **A hop between neighbours has no sign**: the parity signs of the two ends of a hop from `y` to
`x`, with `y` occupied and `x` empty, cancel if no vertex lies between `x` and `y`. -/
theorem paritySign_hopCfg_mul_paritySign {x y : V} (hxy : x ⋖ y ∨ y ⋖ x) {occ : V → Bool}
    (hx : occ x = false) :
    paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y occ) *
      paritySign 𝕜 (Finset.univ.filter (· < y)) occ = 1 := by
  rcases hxy with h | h
  · have h1 : paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y occ) =
        paritySign 𝕜 (Finset.univ.filter (· < x)) occ := paritySign_congr fun v hv ↦ by
      have hv' : v < x := (Finset.mem_filter.1 hv).2
      rw [hopCfg, Function.update_of_ne hv'.ne, Function.update_of_ne (hv'.trans h.1).ne]
    have h2 : paritySign 𝕜 (Finset.univ.filter (· < y)) occ =
        paritySign 𝕜 (Finset.univ.filter (· < x)) occ := by
      rw [filter_lt_eq_insert h, paritySign, Finset.prod_insert (by simp), hx]
      simp [paritySign]
    rw [h1, h2, paritySign_mul_self]
  · have h1 : paritySign 𝕜 (Finset.univ.filter (· < x)) (hopCfg x y occ) =
        paritySign 𝕜 (Finset.univ.filter (· < y)) occ := by
      rw [filter_lt_eq_insert h, paritySign, Finset.prod_insert (by simp), hopCfg,
        Function.update_of_ne h.1.ne, Function.update_self]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      exact paritySign_congr fun v hv ↦ by
        have hv' : v < y := (Finset.mem_filter.1 hv).2
        rw [Function.update_of_ne (hv'.trans h.1).ne, Function.update_of_ne hv'.ne]
    rw [h1, paritySign_mul_self]

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ)
  (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) {E : Type*} [DecidableEq E]
  (Λ : Lattice V E) (s : V → ℤ)

/-- **A fermionic string between neighbours is the string of hard-core bosons**, if no vertex lies
between its ends in the order of the Jordan–Wigner strings. -/
theorem fermionHopping_eq_hopping [Fintype E] {x y : V} (hxy : x ⋖ y ∨ y ⋖ x) (p : Λ.Path x y) :
    (system χ u hc Λ s).fermionHopping (τ (𝕜 := 𝕜)) p = (system χ u hc Λ s).hopping p := by
  have hne : x ≠ y := hxy.elim (fun h ↦ h.1.ne) fun h ↦ h.1.ne'
  refine (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).ext fun q ↦ ?_
  rw [tensorBasisBasis_apply, fermionHopping_tensorBasis _ _ _ _ _ hne]
  by_cases hx : q.1 x = true
  · rw [hopping_tensorBasis _ _ _ _ _ hne]
    simp [hopAmp, hx]
  · rw [paritySign_hopCfg_mul_paritySign hxy (by simpa using hx), one_smul]

end FluxMatter

namespace Schwinger

open AbelianFlux FluxMatter FluxTail

/-- The two ends of a link are neighbours in the order of the chain. -/
theorem castSucc_covBy_succ {L : ℕ} (l : Fin L) : l.castSucc ⋖ l.succ :=
  ⟨Fin.castSucc_lt_succ, fun v h1 h2 ↦ by
    rw [Fin.lt_def, Fin.val_castSucc] at h1
    rw [Fin.lt_def, Fin.val_succ] at h2
    omega⟩

/-- **The Jordan–Wigner transformation of the Schwinger model**: on the open chain the Hamiltonian
with global fermions is that of the spin formulation. Source: arXiv:1305.3765v2, from `eq:Hferm` to
`eq:Hspin`, lines 243–276; here the link variables are kept. -/
theorem fermionicHamiltonian_eq_hamiltonian {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]
    {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ}
    (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} (bg : Fin (L + 1) → ℤ) {P : Type*} [Fintype P]
    (plaq : P → Σ x, (chain L).Path x x) (β : P → 𝕜) (f : Fin L → F → 𝕜) (m : Fin (L + 1) → 𝕜)
    (t t' : Fin L → 𝕜) :
    fermionicHamiltonian χ u hc (chain L) bg plaq β f m t t' =
      FluxMatter.hamiltonian χ u hc (chain L) bg plaq β f m t t' := by
  rw [fermionicHamiltonian_eq, hamiltonian_eq]
  simp only [fermionHopping_eq_hopping χ u hc (chain L) bg (Or.inl (castSucc_covBy_succ _)),
    fermionHopping_eq_hopping χ u hc (chain L) bg (Or.inr (castSucc_covBy_succ _))]

variable {L : ℕ} (g : ℝ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ)

/-- **The untruncated lattice Schwinger model with fermions on an open chain**, in the basis of the
occupations of the `L + 1` sites and the integer fluxes of the `L` links:
`(g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`. -/
abbrev hopData : HopData ((Fin (L + 1) → Bool) × (Fin L → ℤ)) (Empty ⊕ Fin L) :=
  FluxMatter.hopData (chain L) (fun p : Empty ↦ p.elim) g m t

/-- **The amplitude of a hop**: the coefficient of `t_l ψ†_l U_l ψ_{l+1}` at a configuration, which
is the one after the hop, is `t_l` if the site `l` is occupied and the site `l + 1` is empty, and
zero otherwise. -/
theorem hopData_coeff (l : Fin L) (c : (Fin (L + 1) → Bool) × (Fin L → ℤ)) :
    (hopData g m t).coeff (.inr l) c = if c.1 l.castSucc ∧ ¬c.1 l.succ then t l else 0 := by
  change t l * (hopAmp ℂ l.succ l.castSucc c.1 * hopSign l.succ l.castSucc c.1) = _
  by_cases h1 : c.1 l.succ = true
  · simp [hopAmp, h1]
  · rw [hopSign, paritySign_hopCfg_mul_paritySign (Or.inr (castSucc_covBy_succ _))
      (by simpa using h1), mul_one, hopAmp]
    by_cases h2 : c.1 l.castSucc = true <;> simp [h1, h2]

end Schwinger

end LGT
