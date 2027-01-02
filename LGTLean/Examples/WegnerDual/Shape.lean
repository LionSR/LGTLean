/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.GroundSpace

/-!
# The exact condition on the extents

The ground space of the deformed `ℤ_N` gauge theory has dimension `N³ + 1` if and only if at most
one of the three extents of the lattice is `1` (`finrank_groundSpace_iff`). The source,
arXiv:2409.10612, states the dimension for "a periodic cubic lattice" without a condition.

If two extents are `1` and the third is at least `2`, a flux along the long direction only is
fixed by all moves, so the dimension is at least `N³ + N`. If all extents are `1`, no move changes
a configuration, and the dimension is `N³`.
-/

open Finset

namespace LGT.WegnerDual

open CubicCells (TorusLink TorusVertex)

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

omit [∀ i, NeZero (L i)] in
lemma u_eq_zero {i : Fin 3} (h : L i = 1) : (u i : TorusVertex L) = 0 := by
  funext j
  by_cases hj : j = i
  · subst hj
    have : Subsingleton (ZMod (L j)) := by rw [h]; infer_instance
    exact Subsingleton.elim _ _
  · rw [u_ne hj]; rfl

omit [∀ i, NeZero (L i)] [NeZero N] in
/-- If both extents are `1`, the boundary of the plaquette is zero. -/
lemma bd_eq_zero {i j : Fin 3} (hi : L i = 1) (hj : L j = 1) (r : TorusVertex L)
    (a : ZMod N) :
    bd i j r a = 0 := by
  rw [bd, u_eq_zero hi, u_eq_zero hj, add_zero]; abel

/-- The fluxes along the direction `k` only. -/
def Pure (k : Fin 3) (σ : TorusLink L → ZMod N) : Prop := ∀ v i, i ≠ k → σ (v, i) = 0

omit [∀ i, NeZero (L i)] [NeZero N] in
/-- Moves do not change a flux in the direction `k` only, if the other extents are `1`. -/
lemma Step.pure_iff {k : Fin 3} (hk : ∀ i, i ≠ k → L i = 1) {σ τ : TorusLink L → ZMod N}
    (h : Step σ τ) : Pure k σ ↔ Pure k τ := by
  obtain ⟨μ, ν, r, a, l, hμν, hp, hσ, rfl⟩ := h
  have hl : bd μ ν r a l = 0 := bd_third hp.1 hp.2.1 r l.1 a
  by_cases hlk : l.2 = k
  · rw [bd_eq_zero (hk μ fun h ↦ hp.1 (by rw [hlk, h])) (hk ν fun h ↦ hp.2.1 (by rw [hlk, h])),
      add_zero]
  · refine iff_of_false (fun h ↦ hσ (h l.1 l.2 hlk)) fun h ↦ hσ ?_
    have := h l.1 l.2 hlk
    change (σ + bd μ ν r a) l = 0 at this
    rwa [Pi.add_apply, hl, add_zero] at this

lemma le_finrank_groundSpace {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : L i = 1) (hj : L j = 1) (hk : 2 ≤ L k) (hN : 2 ≤ N) :
    N ^ 3 + N ≤ Module.finrank ℂ (groundSpace L N) := by
  classical
  have : Fact (1 < N) := ⟨hN⟩
  have hone (l : Fin 3) (hl : l ≠ k) : L l = 1 := by
    rcases eq_or_eq hij hik hjk l with rfl | rfl | rfl
    exacts [hi, hj, absurd rfl hl]
  have hex (w : Fin 3 → ZMod N) : ∃ σ : TorusLink L → ZMod N, σ ∈ cycles L (ZMod N) ∧ ¬Pure k σ ∧
      ∀ i, winding i σ = w i := by
    by_cases hw : Pure k (axes w : TorusLink L → ZMod N)
    · refine ⟨axes w + bd k i 0 1, add_mem (axes_mem_cycles w) (bd_mem_cycles hik.symm _ _),
        fun h ↦ ?_, fun l ↦ by rw [winding_add, winding_axes, winding_bd hik.symm, add_zero]⟩
      have h1 := h 0 i hik
      rw [Pi.add_apply, hw 0 i hik, zero_add, bd_right hik.symm, zero_add] at h1
      have h2 : (0 : TorusVertex L) ≠ u k := fun h' ↦
          add_u_ne hk 0 (by rw [zero_add, ← h'])
      simp [h2] at h1
    · exact ⟨axes w, axes_mem_cycles w, hw, winding_axes w⟩
  choose rep hrc hrp hrw using hex
  let axis : ZMod N → TorusLink L → ZMod N := fun c ↦ axes (Pi.single k c)
  have haxis (c : ZMod N) : Pure k (axis c) := fun v l hl ↦ by
    simp [axis, axes, Pi.single_eq_of_ne hl]
  let T : groundSpace L N →ₗ[ℂ] ((Fin 3 → ZMod N) ⊕ ZMod N → ℂ) :=
    { toFun ψ x := x.elim (fun w ↦ ψ.1 (rep w)) fun c ↦ ψ.1 (axis c)
      map_add' ψ φ := by funext x; cases x <;> rfl
      map_smul' c ψ := by funext x; cases x <;> rfl }
  have hsurj : Function.Surjective T := by
    intro f
    let ψ : Wave L N := fun σ ↦ if σ ∈ cycles L (ZMod N) then
      if Pure k σ then f (Sum.inr (winding k σ)) else f (Sum.inl fun i ↦ winding i σ) else 0
    have hψ : ψ ∈ groundSpace L N := by
      refine ⟨mem_physical.2 fun σ hσ ↦ ite_eq_right hσ, mem_ker_hamiltonian.2 fun σ τ h ↦ ?_⟩
      have h1 := h.pure_iff hone
      obtain ⟨μ, ν, r, a, l, hμν, -, -, rfl⟩ := h
      have h3 : σ + bd μ ν r a ∈ cycles L (ZMod N) ↔ σ ∈ cycles L (ZMod N) :=
        AddSubgroup.add_mem_cancel_right _ (bd_mem_cycles hμν r a)
      simp only [ψ, h3, ← h1, winding_add, winding_bd hμν, add_zero]
    refine ⟨⟨ψ, hψ⟩, funext fun x ↦ ?_⟩
    cases x with
    | inl w => change ψ (rep w) = _; simp [ψ, hrc, hrp, hrw]
    | inr c =>
      change ψ (axis c) = _
      have h1 : axis c ∈ cycles L (ZMod N) := axes_mem_cycles _
      have h2 : winding k (axis c) = c := by simp [axis, winding_axes]
      simp only [ψ, h1, haxis c, h2, ite_true]
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h

lemma finrank_groundSpace_one (h : ∀ i, L i = 1) :
    Module.finrank ℂ (groundSpace L N) = N ^ 3 := by
  have hbd (μ ν : Fin 3) (r : TorusVertex L) (a : ZMod N) : bd μ ν r a = 0 :=
      bd_eq_zero (h μ) (h ν) r a
  have htop : groundSpace L N = ⊤ := by
    refine eq_top_iff.2 fun ψ _ ↦ ⟨mem_physical.2 fun σ hσ ↦ absurd (sum_mem_cycles fun v ↦ ?_) hσ,
      mem_ker_hamiltonian.2 ?_⟩
    · exact sum_eq_zero fun i _ ↦ by rw [u_eq_zero (h i), sub_zero, sub_self]
    · rintro σ _ ⟨μ, ν, r, a, l, -, -, -, rfl⟩
      rw [hbd, add_zero]
  have hsite : Fintype.card (TorusVertex L) = 1 := by
    rw [Fintype.card_pi]; simp [h]
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card,
    Fintype.card_prod, hsite, Fintype.card_fin, one_mul]

/-- **The exact condition**: for `N ≥ 2` the ground space has dimension `N³ + 1` if and only if at
most one extent of the periodic lattice is `1`. -/
theorem finrank_groundSpace_iff (hN : 2 ≤ N) :
    Module.finrank ℂ (groundSpace L N) = N ^ 3 + 1 ↔ Wide L := by
  refine ⟨fun h ↦ ?_, fun h ↦ finrank_groundSpace h hN⟩
  by_contra hL
  simp only [Wide, not_forall, not_or, not_le] at hL
  obtain ⟨i, j, hij, hi, hj⟩ := hL
  have h1 (i : Fin 3) (hi : L i < 2) : L i = 1 := by have := NeZero.ne (L i); omega
  obtain ⟨k, hki, hkj⟩ := exists_third i j
  by_cases hk : 2 ≤ L k
  · have := le_finrank_groundSpace hij hki.symm hkj.symm (h1 i hi) (h1 j hj) hk hN
    omega
  · have := finrank_groundSpace_one (L := L) (N := N) fun l ↦ by
      rcases eq_or_eq hij hki.symm hkj.symm l with rfl | rfl | rfl
      exacts [h1 _ hi, h1 _ hj, h1 _ (by omega)]
    omega

end LGT.WegnerDual
