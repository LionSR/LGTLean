/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkMatterRing
import LGTLean.Examples.QuarkWall.RingArc
import LGTLean.Examples.QuarkWall.WallReadout

/-!
# The least number of vertices that determine the position of a wall on a ring

On a ring with an odd number `p > 1` of free vertices let `φ_i` be an orthonormal family of states
with a wall at the free vertex `i`: in these states the free vertices are alternately full and
empty, except that `i` and the next free vertex are both full or both empty, up to small errors
(`IsWallShape`, `IsNumberProfile`). Let `HasWallReadout φ S` mean that each position can be
identified, with errors less than one half, from the numbers of fermions at at most two vertices
of the fixed set `S`. The least number of elements of such a set is `(p + 1)/2`, because `S` must
contain an end of every bond of a cycle of odd length `p` (`IsWallShape.readout_iff`).

For a staggered mass on the ring `ℤ/L` with `L ≡ 2` modulo `4` and `L > 4`, the free vertices are
the `L/2` vertices of positive mass, and the number is `L/4 + 1`, with the integral part of `L/4`.

## Main results

* `LGT.YangMills.MatterSites.IsWallShape.readout_cost`: the general statement.
* `LGT.YangMills.MatterSites.IsWallShape.readout_cost_ring`: the ring of staggered fermions.
-/

open ManyBody Finset LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT.YangMills.MatterSites

section Cycle

variable {V E κ n : Type*} [Fintype V] [DecidableEq V] [Fintype n]
  {s : V → Bool} {σ : Equiv.Perm V} {b : Bool} {p : ℕ} {v : V}
  {c : {v // s v = false} → V → ℕ} {δ₁ δ₂ : ℝ}
  {Ψ φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- Let the free vertices of a ring form one cycle of odd length `p > 1` under `σ`, and let `φ` have
the occupation numbers of a wall with errors `δ₁ ≥ 0`, `δ₂`, `δ₁ + δ₂/2 < 1/2`. The least number
of elements of a set `S` with `HasWallReadout φ S` is `(p + 1)/2`. -/
theorem IsWallShape.readout_cost (h : IsWallShape (Fintype.card n) s σ b c)
    (hn : 0 < Fintype.card n) (hs : ∀ x, s (σ x) = s x)
    (hm : ∀ x, s x = false → σ x ≠ x)
    (ht : ∀ x y, s x = false → s y = false → ∃ k : ℕ, σ^[k] x = y)
    (hφ : IsNumberProfile c Ψ φ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (hsmall : δ₁ + δ₂ / 2 < 1 / 2)
    (ha : IsWallArc s σ v p) (hc : Fintype.card {v // s v = false} = p)
    (ho : p % 2 = 1) :
    IsLeast {m | ∃ S : Finset V, S.card = m ∧ HasWallReadout φ S} ((p + 1) / 2) := by
  have cover := h.readout_iff hn hs hm ht hφ h₁ hsmall
  have lower (S : Finset V) (hS : HasWallReadout φ S) : (p + 1) / 2 ≤ S.card := by
    have hsub : univ.filter (fun x ↦ s x = false) ⊆ S ∪ S.image σ := by
      intro x hx
      have hf : s (σ.symm x) = false := by rw [← hs, σ.apply_symm_apply, (mem_filter.mp hx).2]
      rcases (cover _).mp hS _ hf with hpre | hhere
      · exact mem_union_right _ (mem_image.mpr ⟨_, hpre, σ.apply_symm_apply _⟩)
      · exact mem_union_left _ (by rwa [σ.apply_symm_apply] at hhere)
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [Fintype.card_subtype] at hc
    omega
  refine ⟨?_, by rintro _ ⟨S, rfl, hS⟩; exact lower S hS⟩
  let f (k : Fin p) : {x // s x = false} := ⟨σ^[k.val] v, ha.free k k.isLt⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he ↦ ?_, by rw [hc, Fintype.card_fin]⟩
    have he' : σ^[i.val] v = σ^[j.val] v := congrArg Subtype.val he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (ha.distinct _ _ hlt j.isLt he').elim
    · exact Fin.ext heq
    · exact (ha.distinct _ _ hgt i.isLt he'.symm).elim
  let S := (range ((p + 1) / 2)).image (fun k ↦ σ^[2 * k] v)
  have heven (k : ℕ) (hk : k < p) (hpar : k % 2 = 0) : σ^[k] v ∈ S := by
    refine mem_image.mpr ⟨k / 2, mem_range.mpr (by omega), ?_⟩
    rw [show 2 * (k / 2) = k by omega]
  have hS : HasWallReadout φ S := by
    refine (cover S).mpr fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := hf.2 ⟨x, hx⟩
    have he : σ^[k.val] v = x := congrArg Subtype.val hk
    rw [← he]
    by_cases he' : k.val % 2 = 0
    · exact Or.inl (heven k k.isLt he')
    · rw [← Function.iterate_succ_apply' σ k.val v]
      exact Or.inr (heven _ (by omega) (by omega))
  exact ⟨S, le_antisymm (card_image_le.trans (card_range _).le) (lower S hS), hS⟩

end Cycle

variable {L N : ℕ} [NeZero L] {M ε : ℝ} {κ : Type*} {a : Bool}
  {m : (Fin 1 → ZMod L) → ℝ} {s : (Fin 1 → ZMod L) → Bool}
  {c : {v // s v = false} → (Fin 1 → ZMod L) → ℕ}
  {Ψ φ : {v // s v = false} → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L))
    (κ × Finset (Fin N))}

/-- On the ring `ℤ/L`, `L ≡ 2` modulo `4`, `L > 4`, with a staggered mass, let `φ` have the
occupation numbers of a wall with errors `ε²/2` and `3ε`, `ε²/2 + 3ε/2 < 1/2`. The least number of
elements of a set `S` with `HasWallReadout φ S` is `L/4 + 1`, where `L/4` is the integral part. -/
theorem IsWallShape.readout_cost_ring
    (h : IsWallShape N s (fun w ↦ w + fun _ ↦ 2) a c) (hN : 0 < N)
    (hL : 4 < L) (hodd : L % 4 = 2) (hm : IsStaggeredMass L 1 M m)
    (hs : ∀ v, m v = if s v then -M else M) (hM : 0 < M)
    (hc : Fintype.card {v // s v = false} = L / 2)
    (hφ : IsNumberProfile c Ψ φ (ε ^ 2 / 2) (3 * ε))
    (hsmall : ε ^ 2 / 2 + 3 * ε / 2 < 1 / 2) :
    IsLeast {r | ∃ S : Finset (Fin 1 → ZMod L), S.card = r ∧ HasWallReadout φ S}
      (L / 4 + 1) := by
  have hb : ∀ e, s ((hypercubicTorus L 1).dst e) = !s ((hypercubicTorus L 1).src e) := by
    intro e
    have hneg := hm.neg e
    rw [hs, hs] at hneg
    cases h₁ : s ((hypercubicTorus L 1).dst e) <;>
      cases h₂ : s ((hypercubicTorus L 1).src e) <;> first | rfl | simp [h₁, h₂] at hneg; linarith
  have hr := isWallRing_torus hb (by omega)
  have h' : IsWallShape (Fintype.card (Fin N)) s (Equiv.addRight fun _ ↦ 2) a c := by
    rw [Fintype.card_fin]
    exact h
  obtain ⟨v, hv⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {v // s v = false} by omega)
  have hv' : 0 < m v := by simpa [hs, hv] using hM
  rw [show L / 4 + 1 = (L / 2 + 1) / 2 by omega]
  exact h'.readout_cost (by rwa [Fintype.card_fin]) hr.sublattice hr.apply_ne hr.transitive
    hφ (by positivity) hsmall (hm.isWallArc hs hM hv' le_rfl) hc (by omega)

end LGT.YangMills.MatterSites

end
