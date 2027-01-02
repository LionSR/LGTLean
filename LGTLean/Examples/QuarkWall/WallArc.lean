/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallDensity
import LGTLean.Models.YangMills.NumberTest

/-!
# Locating a wall inside an arc from the occupations at its two ends

On a ring let `σ` map a free vertex (one with `s v = false`) to the next one, and let the free
vertices be alternately full (`N` fermions) and empty, except at one bond `(i, σ i)` whose ends
are both full or both empty. This bond is the wall (`LGT.YangMills.MatterSites.IsWallShape`).
Consider the arc of `d` bonds from `v` to `σ^d v`. If the wall is not in the arc, the occupation
at `σ^d v` is obtained from that at `v` by `d` alternations; if it is, the opposite occurs. So the
event `arcEvent N σ v d`, which depends only on the numbers of fermions at the two ends, is
equivalent to the wall being in the arc.

Let `φ_i` be an orthonormal family of quantum states with the occupation numbers of a wall at `i`
up to errors `δ₁`, `δ₂` (`LGT.YangMills.MatterSites.IsNumberProfile`). The projection onto the
states with this event, compressed to the span of the `φ_i`, differs in norm by at most
`δ₁ + δ₂/2` from the projection onto the `φ_i` with `i` in the arc. The bound does not depend on
the length `d`.

## Main definitions

* `LGT.YangMills.MatterSites.IsWallArc`, `LGT.YangMills.MatterSites.wallArc`: an arc, and the
  positions in it.
* `LGT.YangMills.MatterSites.arcEvent`: the event at the two ends.

## Main results

* `LGT.YangMills.MatterSites.IsWallShape.arcEvent_iff`: the classical statement.
* `LGT.YangMills.MatterSites.IsWallShape.arc_le`: the estimate for the quantum states.
-/

open ManyBody Finset LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V : Type*}

variable {n κ E : Type*} [Fintype n] {δ₁ δ₂ : ℝ}

section Test

variable {ι : Type*} [Fintype ι] {c : ι → V → ℕ}
  {Ψ φ : ι → ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- Let the family `φ` have the occupation numbers `c i` with errors `δ₁`, `δ₂`, and let `P` be a
condition on the numbers of fermions on `S`. Between unit vectors `∑ a_i φ_i` and `∑ b_i φ_i`, the
matrix element of the projection onto the configurations with `P` differs from the sum of
`conj a_i b_i` over the `i` with `P (c i)` by at most `(δ₁ |S| + δ₂)/2`. -/
theorem IsNumberProfile.test (h : IsNumberProfile c Ψ φ δ₁ δ₂) (S : Finset V)
    (P : (V → ℕ) → Prop) [DecidablePred P]
    (hl : ∀ k k', (∀ v ∈ S, k v = k' v) → (P k ↔ P k'))
    (a b : ι → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hb : ∑ i, ‖b i‖ ^ 2 = 1) :
    ‖⟪∑ i, a i • φ i, numberTest n κ E P (∑ i, b i • φ i)⟫_ℂ -
      ∑ i ∈ univ.filter (fun i ↦ P (c i)), star (a i) * b i‖ ≤
      (δ₁ * S.card + δ₂) / 2 := by
  let f := fun k ↦ if P k then (1 : ℝ) else -1
  let A := (2 : ℂ) • numberTest n κ E P - 1
  have hA (ψ) (x) : A ψ x = (f fun v ↦ (x (.inr v)).2.card : ℂ) * ψ x := by
    simp only [A, sub_apply, smul_apply,
      one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, numberTest_apply, f]
    split <;> push_cast <;> ring
  have hnear := h.near S f (fun k _ ↦ by unfold f; split <;> norm_num)
    (fun k k' he ↦ if_congr (hl k k' he) rfl rfl) A hA a b ha hb
  have he : ∑ i, starRingEnd ℂ (a i) * (b i * (f (c i) : ℂ)) =
      2 * ∑ i ∈ univ.filter (fun i ↦ P (c i)), star (a i) * b i -
        ⟪∑ i, a i • φ i, ∑ i, b i • φ i⟫_ℂ := by
    rw [h.orthonormal.inner_sum, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold f
    rw [show starRingEnd ℂ (a i) = star (a i) from rfl]
    split <;> push_cast <;> ring
  rw [he] at hnear
  simp only [A, sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_right, inner_smul_right, sub_sub_sub_cancel_right,
    ← mul_sub, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnear
  linarith

end Test

variable {N : ℕ} {s : V → Bool} {σ : V → V} {a : Bool}
  {c : {v // s v = false} → V → ℕ} {v : V} {d : ℕ}

/-- The vertices `v, σ v, …, σ^{d-1} v` are free and distinct. The end `σ^d v` of the arc of `d`
bonds may coincide with `v`. -/
structure IsWallArc (s : V → Bool) (σ : V → V) (v : V) (d : ℕ) : Prop where
  /-- The first `d` vertices of the arc are free. -/
  free : ∀ j < d, s (σ^[j] v) = false
  /-- The first `d` vertices of the arc are distinct. -/
  distinct : ∀ j k, j < k → k < d → σ^[j] v ≠ σ^[k] v

/-- The occupation at `σ^d v` is not the one obtained from the occupation at `v` by `d`
alternations between full and empty. -/
def arcEvent (N : ℕ) (σ : V → V) (v : V) (d : ℕ) (k : V → ℕ) : Prop :=
  decide (k (σ^[d] v) = N) ≠ Bool.not^[d] (decide (k v = N))

/-- Let `c i` be the occupation numbers with the wall at `i`, and `N > 0`. On an arc of `d` bonds
from `v` the event `arcEvent` holds for `c i` if and only if the wall is one of the bonds of the
arc. -/
theorem IsWallShape.arcEvent_iff (h : IsWallShape N s σ a c)
    (hN : 0 < N) (ha : IsWallArc s σ v d) (i : {v // s v = false}) :
    arcEvent N σ v d (c i) ↔ ∃ j < d, σ^[j] v = i.val := by
  induction d with
  | zero => simp [arcEvent]; rfl
  | succ d ih =>
    specialize ih ⟨fun j hj ↦ ha.free j (by omega),
      fun j k hj hk ↦ ha.distinct j k hj (by omega)⟩
    unfold arcEvent at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Bool.not]
    by_cases hpos : σ^[d] v = i.val
    · have h0 : ¬ ∃ j < d, σ^[j] v = i.val := by
        rintro ⟨j, hj, he⟩
        exact ha.distinct j d hj (by omega) (he.trans hpos.symm)
      have he := not_not.mp (mt ih.mp h0)
      have hp : c i (σ (σ^[d] v)) = c i (σ^[d] v) := by
        rw [hpos, (h.defect i).1, (h.defect i).2]
      rw [hp, he]
      refine ⟨fun _ ↦ ⟨d, by omega, hpos⟩, fun _ ↦ ?_⟩
      cases Bool.not^[d] (decide (c i v = N)) <;> decide
    · have he : decide (c i (σ (σ^[d] v)) = N) = !decide (c i (σ^[d] v) = N) := by
        have h1 := h.elsewhere i _ (ha.free d (by omega)) hpos
        rcases h.values i (σ^[d] v) with h2 | h2
        · have h3 : c i (σ (σ^[d] v)) = N := by omega
          simp [h2, h3, hN.ne]
        · have h3 : c i (σ (σ^[d] v)) = 0 := by omega
          simp [h2, h3, hN.ne]
      rw [he, show ∀ p q : Bool, (Bool.not p ≠ Bool.not q) ↔ p ≠ q by decide, ih]
      refine ⟨fun ⟨j, hj, he⟩ ↦ ⟨j, by omega, he⟩, fun ⟨j, hj, he⟩ ↦ ⟨j, ?_, he⟩⟩
      have hne : j ≠ d := fun h' ↦ hpos (h' ▸ he)
      omega

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The free vertices `i` among `v, σ v, …, σ^{d-1} v`, which are the positions of a wall in the
arc. -/
def wallArc (s : V → Bool) (σ : V → V) (v : V) (d : ℕ) : Finset {v // s v = false} :=
  univ.filter fun i ↦ ∃ j < d, σ^[j] v = i.val

/-- Let `φ` have the occupation numbers of a wall with errors `δ₁ ≥ 0`, `δ₂`. Between unit vectors
`∑ u_i φ_i` and `∑ w_i φ_i`, the matrix element of the projection for the event `arcEvent` differs
from the sum of `conj u_i w_i` over the positions `i` in the arc by at most `δ₁ + δ₂/2`,
independently of the length of the arc. -/
theorem IsWallShape.arc_le {Ψ φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)}
    (h : IsWallShape (Fintype.card n) s σ a c) (hn : 0 < Fintype.card n)
    (hφ : IsNumberProfile c Ψ φ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (ha : IsWallArc s σ v d)
    (u w : {v // s v = false} → ℂ)
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hw : ∑ i, ‖w i‖ ^ 2 = 1) :
    ‖⟪∑ i, u i • φ i, numberTest n κ E (arcEvent (Fintype.card n) σ v d)
        (∑ i, w i • φ i)⟫_ℂ -
      ∑ i ∈ wallArc s σ v d, star (u i) * w i‖ ≤ δ₁ + δ₂ / 2 := by
  classical
  let S : Finset V := {v, σ^[d] v}
  have ht := hφ.test S (arcEvent (Fintype.card n) σ v d) (by
    intro k k' he
    unfold arcEvent
    rw [he _ (by simp [S] : v ∈ S), he _ (by simp [S] : σ^[d] v ∈ S)]) u w hu hw
  have he : univ.filter (fun i ↦ arcEvent (Fintype.card n) σ v d (c i)) =
      wallArc s σ v d := filter_congr fun i _ ↦ h.arcEvent_iff hn ha i
  rw [he] at ht
  have hs : (S.card : ℝ) ≤ 2 := by
    have hs' : S.card ≤ 2 := card_le_two
    exact_mod_cast hs'
  linarith only [ht, mul_le_mul_of_nonneg_left hs h₁]

end LGT.YangMills.MatterSites

end
