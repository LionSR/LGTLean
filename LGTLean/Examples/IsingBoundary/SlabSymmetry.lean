/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BoxRelabel
import LGTLean.Examples.IsingBoundary.SlabInfrared

/-!
# Symmetries and product inequalities for the slab

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function. The correlation with the spin at the
origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

The two-point function is invariant under spatial translations and under reflections of one spatial
coordinate. Together with Griffiths' inequality `⟨σ_x σ_y⟩ ⟨σ_y σ_z⟩ ≤ ⟨σ_x σ_z⟩` this gives, for
`0 ≤ w, τ < 1`, two ways of moving correlations to the free face:

* `R_s(u)² ⟨σ_{(0,s)} σ_{(d,s)}⟩ ≤ R_0(d)`, where `R_s(u) = faceResponse L N w τ s u`, by joining
  both ends of a pair at time `s` to the free face by translates of the same pair;
* `⟨σ_{(0,s)} σ_{(p,t)}⟩² ≤ ⟨σ_{(0,t)} σ_{(2r e_i, t)}⟩` if `p_i = ±r`, by joining the pair to its
  mirror image.

## Main results

* `LGT.Ising.Boundary.slab_add`, `LGT.Ising.Boundary.slab_reflect`: the symmetries.
* `LGT.Ising.Boundary.attach_face`: from a pair at time `s` to a pair on the free face.
* `LGT.Ising.Boundary.square_side`: from a pair of spins at two times to a pair at one time.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)

/-- The two-point function of the slab is invariant under spatial translations. -/
theorem slab_add (p q d : 𝕍) (s t : ZMod N) :
    slabPair L N w τ (pt L N (p + d) s) (pt L N (q + d) t) =
      slabPair L N w τ (pt L N p s) (pt L N q t) := by
  let k := slabCoupling L N w τ
  have he : (fun e : 𝔹 × Option (Fin 2) ↦ k (e.1 + pt L N d 0, e.2)) = k := by
    funext e
    rcases e with ⟨v, _ | i⟩
    · change openTime w (v none + 0) = openTime w (v none)
      rw [add_zero]
    · rfl
  have h := translate_box k (pt L N d 0) (pt L N p s) (pt L N q t)
  rw [he, pt_add, pt_add, add_zero, add_zero] at h
  exact h.symm

/-- The two-point function of the slab is invariant under the reflection of one spatial coordinate.
-/
theorem slab_reflect (i : Fin 2) (p q : 𝕍) (s t : ZMod N) :
    slabPair L N w τ (pt L N (reflectAxis i p) s) (pt L N (reflectAxis i q) t) =
      slabPair L N w τ (pt L N p s) (pt L N q t) := by
  let k := slabCoupling L N w τ
  let r := boxReflection (M := sides L N) (some i) 0
  have he : (fun e : 𝔹 × Option (Fin 2) ↦ k
      ((if e.2 = some i then r e.1 - Pi.single e.2 1 else r e.1), e.2)) = k := by
    funext e
    rcases e with ⟨v, _ | j⟩
    · simp [k, r, slabCoupling, boxReflection]
    · rfl
  have hp (v : 𝕍) (z : ZMod N) : r (pt L N v z) = pt L N (reflectAxis i v) z := by
    funext j
    rcases j with _ | j
    · simp [r, boxReflection]
      rfl
    by_cases h : j = i
    · subst j
      simp only [r, boxReflection, Equiv.coe_fn_mk, Function.update_self, zero_sub]
      change - v i = reflectAxis i v i
      rw [reflectAxis_apply, Function.update_self]
    · simp only [r, boxReflection, Equiv.coe_fn_mk, Function.update_of_ne (show some j ≠ some i by
        simpa)]
      change v j = reflectAxis i v j
      rw [reflectAxis_apply, Function.update_of_ne h]
  have h := reflect_box k (some i) 0 (pt L N p s) (pt L N q t)
  rw [he, hp, hp] at h
  exact h.symm

/-- The correlation of two spins at the same time depends on the difference of their positions. -/
theorem slab_displacement (p q : 𝕍) (s : ZMod N) :
    slabPair L N w τ (pt L N p s) (pt L N q s) =
      slabPair L N w τ (pt L N 0 s) (pt L N (q - p) s) := by
  simpa only [zero_add, sub_add_cancel] using slab_add (w := w) (τ := τ) 0 (q - p) p s s

/-- The correlation of two spins at the same time is even in the difference of their positions. -/
theorem slab_neg (p : 𝕍) (s : ZMod N) :
    slabPair L N w τ (pt L N 0 s) (pt L N (-p) s) =
      slabPair L N w τ (pt L N 0 s) (pt L N p s) := by
  rw [slab_comm, slab_displacement, zero_sub, neg_neg]

variable (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)

include hw hw' ht ht'

/-- For `0 ≤ w, τ < 1`, `R_s(p) R_s(p + d) ≤ R_0(d)`, where `R_s(p)` is the correlation of the spin
at the origin of the free face with the one at position `p` and time `s`. -/
theorem response_mul (s : ZMod N) (p d : 𝕍) :
    faceResponse L N w τ s p * faceResponse L N w τ s (p + d) ≤
      faceResponse L N w τ 0 d := by
  have h := slab_mul hw hw' ht ht' (pt L N 0 0) (pt L N (p + d) s) (pt L N d 0)
  rw [slab_comm (pt L N (p + d) s),
    show slabPair L N w τ (pt L N d 0) (pt L N (p + d) s) = faceResponse L N w τ s p by
      simpa only [zero_add, faceResponse] using slab_add (w := w) (τ := τ) 0 p d 0 s, mul_comm] at h
  exact h

/-- For `0 ≤ w, τ < 1`, `R_s(u)² ⟨σ_{(0,s)} σ_{(d,s)}⟩ ≤ R_0(d)`, where `R_s(u)` is the correlation
of the spin at the origin of the free face with the one at position `u` and time `s`. -/
theorem attach_face (s : ZMod N) (u d : 𝕍) :
    faceResponse L N w τ s u ^ 2 * slabPair L N w τ (pt L N 0 s) (pt L N d s) ≤
      faceResponse L N w τ 0 d := by
  rw [pow_two, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ (slab_nonneg hw hw' ht ht' _ _)).trans
    (response_mul hw hw' ht ht' s u d)
  have he := slab_mul hw hw' ht ht' (pt L N 0 0) (pt L N u s) (pt L N (u + d) s)
  rw [slab_displacement u (u + d), add_sub_cancel_left] at he
  exact he

/-- Let `0 ≤ w, τ < 1` and let the coordinate `i` of `p` be `r` or `−r`. Then the square of the
correlation of the spins at `(0, s)` and `(p, t)` is at most the correlation of the spins at
`(0, t)` and `(2r e_i, t)`. -/
theorem square_side (s t : ZMod N) (p : 𝕍) (i : Fin 2) {r : ℕ}
    (hi : p i = r ∨ p i = -r) :
    slabPair L N w τ (pt L N 0 s) (pt L N p t) ^ 2 ≤
      slabPair L N w τ (pt L N 0 t) (pt L N (Pi.single i (2 * r)) t) := by
  let q := reflectAxis i p
  have he : p - q = Pi.single i (2 * p i) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [Pi.sub_apply, Pi.single_eq_same]
      unfold q
      rw [reflectAxis_apply, Function.update_self, sub_neg_eq_add, two_mul]
    rw [Pi.sub_apply, Pi.single_eq_of_ne h]
    unfold q
    rw [reflectAxis_apply, Function.update_of_ne h, sub_self]
  have hz : reflectAxis i (0 : 𝕍) = 0 := by simp [reflectAxis_apply]
  have hr := slab_reflect (w := w) (τ := τ) i 0 p s t
  rw [hz, slab_comm] at hr
  have hm := slab_mul hw hw' ht ht' (pt L N q t) (pt L N 0 s) (pt L N p t)
  rw [hr, ← pow_two, slab_displacement q p, he] at hm
  rcases hi with h | h
  · rw [h] at hm
    exact hm
  rw [h, mul_neg, Pi.single_neg, slab_neg] at hm
  exact hm

end LGT.Ising.Boundary
