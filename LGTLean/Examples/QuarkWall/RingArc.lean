/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkStringBreaking
import LGTLean.Examples.QuarkWall.WallArc

/-!
# Quark matter on a ring, reading an entire arc from its endpoints

For every staggered mass the step by two visits distinct positive-mass vertices
for `L / 2` steps. Thus the two-site test applies to all arc lengths up to a full
turn, including arcs crossing the periodic boundary.
-/

open ManyBody Finset
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L : ℕ} {M : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
  {v : Fin 1 → ZMod L} {d : ℕ}

/-- The first `d ≤ L / 2` bonds form a simple arc, also across the origin. -/
theorem IsStaggeredMass.isWallArc (hm : IsStaggeredMass L 1 M m)
    {s : (Fin 1 → ZMod L) → Bool} (hs : ∀ v, m v = if s v then -M else M)
    (hM : 0 < M) (hv : 0 < m v) (hd : d ≤ L / 2) :
    IsWallArc s (fun w ↦ w + fun _ ↦ 2) v d := by
  let σ := fun w : Fin 1 → ZMod L ↦ w + fun _ ↦ 2
  have hn (w : Fin 1 → ZMod L) : m (w + fun _ ↦ 1) = -m w := by
    have he : (hypercubicTorus L 1).dst (w, 0) = w + fun _ ↦ 1 := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change w 0 + (Pi.single 0 1 : Fin 1 → ZMod L) 0 = w 0 + 1
      simp
    rw [← he, hm.neg]
  have hσ (w) : m (σ w) = m w := by
    have he : σ w = (w + fun _ ↦ 1) + fun _ ↦ 1 := by
      funext j
      change w j + 2 = w j + 1 + 1
      ring
    rw [he, hn, hn, neg_neg]
  have hval (j : ℕ) : (σ^[j] v) 0 = v 0 + ((2 * j : ℕ) : ZMod L) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change σ^[j] v 0 + 2 = _
      rw [ih]
      push_cast
      ring
  constructor
  · intro j hj
    clear hj
    have he : m (σ^[j] v) = m v := by
      induction j with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hσ, ih]
    change s (σ^[j] v) = false
    cases h : s (σ^[j] v) with
    | false => rfl
    | true =>
      rw [hs, ite_eq_left h] at he
      linarith
  · intro j k hj hk he
    have he' : (σ^[j] v) 0 = (σ^[k] v) 0 := congrFun he 0
    rw [hval, hval] at he'
    have he'' := congrArg ZMod.val (add_left_cancel he')
    rw [ZMod.val_natCast_of_lt (by omega : 2 * j < L),
      ZMod.val_natCast_of_lt (by omega : 2 * k < L)] at he''
    omega

variable [NeZero L] {N : ℕ} {κ : Type*} {a : Bool} {s : (Fin 1 → ZMod L) → Bool}
  {c : {v // s v = false} → (Fin 1 → ZMod L) → ℕ}
  {Ψ φ : {v // s v = false} → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L))
    (κ × Finset (Fin N))} {ε : ℝ}

/-- **Two endpoints suffice for any arc, up to a full turn.** The profiles in
`exists_resolved_wall` give an error independent of the length and circumference. -/
theorem MatterSites.IsWallShape.arc_le_ring
    (h : IsWallShape N s (fun w ↦ w + fun _ ↦ 2) a c) (hN : 0 < N)
    (hm : IsStaggeredMass L 1 M m) (hs : ∀ v, m v = if s v then -M else M) (hM : 0 < M)
    (hφ : IsNumberProfile c Ψ φ (ε ^ 2 / 2) (3 * ε)) (hv : 0 < m v) (hd : d ≤ L / 2)
    (u w : {v // s v = false} → ℂ)
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hw : ∑ i, ‖w i‖ ^ 2 = 1) :
    ‖⟪∑ i, u i • φ i, numberTest (Fin N) κ ((Fin 1 → ZMod L) × Fin 1)
        (arcEvent N (fun z ↦ z + fun _ ↦ 2) v d) (∑ i, w i • φ i)⟫_ℂ -
      ∑ i ∈ wallArc s (fun z ↦ z + fun _ ↦ 2) v d, star (u i) * w i‖ ≤
      ε ^ 2 / 2 + 3 * ε / 2 := by
  have h' : IsWallShape (Fintype.card (Fin N)) s (fun w ↦ w + fun _ ↦ 2) a c := by
    rwa [Fintype.card_fin]
  have h1 := h'.arc_le (by rwa [Fintype.card_fin]) hφ (by positivity)
    (hm.isWallArc hs hM hv hd) u w hu hw
  rwa [Fintype.card_fin] at h1

end LGT.YangMills

end
