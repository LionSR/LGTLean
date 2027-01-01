/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.Triplet
import LGTLean.Net.DegreePart
import LGTLean.Net.TorusCellDegree

/-!
# The numbers of clockwise plaquettes in a sublattice scar, on tori with `Lx, Ly ≥ 6`

The part of a scar with `d` counterclockwise plaquettes is a homogeneous polynomial of degree `d` in
variables attached to the active plaquettes. By `ManyBody.cellSum_eq_zero` it vanishes whenever the
variables around an inactive plaquette are equal. The inactive plaquettes in the even rows are the
vertices of an `Lx / 2 × Ly / 2` torus with the active plaquettes as edges, and
`ManyBody.degreeBound_torus` gives `d ≥ h - 1`, `h = Lx Ly / 4`. The reversal of all orientations
gives `d ≤ h + 1`.

For `Lx = 4` or `Ly = 4` the lattice of the vertices has double edges, and another argument is
needed. It is in `LGTLean/Models/QuantumLink/SublatticeTriangle.lean`, together with the consequence
for the triangle relation.

## Main results

* `LGT.QuantumLink.le_card_of_mem_spinScars_of_six_le`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

variable {M N : ℕ} [NeZero M] [NeZero N] [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)] {c : ZMod 2}

omit [NeZero N] hM hN in
/-- The representative of the next residue. -/
private theorem val_add_one (x : ZMod M) :
    ((x + 1).val = x.val + 1 ∧ x.val + 1 < M) ∨ ((x + 1).val = 0 ∧ x.val + 1 = M) := by
  have h := ZMod.val_lt x
  have h1 : (x + 1).val = (x.val + 1) % M := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases Nat.lt_or_ge (x.val + 1) M with h2 | h2
  · exact .inl ⟨by rw [h1, Nat.mod_eq_of_lt h2], h2⟩
  · have h3 : x.val + 1 = M := by omega
    exact .inr ⟨by rw [h1, h3, Nat.mod_self], h3⟩

omit [NeZero N] hN in
private theorem val_mod_two (x : ZMod M) : ((x.val : ℕ) : ZMod 2) = ZMod.cast x := by
  rw [← ZMod.cast_natCast hM.out x.val, ZMod.natCast_zmod_val]

omit [NeZero N] hN in
private theorem strip_val_mod_two (x : Strip M) : x.val.val % 2 = 0 := by
  have h := val_mod_two x.val
  rw [x.property, ZMod.natCast_eq_zero_iff] at h
  exact Nat.mod_eq_zero_of_dvd h

/-- The coordinates of an active plaquette, the first one counted from the first column with
vertices, have an odd sum. -/
private theorem val_add_val_mod_two (a : Active M N c) :
    ((a.val.1 - firstColumn M c).val + a.val.2.val) % 2 = 1 := by
  have h : (((a.val.1 - firstColumn M c).val + a.val.2.val : ℕ) : ZMod 2) = (1 : ℕ) := by
    push_cast
    rw [val_mod_two, val_mod_two, cast_sub', cast_firstColumn]
    have h1 : checkerboard a.val = c := a.property
    rw [checkerboard] at h1
    have h2 : ∀ u v w : ZMod 2, u + v = w → u - (w + 1) + v = 1 := by decide
    exact h2 _ _ _ h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- **The degree bound on the active plaquettes**: a polynomial that vanishes whenever the variables
around an inactive plaquette in an even row are equal has degree at least `M N / 4 - 1`. -/
theorem degreeBound_active (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) :
    DegreeBound (fun a : Active M N c ↦ {p : Strip M × Strip N | a ∈ neighbours c (vertexAt c p)})
      Set.univ (M * N / 4 - 1) := by
  have hMd : M / 2 * 2 = M := Nat.div_mul_cancel hM.out
  have hNd : N / 2 * 2 = N := Nat.div_mul_cancel hN.out
  have h := degreeBound_torus (a := M / 2) (b := N / 2) (B := N / 2) (by omega) (by omega) le_rfl
  have hD : M / 2 * (N / 2) = M * N / 4 := by
    conv_rhs => rw [← hMd, ← hNd, show M / 2 * 2 * (N / 2 * 2) = M / 2 * (N / 2) * 4 by ring]
    rw [Nat.mul_div_cancel _ (by norm_num)]
  rw [hD] at h
  have hr (a : Active M N c) : (a.val.1 - firstColumn M c).val / 2 < M / 2 := by
    have := ZMod.val_lt (a.val.1 - firstColumn M c)
    omega
  have hy (a : Active M N c) : a.val.2.val / 2 < N / 2 := by
    have := ZMod.val_lt a.val.2
    omega
  have hnone : IsEmpty {a : Active M N c // some ((⟨_, hr a⟩, ⟨_, hy a⟩,
      decide (a.val.2.val % 2 = 1)) : Fin (M / 2) × Fin (N / 2) × Bool) = none} :=
    ⟨fun a ↦ by simpa using a.property⟩
  refine h.transport (fun p ↦ (p.1.val.val / 2, p.2.val.val / 2))
    (fun a ↦ some (⟨_, hr a⟩, ⟨_, hy a⟩, decide (a.val.2.val % 2 = 1))) ?_ ?_ ?_ ?_
  · intro a a' k h1 h2
    have h3 := h1.trans h2.symm
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at h3
    have h4 := val_add_val_mod_two a
    have h5 := val_add_val_mod_two a'
    have h6 : a.val.2.val = a'.val.2.val := by omega
    have h7 : (a.val.1 - firstColumn M c).val = (a'.val.1 - firstColumn M c).val := by omega
    refine Subtype.ext (Prod.ext ?_ (ZMod.val_injective N h6))
    exact sub_left_injective (ZMod.val_injective M h7)
  · rintro ⟨i, j⟩ ⟨hi, hj⟩
    dsimp only at hi hj
    refine ⟨(⟨((2 * i : ℕ) : ZMod M), ?_⟩, ⟨((2 * j : ℕ) : ZMod N), ?_⟩), Set.mem_univ _, ?_⟩
    · rw [ZMod.cast_natCast hM.out, ZMod.natCast_eq_zero_iff]
      exact ⟨i, rfl⟩
    · rw [ZMod.cast_natCast hN.out, ZMod.natCast_eq_zero_iff]
      exact ⟨j, rfl⟩
    · dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
      simp
  · rintro ⟨⟨x, y⟩, ha⟩ k hk ⟨i, j⟩ - hp
    obtain rfl := Option.some.inj hk
    have hi := strip_val_mod_two i
    have hj := strip_val_mod_two j
    have hiM := ZMod.val_lt i.val
    have hjN := ZMod.val_lt j.val
    have hp : (⟨(x, y), ha⟩ : Active M N c) ∈ neighbours c (vertexAt c (i, j)) := hp
    rw [neighbours, mem_filter] at hp
    replace hp := hp.2
    simp only [vertexAt, Prod.mk.injEq] at hp
    simp only [torusEnds, Set.mem_ofPred_eq, decide_eq_true_eq]
    rcases hp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : x - firstColumn M c = i.val + 1 := by rw [h1]; ring
      have h4 := val_add_one i.val
      rw [h3]
      split_ifs <;> omega
    · have h3 : x - firstColumn M c + 1 = i.val := by rw [h1]; ring
      have h4 := val_add_one (x - firstColumn M c)
      rw [h3] at h4
      split_ifs <;> omega
    · have h3 : x - firstColumn M c = i.val := by rw [h1]; ring
      have h4 := val_add_one j.val
      rw [← h2] at h4
      rw [h3]
      split_ifs <;> omega
    · have h3 : x - firstColumn M c = i.val := by rw [h1]; ring
      have h4 := val_add_one y
      rw [show y + 1 = j.val by rw [h2]; ring] at h4
      rw [h3]
      split_ifs <;> omega
  · intro a ha
    simp at ha

/-- **The lower bound for the number of counterclockwise active plaquettes** in a sublattice scar,
on tori with `Lx, Ly ≥ 6`. -/
theorem le_card_of_mem_spinScars_of_six_le (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) {z : ℂ}
    {φ : Finset (Active M N c) → ℂ} (h : φ ∈ spinScars M N c z) {σ : Finset (Active M N c)}
    (hσ : φ σ ≠ 0) : M * N / 4 ≤ #σ + 1 := by
  have h1 := degreeBound_active (c := c) hM6 hN6 Empty (fun _ ↦ ∅) (fun k ↦ k.elim)
    (degreePart φ #σ) (degreePart_ne_zero hσ) fun p _ x hx ↦ ?_
  · have h2 := totalDegree_degreePart_le φ #σ
    omega
  · have hp : checkerboard (vertexAt c p) ≠ c := by
      rw [checkerboard_vertexAt]
      simp
    rw [eval_degreePart]
    by_cases hne : (neighbours c (vertexAt c p)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      exact sum_powersetCard_eq_zero (c := neighbours c (vertexAt c p)) (t := x (Sum.inl a₀))
        (fun k ρ hρ ↦ cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hp⟩ τ (.inl hτ)) k hρ) _
        fun a ha ↦ hx _ _ ha ha₀
    · rw [not_nonempty_iff_eq_empty] at hne
      exact sum_powersetCard_eq_zero (c := neighbours c (vertexAt c p)) (t := 0)
        (fun k ρ hρ ↦ cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hp⟩ τ (.inl hτ)) k hρ) _
        fun a ha ↦ absurd ha (by simp [hne])

end QuantumLink

end LGT

end
