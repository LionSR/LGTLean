/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupTwoFields
import LGTLean.Models.PureGauge.StrongFields

/-!
# Strong fields on the torus, for every finite gauge group

The gauge theory in two fields `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) +
h Σ_e (1 - P'_e)` of `LGTLean/Models/PureGauge/TwoFieldHamiltonian.lean` on periodic lattices, for a
finite group `G` with `q` elements, abelian or not. Let `δ(a, h) = √((a - h)² + 4 a h / q)`
(`LGT.GroupElement.linkGap`).

* `LGT.GroupElement.IsStrong`: the strong fields, `a, h ≥ 0`, `δ(a, h) > 0` and
  `160 e max(|b|, |J|) ≤ δ(a, h)`.
* `LGT.GroupElement.IsStrong.hasOneLevel`: **there every torus has one ground state, and all other
  energies are higher by at least `(4/5) δ(a, h)`.**
* `LGT.GroupElement.isStrongFor_of_abs_sub`, `LGT.GroupElement.isStrongFor_of_radius`: a point with
  `a, h ≥ 0` is in this region if `160 e max(|b|, |J|) ≤ |a - h| ≠ 0`, a condition that does not
  depend on the group, or if `160 e max(|b|, |J|) ≤ √(2/q) √(a² + h²) ≠ 0`.
* `LGT.GroupElement.IsStrong.exists_path`: **any two points of the region are joined by a path in
  it, on which the gap is never less than the smaller one of the two gaps at the ends.** So the
  confinement region, `a ≥ h + c`, and the Higgs region, `h ≥ a + c`, `c = 160 e max(|b|, |J|)`,
  are connected without a closing of the gap, for every finite group.

The path may lead far from the origin, to a distance of the order `√q`. Where the gap closes for
`a, h ≥ 0`, the point satisfies `|a - h| < c` and `√(2/q) √(a² + h²) < c`, or it is the origin.

**Not covered.** The strip `|a - h| < c` within this radius. For a group of large order there is a
line of first-order transitions in it, which ends (`LGT.GroupElement.exists_line_ends` in
`LGTLean/Examples/LargeGroupLineEnds.lean`). The constants are not optimal. The ground state is
that on all wave functions, and it need not be gauge invariant for `h > 0`. That confinement and
Higgs region are connected is due to E. Fradkin and S. H. Shenker for the Euclidean theory (see
`docs/conjectures/z2_phase_diagram.md`).
-/

open Finset

noncomputable section

namespace LGT.GroupElement

open StrongFields (starLinks)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### The numbers of the links -/

section Torus

variable {M N : ℕ}

/-- The plaquettes of the torus. -/
abbrev rectanglePlaquettes (M N : ℕ) (v : ZMod M × ZMod N) :
    Σ x : ZMod M × ZMod N, (rectangularTorus M N).Path x x := ⟨v, rectangularPlaquette v⟩

theorem links_rectanglePlaquettes (v : ZMod M × ZMod N) : (rectanglePlaquettes M N v).2.links =
    {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)} := by
  simp [rectangularPlaquette, Lattice.Path.links]

variable [NeZero M] [NeZero N]

theorem card_starLinks_torus_le (v : ZMod M × ZMod N) :
    (starLinks (rectangularTorus M N) v).card ≤ 4 := by
  have h1 : starLinks (rectangularTorus M N) v ⊆
      {(v, false), (v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)} := fun e he ↦ by
    obtain ⟨w, d⟩ := e
    cases d <;> rcases (mem_filter.1 he).2 with rfl | rfl <;> simp
  exact (card_le_card h1).trans card_le_four

theorem card_plaquettes_torus_le (e : (ZMod M × ZMod N) × Bool) :
    (univ.filter fun p ↦ e ∈ (rectanglePlaquettes M N p).2.links).card + 2 ≤ 4 := by
  obtain ⟨w, d⟩ := e
  have h1 : (univ.filter fun p ↦ (w, d) ∈ (rectanglePlaquettes M N p).2.links) ⊆
      {w, if d then (w.1 - 1, w.2) else (w.1, w.2 - 1)} := fun p hp ↦ by
    have h2 := (mem_filter.1 hp).2
    rw [links_rectanglePlaquettes] at h2
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h2 ⊢
    cases d <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, false_or,
      or_false, ite_true, ite_false] at h2 ⊢ <;> rcases h2 with rfl | rfl <;> simp
  have h2 := (card_le_card h1).trans card_le_two
  omega

end Torus

/-! ### The strong fields -/

theorem sqrt_two_pow_four : √2 ^ 4 = (4 : ℝ) := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
  norm_num

theorem expansionConstant_four_four : expansionConstant 4 4 = 160 * Real.exp 1 := by
  rw [expansionConstant, sqrt_two_pow_four]
  norm_num
  ring

variable (G) in
/-- **The strong fields.** -/
abbrev IsStrong (b J : ℝ) (p : ℝ × ℝ) : Prop := IsStrongFor G (160 * Real.exp 1) b J p

variable (G) in
/-- The gap in the strong fields. -/
def strongGap (p : ℝ × ℝ) : ℝ := 4 / 5 * linkGap (Fintype.card G) p.1 p.2

namespace IsStrong

variable {b J : ℝ} {p p' : ℝ × ℝ} (h : IsStrong G b J p)
include h

theorem gap_pos : 0 < strongGap G p := mul_pos (by norm_num) h.2.1

/-- **Strong fields: one ground state and a uniform gap**, on every torus with `M × N` vertices, for
every finite group. -/
theorem hasOneLevel (M N : ℕ) [NeZero M] [NeZero N] :
    HasOneLevelGap (twoFieldHamiltonian (G := G) (rectangularTorus M N)
      (rectanglePlaquettes M N) p.1 b J p.2) (strongGap G p) := by
  have h1 := IsStrongFor.hasOneLevel (G := G) (rectangularTorus M N) (rectanglePlaquettes M N)
    (k := 4) (D := 4) (by norm_num)
    (fun p ↦ by rw [links_rectanglePlaquettes]; exact card_le_four) card_starLinks_torus_le
    card_plaquettes_torus_le (b := b) (J := J) (p := p) (by rwa [expansionConstant_four_four])
  convert h1 using 1
  rw [strongGap]
  norm_num

/-- The same on the `L × L` torus. -/
theorem hasOneLevel_square (L : ℕ) [NeZero L] :
    HasOneLevelGap (torusTwoFieldHamiltonian G L p.1 b J p.2) (strongGap G p) :=
  h.hasOneLevel L L

/-- **The strong fields are connected**, for every finite group: two points are joined by a path of
strong fields on which the gap is never less than the smaller one of the gaps at the ends. -/
theorem exists_path (h' : IsStrong G b J p') : ∃ γ : Path p p', ∀ t, IsStrong G b J (γ t) ∧
    min (strongGap G p) (strongGap G p') ≤ strongGap G (γ t) := by
  obtain ⟨γ, hγ⟩ := IsStrongFor.exists_path h h'
  refine ⟨γ, fun t ↦ ⟨(hγ t).1, ?_⟩⟩
  rw [strongGap, strongGap, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  exact mul_le_mul_of_nonneg_left (hγ t).2 (by norm_num)

end IsStrong

end LGT.GroupElement

end
