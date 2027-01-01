/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Gauge.WilsonAdjoint

/-!
# The area of a rectangle on the torus, modulo `m`

Let `C` be the boundary of the rectangle with the sides `R` and `S` in the directions `μ ≠ ν` of the
torus `(ℤ/L)^d` (`LGT.torusRectangle`), with `R, S ≤ L` and `2 R S ≤ L²`. Every combination of
plaquettes with coefficients in `ℤ/m`, `m ≥ 2`, whose boundary cancels `C` modulo `m` has at least
`R S` plaquettes (`LGT.le_card_of_boundary_torusRectangle`). In dimension `d > 2` the plaquettes
need not lie in the plane of the rectangle.

*Proof.* Let `J(u, v)` be the sum of the coefficients of the plaquettes in the directions `μ, ν`
over the vertices with the coordinates `u` and `v` in these directions, with the sign of the
orientation. The sum of the boundary condition over the links in the direction `ν` with these
coordinates of the first vertex shows that `J + 1_{rectangle}` does not depend on `u`: the
contributions of the plaquettes in other planes cancel. In the same way it does not depend on `v`.
So `J` is `-1` in the rectangle and zero outside, or it is a constant `≠ 0` outside.
-/

open Finset Function

noncomputable section

namespace LGT

variable {L d : ℕ}

/-! ### The rectangle -/

theorem add_single_natCast_succ (x : Fin d → ZMod L) (μ : Fin d) (r : ℕ) :
    x + Pi.single μ (r : ZMod L) + Pi.single μ 1 = x + Pi.single μ ((r + 1 : ℕ) : ZMod L) := by
  rw [add_assoc, ← Pi.single_add]
  push_cast
  rfl

/-- The straight path of `R` links in the direction `μ`. -/
def torusSide (x : Fin d → ZMod L) (μ : Fin d) :
    (R : ℕ) → (hypercubicTorus L d).Path x (x + Pi.single μ (R : ZMod L))
  | 0 => (Lattice.Path.nil x).cast rfl (by simp)
  | R + 1 => ((torusSide x μ R).append (.forward (Λ := hypercubicTorus L d)
      (x + Pi.single μ (R : ZMod L), μ) (.nil _))).cast rfl (add_single_natCast_succ x μ R)

theorem flow_torusSide (x : Fin d → ZMod L) (μ : Fin d) (R : ℕ) : (torusSide x μ R).flow =
    ∑ r ∈ range R, Pi.single (x + Pi.single μ (r : ZMod L), μ) 1 := by
  induction R with
  | zero => simp [torusSide, Lattice.Path.flow_cast, Lattice.Path.flow]
  | succ R ih =>
    rw [torusSide, Lattice.Path.flow_cast, Lattice.Path.flow_append, ih, sum_range_succ,
      Lattice.Path.flow, Lattice.Path.flow, add_zero]

theorem card_links_torusSide_le (x : Fin d → ZMod L) (μ : Fin d) (R : ℕ) :
    #(torusSide x μ R).links ≤ R := by
  induction R with
  | zero => simp [torusSide, Lattice.Path.links_cast, Lattice.Path.links]
  | succ R ih =>
    rw [torusSide, Lattice.Path.links_cast, Lattice.Path.links_append]
    refine (card_union_le _ _).trans (add_le_add ih ?_)
    simp [Lattice.Path.links]

/-- **The rectangle** with the sides `R` in the direction `μ` and `S` in the direction `ν`. -/
def torusRectangle (x : Fin d → ZMod L) (μ ν : Fin d) (R S : ℕ) : (hypercubicTorus L d).Path x x :=
  (torusSide x μ R).append ((torusSide (x + Pi.single μ (R : ZMod L)) ν S).append
    (((torusSide (x + Pi.single ν (S : ZMod L)) μ R).cast rfl (add_right_comm _ _ _)).reverse.append
      (torusSide x ν S).reverse))

theorem flow_torusRectangle (x : Fin d → ZMod L) (μ ν : Fin d) (R S : ℕ) :
    (torusRectangle x μ ν R S).flow =
      ∑ r ∈ range R, Pi.single (x + Pi.single μ (r : ZMod L), μ) 1 +
        ∑ s ∈ range S, Pi.single (x + Pi.single μ (R : ZMod L) + Pi.single ν (s : ZMod L), ν) 1 -
          ∑ r ∈ range R, Pi.single (x + Pi.single ν (S : ZMod L) + Pi.single μ (r : ZMod L), μ) 1 -
            ∑ s ∈ range S, Pi.single (x + Pi.single ν (s : ZMod L), ν) 1 := by
  rw [torusRectangle, Lattice.Path.flow_append, Lattice.Path.flow_append,
    Lattice.Path.flow_append, Lattice.Path.flow_reverse, Lattice.Path.flow_reverse,
    Lattice.Path.flow_cast, flow_torusSide, flow_torusSide, flow_torusSide, flow_torusSide]
  abel

theorem card_links_torusRectangle_le (x : Fin d → ZMod L) (μ ν : Fin d) (R S : ℕ) :
    #(torusRectangle x μ ν R S).links ≤ 2 * (R + S) := by
  rw [torusRectangle, Lattice.Path.links_append, Lattice.Path.links_append,
    Lattice.Path.links_append, Lattice.Path.links_reverse, Lattice.Path.links_reverse,
    Lattice.Path.links_cast]
  have h1 := card_links_torusSide_le x μ R
  have h2 := card_links_torusSide_le (x + Pi.single μ (R : ZMod L)) ν S
  have h3 := card_links_torusSide_le (x + Pi.single ν (S : ZMod L)) μ R
  have h4 := card_links_torusSide_le x ν S
  refine (card_union_le _ _).trans ?_
  have h5 := card_union_le (torusSide (x + Pi.single μ (R : ZMod L)) ν S).links
    ((torusSide (x + Pi.single ν (S : ZMod L)) μ R).links ∪ (torusSide x ν S).links)
  have h6 := card_union_le (torusSide (x + Pi.single ν (S : ZMod L)) μ R).links
    (torusSide x ν S).links
  omega

/-! ### The boundary condition in a plane -/

section Plane

variable {m : ℕ} [NeZero L]
  (j : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ZMod m)

/-- The coefficient of the square at `y` in the plane `(α, β)`, with the sign of the
orientation. -/
def planeCoefficient (α β : Fin d) (y : Fin d → ZMod L) : ZMod m :=
  if h : α < β then j (y, ⟨(α, β), h⟩) else if h : β < α then -j (y, ⟨(β, α), h⟩) else 0

omit [NeZero L] in
theorem planeCoefficient_swap (α β : Fin d) (y : Fin d → ZMod L) :
    planeCoefficient j β α y = -planeCoefficient j α β y := by
  unfold planeCoefficient
  rcases lt_trichotomy α β with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- **The boundary paired with a function on the links in the direction `β`** that does not depend
on the coordinates in the directions other than `α` and `β`. -/
theorem sum_mul_boundary {α β : Fin d} (hαβ : α ≠ β) (g : (Fin d → ZMod L) → ZMod m)
    (hg : ∀ κ, κ ≠ α → κ ≠ β → ∀ y, g (y + Pi.single κ 1) = g y) :
    ∑ e : (Fin d → ZMod L) × Fin d, (if e.2 = β then g e.1 else 0) *
        ∑ p, j p * ((hypercubicSquares L d p).2.flow e : ZMod m) =
      ∑ y, planeCoefficient j α β y * (g (y + Pi.single α 1) - g y) := by
  set z : (Fin d → ZMod L) × Fin d → ZMod m := fun e ↦ if e.2 = β then g e.1 else 0 with hz
  -- the pairing with one square
  have h1 : ∀ p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2},
      ∑ e, z e * ((hypercubicSquares L d p).2.flow e : ZMod m) =
        z (p.1, p.2.val.1) + z (p.1 + Pi.single p.2.val.1 1, p.2.val.2) -
          z (p.1 + Pi.single p.2.val.2 1, p.2.val.1) - z (p.1, p.2.val.2) := fun p ↦ by
    have h2 : (hypercubicSquares L d p).2.flow = _ :=
      flow_hypercubicPlaquette p.1 p.2.val.1 p.2.val.2
    have h3 : ∀ e₀ : (Fin d → ZMod L) × Fin d,
        ∑ e, z e * (((Pi.single e₀ 1 : (Fin d → ZMod L) × Fin d → ℤ) e : ℤ) : ZMod m) = z e₀ :=
      fun e₀ ↦ by
        rw [sum_eq_single e₀ (fun e _ he ↦ by rw [Pi.single_eq_of_ne he]; simp)
          fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same]
        simp
    rw [h2]
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib, h3]
  have h2 : ∑ e, z e * ∑ p, j p * ((hypercubicSquares L d p).2.flow e : ZMod m) =
      ∑ p, j p * ∑ e, z e * ((hypercubicSquares L d p).2.flow e : ZMod m) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun e _ ↦ by ring
  rw [h2]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ ?_
  -- only the plane `(α, β)` contributes
  have h3 : ∀ q : {μν : Fin d × Fin d // μν.1 < μν.2}, (q.val ≠ (α, β) ∧ q.val ≠ (β, α)) →
      z (y, q.val.1) + z (y + Pi.single q.val.1 1, q.val.2) -
        z (y + Pi.single q.val.2 1, q.val.1) - z (y, q.val.2) = 0 := by
    rintro ⟨⟨κ, κ'⟩, hκ⟩ ⟨h4, h5⟩
    have hne : κ ≠ κ' := ne_of_lt hκ
    simp only [ne_eq, Prod.mk.injEq, not_and] at h4 h5
    simp only [hz]
    by_cases h6 : κ = β
    · subst h6
      have h7 : κ' ≠ α := h5 rfl
      simp [hne.symm, hg κ' h7 hne.symm]
    · by_cases h7 : κ' = β
      · subst h7
        have h8 : κ ≠ α := fun h ↦ h4 h rfl
        simp [h6, hg κ h8 h6]
      · simp [h6, h7]
  rcases lt_or_gt_of_ne hαβ with h | h
  · rw [sum_eq_single (⟨(α, β), h⟩ : {μν : Fin d × Fin d // μν.1 < μν.2})]
    · simp only [planeCoefficient, h, dite_true, hz, hαβ, ite_false, ite_true]
      ring
    · intro q _ hq
      rw [h3 q ⟨fun h4 ↦ hq (Subtype.ext h4), fun h4 ↦ ?_⟩, mul_zero]
      have h5 := q.property
      rw [h4] at h5
      exact absurd h5 h.not_gt
    · exact fun h4 ↦ (h4 (mem_univ _)).elim
  · rw [sum_eq_single (⟨(β, α), h⟩ : {μν : Fin d × Fin d // μν.1 < μν.2})]
    · simp only [planeCoefficient, h, h.not_gt, dite_false, dite_true, hz, hαβ, ite_false, ite_true]
      ring
    · intro q _ hq
      rw [h3 q ⟨fun h4 ↦ ?_, fun h4 ↦ hq (Subtype.ext h4)⟩, mul_zero]
      have h5 := q.property
      rw [h4] at h5
      exact absurd h5 h.not_gt
    · exact fun h4 ↦ (h4 (mem_univ _)).elim

/-- The sum of the coefficients over the vertices with two given coordinates. -/
def planeSum (α β : Fin d) (u v : ZMod L) : ZMod m :=
  ∑ y, planeCoefficient j α β y * if y α = u ∧ y β = v then 1 else 0

theorem planeSum_swap (α β : Fin d) (u v : ZMod L) :
    planeSum j β α v u = -planeSum j α β u v := by
  rw [planeSum, planeSum, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [planeCoefficient_swap, neg_mul]
  simp only [and_comm]

/-- The number of the steps of a side at a coordinate, in `ℤ/m`. -/
def sideCount (m : ℕ) (a : ZMod L) (R : ℕ) (u : ZMod L) : ZMod m :=
  ∑ r ∈ range R, if a + (r : ZMod L) = u then 1 else 0

omit [NeZero L] in
theorem sideCount_sub_one (a : ZMod L) (R : ℕ) (u : ZMod L) :
    sideCount m a R (u - 1) - sideCount m a R u =
      (if a + (R : ZMod L) = u then 1 else 0) - if a = u then 1 else 0 := by
  induction R with
  | zero => simp [sideCount]
  | succ R ih =>
    have h1 : ∀ u, sideCount m a (R + 1) u =
        sideCount m a R u + if a + (R : ZMod L) = u then 1 else 0 := fun u ↦ sum_range_succ _ _
    have h2 : a + (R : ZMod L) = u - 1 ↔ a + ((R + 1 : ℕ) : ZMod L) = u := by
      push_cast
      rw [eq_sub_iff_add_eq, add_assoc]
    rw [h1, h1]
    simp only [h2]
    linear_combination ih

/-- **One coordinate.** If the boundary of `j` cancels a chain `c`, whose sum over the links in the
direction `β` with the coordinates `u`, `v` is `(ρ(u - 1) - ρ(u)) σ(v)`, then `J + ρ σ` does not
change from `u - 1` to `u`. -/
theorem planeSum_sub_one {α β : Fin d} (hαβ : α ≠ β) {c : (Fin d → ZMod L) × Fin d → ZMod m}
    (hj : ∀ e, c e + ∑ p, j p * ((hypercubicSquares L d p).2.flow e : ZMod m) = 0) (u v : ZMod L) :
    (∑ e : (Fin d → ZMod L) × Fin d,
      (if e.2 = β then (if e.1 α = u ∧ e.1 β = v then 1 else 0) else 0) * c e) +
        (planeSum j α β (u - 1) v - planeSum j α β u v) = 0 := by
  have h1 := sum_mul_boundary j hαβ (fun y ↦ if y α = u ∧ y β = v then 1 else 0)
    fun κ h2 h3 y ↦ by
      simp only [Pi.add_apply, Pi.single_eq_of_ne h2.symm, Pi.single_eq_of_ne h3.symm, add_zero]
  have h2 : planeSum j α β (u - 1) v - planeSum j α β u v =
      ∑ y, planeCoefficient j α β y * ((if (y + Pi.single α 1 : Fin d → ZMod L) α = u ∧
        (y + Pi.single α 1 : Fin d → ZMod L) β = v then 1 else 0) -
          if y α = u ∧ y β = v then 1 else 0) := by
    rw [planeSum, planeSum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hαβ.symm, add_zero,
      eq_sub_iff_add_eq]
    ring
  rw [h2, ← h1, ← sum_add_distrib]
  refine sum_eq_zero fun e _ ↦ ?_
  rw [← mul_add, hj, mul_zero]

end Plane

/-! ### The area -/

/-- A function on `ℤ/L` that does not change by a step is constant. -/
theorem eq_zero_value_of_sub_one [NeZero L] {A : Type*} {f : ZMod L → A} (h : ∀ u, f (u - 1) = f u)
    (u : ZMod L) : f u = f 0 := by
  have h1 : ∀ k : ℕ, f (k : ZMod L) = f 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← h]
      congr 1
      push_cast
      ring
  rw [← ZMod.natCast_zmod_val u]
  exact h1 _

theorem sideCount_eq_one [NeZero L] {m : ℕ} (a : ZMod L) {R r : ℕ} (hR : R ≤ L) (hr : r < R) :
    sideCount m a R (a + (r : ZMod L)) = 1 := by
  rw [sideCount, sum_eq_single r]
  · simp
  · intro r' hr' hne
    refine ite_eq_right fun h ↦ hne ?_
    have h1 : (r' : ZMod L) = r := add_left_cancel h
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt ((mem_range.1 hr').trans_le hR),
      ZMod.val_natCast_of_lt (hr.trans_le hR)] at h2
  · exact fun h ↦ (h (mem_range.2 hr)).elim

/-- **The area of a rectangle modulo `m`.** Every combination of plaquettes with coefficients in
`ℤ/m`, `m ≥ 2`, whose boundary cancels the boundary of the rectangle with the sides `R, S ≤ L`,
`2 R S ≤ L²`, has at least `R S` plaquettes. -/
theorem le_card_of_boundary_torusRectangle [NeZero L] {m : ℕ} (hm : 2 ≤ m) {μ ν : Fin d}
    (hμν : μ ≠ ν) (x : Fin d → ZMod L) {R S : ℕ} (hR : R ≤ L) (hS : S ≤ L)
    (hRS : 2 * (R * S) ≤ L ^ 2)
    (j : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ZMod m)
    (hj : ∀ e, ((torusRectangle x μ ν R S).flow e : ZMod m) +
      ∑ p, j p * ((hypercubicSquares L d p).2.flow e : ZMod m) = 0) :
    R * S ≤ #{p | j p ≠ 0} := by
  classical
  have : Fact (1 < m) := ⟨hm⟩
  set ρ := sideCount m (x μ) R with hρ
  set σ := sideCount m (x ν) S with hσ
  -- the pairing with the rectangle
  have hpair : ∀ z : (Fin d → ZMod L) × Fin d → ZMod m,
      ∑ e, z e * ((torusRectangle x μ ν R S).flow e : ZMod m) =
        ∑ r ∈ range R, z (x + Pi.single μ (r : ZMod L), μ) +
          ∑ s ∈ range S, z (x + Pi.single μ (R : ZMod L) + Pi.single ν (s : ZMod L), ν) -
            ∑ r ∈ range R, z (x + Pi.single ν (S : ZMod L) + Pi.single μ (r : ZMod L), μ) -
              ∑ s ∈ range S, z (x + Pi.single ν (s : ZMod L), ν) := fun z ↦ by
    have h3 : ∀ (k : ℕ) (e₀ : ℕ → (Fin d → ZMod L) × Fin d),
        ∑ e, z e * (((∑ r ∈ range k, Pi.single (e₀ r) 1 : (Fin d → ZMod L) × Fin d → ℤ) e : ℤ) :
          ZMod m) = ∑ r ∈ range k, z (e₀ r) := fun k e₀ ↦ by
      simp only [Finset.sum_apply, Int.cast_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [sum_eq_single (e₀ r) (fun e _ he ↦ by rw [Pi.single_eq_of_ne he]; simp)
        fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same]
      simp
    rw [flow_torusRectangle]
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib, h3]
  -- the two directions
  have hu : ∀ u v, planeSum j μ ν (u - 1) v + ρ (u - 1) * σ v =
      planeSum j μ ν u v + ρ u * σ v := fun u v ↦ by
    have h1 := planeSum_sub_one j hμν hj u v
    rw [hpair] at h1
    have h2 := sideCount_sub_one (m := m) (x μ) R u
    simp only [hμν, ite_false, sum_const_zero, ite_true, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hμν, Pi.single_eq_of_ne hμν.symm, add_zero, zero_add, sub_zero] at h1
    have h3 : ∀ a : ZMod L, ∑ s ∈ range S, (if a = u ∧ x ν + (s : ZMod L) = v then
        (1 : ZMod m) else 0) = (if a = u then 1 else 0) * σ v := fun a ↦ by
      rw [hσ, sideCount, mul_sum]
      exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp_all
    rw [h3, h3] at h1
    linear_combination h1 + σ v * h2
  have hv : ∀ u v, planeSum j μ ν u (v - 1) + ρ u * σ (v - 1) =
      planeSum j μ ν u v + ρ u * σ v := fun u v ↦ by
    have h1 := planeSum_sub_one j hμν.symm hj v u
    rw [hpair, planeSum_swap j μ ν u (v - 1), planeSum_swap j μ ν u v] at h1
    have h2 := sideCount_sub_one (m := m) (x ν) S v
    simp only [hμν.symm, ite_false, sum_const_zero, ite_true, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hμν, Pi.single_eq_of_ne hμν.symm, add_zero, sub_zero] at h1
    have h3 : ∀ a : ZMod L, ∑ r ∈ range R, (if a = v ∧ x μ + (r : ZMod L) = u then
        (1 : ZMod m) else 0) = (if a = v then 1 else 0) * ρ u := fun a ↦ by
      rw [hρ, sideCount, mul_sum]
      exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp_all
    rw [h3, h3] at h1
    linear_combination -h1 + ρ u * h2
  -- the sum is constant
  set a := planeSum j μ ν 0 0 + ρ 0 * σ 0 with ha
  have hconst : ∀ u v, planeSum j μ ν u v + ρ u * σ v = a := fun u v ↦ by
    rw [eq_zero_value_of_sub_one (f := fun u ↦ planeSum j μ ν u v + ρ u * σ v) (hu · v) u,
      eq_zero_value_of_sub_one (f := fun v ↦ planeSum j μ ν 0 v + ρ 0 * σ v) (hv 0) v]
  -- the cells with a nonzero sum
  set Q : Finset (ZMod L × ZMod L) := univ.filter fun q ↦ planeSum j μ ν q.1 q.2 ≠ 0 with hQ
  have hcard : #Q ≤ #{p | j p ≠ 0} := by
    refine (card_le_card fun q hq ↦ ?_).trans (card_image_le (s := univ.filter fun p ↦ j p ≠ 0)
      (f := fun p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦ (p.1 μ, p.1 ν)))
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hq).2
    have h1 := left_ne_zero_of_mul hy
    have h2 : y μ = q.1 ∧ y ν = q.2 := by
      by_contra h3
      exact right_ne_zero_of_mul hy (ite_eq_right h3)
    rcases lt_or_gt_of_ne hμν with h | h
    · refine mem_image.2 ⟨(y, ⟨(μ, ν), h⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext h2.1 h2.2⟩
      simpa [planeCoefficient, h] using h1
    · refine mem_image.2 ⟨(y, ⟨(ν, μ), h⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext h2.1 h2.2⟩
      simpa [planeCoefficient, h, h.not_gt] using h1
  -- the cells of the rectangle
  set T : Finset (ZMod L × ZMod L) := (range R ×ˢ range S).image
    fun q ↦ (x μ + (q.1 : ZMod L), x ν + (q.2 : ZMod L)) with hT
  have hTcard : #T = R * S := by
    rw [hT, card_image_of_injOn, card_product, card_range, card_range]
    rintro ⟨r, s⟩ hr ⟨r', s'⟩ hr' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hr hr'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := congrArg ZMod.val (add_left_cancel h1)
    have h4 := congrArg ZMod.val (add_left_cancel h2)
    rw [ZMod.val_natCast_of_lt (hr.1.trans_le hR), ZMod.val_natCast_of_lt (hr'.1.trans_le hR)] at h3
    rw [ZMod.val_natCast_of_lt (hr.2.trans_le hS), ZMod.val_natCast_of_lt (hr'.2.trans_le hS)] at h4
    exact Prod.ext h3 h4
  have hTin : ∀ q ∈ T, ρ q.1 * σ q.2 = 1 := fun q hq ↦ by
    obtain ⟨⟨r, s⟩, h1, rfl⟩ := mem_image.1 hq
    obtain ⟨h2, h3⟩ := mem_product.1 h1
    rw [hρ, hσ, sideCount_eq_one _ hR (mem_range.1 h2), sideCount_eq_one _ hS (mem_range.1 h3),
      one_mul]
  have hTout : ∀ q ∉ T, ρ q.1 * σ q.2 = 0 := fun q hq ↦ by
    by_contra h1
    obtain ⟨r, hr, hr1⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h1)
    obtain ⟨s, hs, hs1⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h1)
    have h2 : x μ + (r : ZMod L) = q.1 := by_contra fun h ↦ hr1 (ite_eq_right h)
    have h3 : x ν + (s : ZMod L) = q.2 := by_contra fun h ↦ hs1 (ite_eq_right h)
    exact hq (mem_image.2 ⟨(r, s), mem_product.2 ⟨hr, hs⟩, Prod.ext h2 h3⟩)
  refine le_trans ?_ hcard
  by_cases h0 : a = 0
  · rw [← hTcard]
    refine card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, fun h1 ↦ ?_⟩
    have h2 := hconst q.1 q.2
    rw [h1, hTin q hq, h0, zero_add] at h2
    exact one_ne_zero h2
  · have h1 : Tᶜ ⊆ Q := fun q hq ↦ mem_filter.2 ⟨mem_univ _, fun h1 ↦ h0 ?_⟩
    · have h2 := card_le_card h1
      rw [card_compl, hTcard, Fintype.card_prod, ZMod.card] at h2
      have h3 : L ^ 2 = L * L := sq L
      omega
    · rw [← hconst q.1 q.2, h1, hTout q (mem_compl.1 hq), zero_add]

end LGT

end
