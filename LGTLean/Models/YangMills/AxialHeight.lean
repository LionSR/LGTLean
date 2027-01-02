/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.OpenDistance
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Gauge.SingletonCuts
import LGTLean.Gauge.WilsonAdjoint

/-!
# Height functions for a pair of charges on an axis

To bound the energy of two charges at the vertices `x` and `y` from below one uses a function
`φ : V → ℤ` with `φ x = 0` and `φ y = R` that changes by at most one along every link. Then every
path from `x` to `y` has at least `R` links. For charges with an absolute centre charge `m ≥ 2` this
suffices. For `m = 1` it is required in addition that every plaquette with a link has a link along
which `φ` is constant: then the magnetic term of a plaquette cannot move one shortest path to
another one at first order.

`HasStringHeight Λ plaq x y R m` is the existence of such a function. It is shown for `x` and `y` on
a common coordinate axis, with `R` their distance, attained by a path, for every `m`:

* on the open box, `φ z = |z_i - x_i|` for the coordinate `i` on the axis;
* on the torus, `φ z` is the distance of `z_i` and `x_i` on the cycle `ℤ/L`. Points at half the
  period, which have two shortest paths, are included.

## Main definitions

* `LGT.YangMills.HasStringHeight`

## Main results

* `LGT.YangMills.HasStringHeight.le_length`: `R` bounds the length of every path.
* `LGT.YangMills.exists_stringHeight_open`, `LGT.YangMills.exists_stringHeight_torus`: the two
  lattices.
-/

namespace LGT.YangMills

variable {V E P : Type*} [DecidableEq E]
  {Λ : Lattice V E} {x y : V} {m : ℕ} {R : ℕ} {plaq : P → Σ z : V, Λ.Path z z}

/-- There is a function `φ : V → ℤ` with `φ x = 0` and `φ y = R` that changes by at most one along
every link and, unless `m ≥ 2`, is constant along at least one link of every plaquette that has
links. Here `m` stands for the absolute value of the centre charge at `x`. -/
def HasStringHeight (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
    (x y : V) (R : ℕ) (m : ℕ) : Prop :=
  ∃ φ : V → ℤ, (∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) ∧ φ x = 0 ∧ φ y = R ∧
    (2 ≤ m ∨ ∀ i, (plaq i).2.links.Nonempty →
      ∃ e ∈ (plaq i).2.links, φ (Λ.src e) = φ (Λ.dst e))

/-- For `m ≥ 2` a height function exists whenever every path from `x` to `y` has at least `R`
links. -/
theorem hasStringHeight_of_large_charge (plaq : P → Σ x : V, Λ.Path x x)
    (hm : 2 ≤ m) (h : ∀ p : Λ.Path x y, R ≤ p.length) :
    HasStringHeight Λ plaq x y R m := by
  obtain ⟨φ, hφ, hx, hy⟩ := Lattice.exists_potential_of_forall_path h
  exact ⟨φ, hφ, hx, hy, .inl hm⟩

/-- If a height function of height `R` exists, then every path from `x` to `y` has at least `R`
links. -/
theorem HasStringHeight.le_length (h : HasStringHeight Λ plaq x y R m)
    (p : Λ.Path x y) : R ≤ p.length := by
  obtain ⟨_, hφ, hx, hy, _⟩ := h
  have hp := Lattice.Path.sub_le_length hφ p
  rw [hx, hy, sub_zero] at hp
  exact_mod_cast hp

variable {L d : ℕ}

/-- In an open box let `x` and `y` differ in the coordinate `i` only. Then there is a path of the
length `|x_i - y_i|`, and a height function of this height exists for every `m`. -/
theorem exists_stringHeight_open (m : ℕ) (x y : Fin d → Fin L)
    (i : Fin d) (hxy : ∀ j ≠ i, y j = x j) :
    ∃ p : (hypercubicOpen L d).Path x y, p.length = segmentDist (x i) (y i) ∧
      HasStringHeight _ (hypercubicOpenSquares L d) x y p.length m := by
  obtain ⟨p, hp⟩ := exists_length_eq_segmentSum x y
  have hlen : p.length = segmentDist (x i) (y i) := by
    rw [hp, segmentSum, Finset.sum_eq_single i]
    · intro j _ hj
      simp [hxy j hj, segmentDist]
    simp
  let φ := fun z : Fin d → Fin L ↦ (segmentDist (x i) (z i) : ℤ)
  have hflat (e : HypercubicOpenLink L d) (he : i ≠ e.val.2) :
      φ ((hypercubicOpen L d).src e) = φ ((hypercubicOpen L d).dst e) := by
    simp [φ, hypercubicOpenStep_of_ne _ _ he]
  refine ⟨p, hlen, φ, ?_, by simp [φ, segmentDist], by rw [hlen], .inr ?_⟩
  · intro e
    by_cases he : i = e.val.2
    · simp only [φ, segmentDist, he, hypercubicOpenStep_self]
      rw [abs_le]
      omega
    simp [hflat e he]
  · intro q _
    change ∃ e ∈ (hypercubicOpenPlaquette q.val).links, _
    rw [links_hypercubicOpenPlaquette]
    by_cases he : i = q.val.val.2.val.1
    · exact ⟨q.val.link₄, by simp, hflat _ (ne_of_eq_of_ne he q.property.ne)⟩
    exact ⟨q.val.link₁, by simp, hflat _ he⟩

private theorem exists_axis_path_torus (x y : Fin d → ZMod L) (i : Fin d)
    (hxy : ∀ j ≠ i, y j = x j) (k : ℕ) (hk : (k : ZMod L) = y i - x i) :
    ∃ p : (hypercubicTorus L d).Path x y, p.length = k := by
  have he : x + Pi.single i (k : ZMod L) = y := by
    ext j
    by_cases hj : j = i
    · simp [hj, hk]
    simp [Pi.single_eq_of_ne hj, hxy j hj]
  suffices h : ∃ p : (hypercubicTorus L d).Path x (x + Pi.single i (k : ZMod L)),
      p.length = k by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.cast rfl he, by simpa using hp⟩
  clear he hk hxy y
  induction k with
  | zero => exact ⟨(Lattice.Path.nil x).cast rfl (by simp), by simp [Lattice.Path.length]⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.append ((Lattice.Path.forward (Λ := hypercubicTorus L d)
      (x + Pi.single i (k : ZMod L), i) (.nil _)).cast rfl
        (by simp [add_assoc, ← Pi.single_add])), ?_⟩
    simp [Lattice.Path.length_append, Lattice.Path.length, hp]

/-- On a torus let `x` and `y` differ in the coordinate `i` only. Then there is a path whose length
is the distance of `x_i` and `y_i` on the cycle `ℤ/L`, and a height function of this height exists
for every `m`, also at the distance `L / 2`. -/
theorem exists_stringHeight_torus [NeZero L] (m : ℕ) (x y : Fin d → ZMod L)
    (i : Fin d) (hxy : ∀ j ≠ i, y j = x j) :
    ∃ p : (hypercubicTorus L d).Path x y, p.length = torusDist (x i) (y i) ∧
      HasStringHeight _ (hypercubicSquares L d) x y p.length m := by
  have hpath : ∃ p : (hypercubicTorus L d).Path x y, p.length = torusDist (x i) (y i) := by
    have h := ZMod.coe_valMinAbs (y i - x i)
    rcases Int.natAbs_eq (y i - x i).valMinAbs with he | he
    · rw [he, Int.cast_natCast] at h
      exact exists_axis_path_torus x y i hxy _ h
    rw [he, Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg, neg_sub] at h
    obtain ⟨p, hp⟩ := exists_axis_path_torus y x i (fun j h ↦ (hxy j h).symm) _ h
    exact ⟨p.reverse, by rw [Lattice.Path.length_reverse, hp]; rfl⟩
  obtain ⟨p, hp⟩ := hpath
  let φ := fun z : Fin d → ZMod L ↦ (torusDist (x i) (z i) : ℤ)
  have hflat (e : (Fin d → ZMod L) × Fin d) (he : i ≠ e.2) :
      φ ((hypercubicTorus L d).src e) = φ ((hypercubicTorus L d).dst e) := by
    simp [φ, Pi.single_eq_of_ne he]
  refine ⟨p, hp, φ, ?_, by simp [φ, torusDist_self], by rw [hp], .inr ?_⟩
  · intro e
    by_cases he : i = e.2
    · simp only [φ, he, Pi.add_apply, Pi.single_eq_same]
      have := torusDist_add_one_le (x e.2) (e.1 e.2)
      have := torusDist_le_add_one (x e.2) (e.1 e.2)
      rw [abs_le]
      omega
    simp [hflat e he]
  · rintro ⟨z, ⟨⟨j, k⟩, hjk⟩⟩ _
    change ∃ e ∈ (hypercubicPlaquette z j k).links, _
    rw [links_hypercubicPlaquette]
    by_cases he : i = j
    · exact ⟨(z, k), by simp, hflat _ (ne_of_eq_of_ne he hjk.ne)⟩
    exact ⟨(z, j), by simp, hflat _ he⟩

end LGT.YangMills
