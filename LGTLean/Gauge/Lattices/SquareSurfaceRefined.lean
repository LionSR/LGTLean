/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareSurface
import Mathlib.Tactic.Ring

/-!
# A square cellulation of the surface of genus `n`, refined in both directions

The closed orientable surface `Σ_n` of genus `n ≥ 1` is the `4n`-gon with its sides identified in
the pattern `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹` (`LGT.surfacePolygon`). The cellulation
`LGT.squareSurface n L` cuts the polygon into `L` rings of `4n` squares around `2n` central
squares; every side of the polygon stays one link, so it is refined only radially. Here every
side of the polygon is also cut into `K ≥ 1` links, and the rings have `4nK` squares:

* the **corner** is the one vertex of the polygon. Every side `s = aᵢ = (i, false)` or
  `s = bᵢ = (i, true)` is cut by the **side points** `(s, i)`, the points `1, …, K - 1` of the
  side from its start, into the **side links** `(s, j)` for `j < K`, from the point `j` to the
  point `j + 1` of the side (the points `0` and `K` are the corner);
* the **ring vertices** are `(r, q)` for a ring `r < L` and a position `q < 4nK`, in the cyclic
  order of the boundary of the polygon. The position `x = K t + j` with `j < K` lies below the
  point `j` of the `t`-th side of the polygon read in the pattern, which is the point `j` of the
  side `sideOf t` when that side is followed forwards (`t ≡ 0, 1 mod 4`) and its point `K - j`
  when it is followed backwards (`t ≡ 2, 3 mod 4`). This identification of the boundary of the
  polygon respects the subdivision: the two occurrences of a side meet the rings at the same
  side points, in opposite orders. The ring `r = 0` is the innermost one;
* every ring vertex `(r, q)` has a **ring link** `((r, q), false)` to the next position on its
  ring and a **radial link** `((r, q), true)` outwards, to `(r + 1, q)`, or to the boundary point
  of the polygon below which `q` lies, for the outermost ring `r = L - 1`;
* the **center** is one more vertex inside the innermost ring, with a **spoke** `u` to every
  other position `2u` of that ring, for `u < 2nK`.

So the rings and the boundary of the polygon (the ring `r = L`, with the boundary point at every
position and the side links between them) bound the `4nKL` **squares** `(r, q)`, and the center
with the innermost ring the `2nK` **central squares** `u`, with corners the center and the
positions `2u, 2u + 1, 2u + 2`. Every face is a quadrilateral
(`LGT.RefinedSquareSurface.length_plaquette`). The cellulation has `4nKL + 2n(K - 1) + 2`
vertices, `8nKL + 4nK` links and `4nKL + 2nK` faces, of Euler characteristic `2 - 2n`
(`LGT.RefinedSquareSurface.euler_characteristic`). For `K = 1` it has the vertices, links and
faces of `LGT.squareSurface n L`, with the positions `Fin (4n)` in place of `ZMod (2n) × Bool`.

The radial links, the spoke `0` and the side links `(s, j)` with `j < K - 1` form a spanning
tree rooted at the corner (`LGT.refinedSquareSurfaceTree`): the tree path to a side point runs
along its side from the start, the tree path to a ring vertex runs to the boundary point below it
and then inwards along the radial links, and the center is reached along the spoke `0`. A
configuration of a group `G` on the links that is trivial on the tree and flat is determined by
its values on the last side links `(s, K - 1)`, the values of the sides
(`LGT.RefinedSquareSurface.eq_refinedConfig`): the square `(r, q)` makes the ring link at
`(r, q)` equal to the ring link outside it, and finally to the step of the boundary at the
position `q`, which is the value of the side at the last step of a side followed forwards, its
inverse at the first step of a side followed backwards, and the identity elsewhere; and the
central square `u` gives the spoke `u + 1` as the spoke `u` times two such steps. Conversely,
values `a` on the sides extend to such a configuration exactly when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`
(`LGT.RefinedSquareSurface.refinedConfig`,
`LGT.RefinedSquareSurface.holonomy_refinedConfig`): the product of the steps along a whole side
is the side read in the pattern (`LGT.RefinedSquareSurface.stepProd_mul`), and the last central
square closes the spokes with the relator of the polygon. In this way the fundamental group of
the cellulation is the surface group for all `K` and `L`
(`LGT.QuantumDouble.refinedSquareSurfaceFundamentalGroupEquiv`).

## Main definitions

* `LGT.refinedSquareSurface` — the square cellulation of the surface of genus `n` with sides cut
  into `K` links and `L` rings.
* `LGT.RefinedSquareSurface.squarePath`, `LGT.RefinedSquareSurface.centerPath` — the squares and
  the central squares, closed paths.
* `LGT.refinedSquareSurfacePlaquettes` — the family of all faces.
* `LGT.refinedSquareSurfaceTree` — the spanning tree of the radial links, the spoke `0` and all
  side links but the last of every side.
* `LGT.RefinedSquareSurface.stepLetter`, `LGT.RefinedSquareSurface.stepProd` — the step of the
  boundary of the polygon at a position as a group element, for values on the sides, and the
  product of the first `x` steps.
* `LGT.RefinedSquareSurface.refinedConfig` — the configuration on the cellulation of a
  configuration on the sides.

## Main results

* `LGT.RefinedSquareSurface.length_plaquette` — every face is a quadrilateral.
* `LGT.RefinedSquareSurface.card_vertex`, `LGT.RefinedSquareSurface.card_link`,
  `LGT.RefinedSquareSurface.card_face`, `LGT.RefinedSquareSurface.euler_characteristic` — the
  numbers of vertices, links and faces, and the Euler characteristic `2 - 2n`.
* `LGT.RefinedSquareSurface.stepProd_mul` — the product of the steps along the first `t` sides
  of the polygon is the product of the first `t` sides in the pattern.
* `LGT.RefinedSquareSurface.refinedConfig_of_mem` — the configuration of values on the sides is
  trivial on the tree.
* `LGT.RefinedSquareSurface.holonomy_refinedConfig` — it is flat when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`.
* `LGT.RefinedSquareSurface.eq_refinedConfig` — a flat configuration trivial on the tree is the
  configuration of its values on the sides.
* `LGT.RefinedSquareSurface.map_refinedConfig` — the configuration of values on the sides
  commutes with group homomorphisms.
* `LGT.RefinedSquareSurface.relator_eq_one` — the values on the sides of a flat configuration
  trivial on the tree satisfy `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`.
-/

open scoped commutatorElement

namespace LGT

open SquareSurface (sideOf letter prefixProd prefixProd_succ)

namespace RefinedSquareSurface

variable {n K : ℕ}

/-- The vertices of the refined cellulation: the ring vertices `inl (r, q)`, the side points
`inr (inl (s, i))` (the point `i + 1` of the side `s`), the corner `inr (inr false)` and the
center `inr (inr true)`. -/
abbrev Vertex (n K L : ℕ) : Type :=
  Fin L × Fin (4 * n * K) ⊕ ((Fin n × Bool) × Fin (K - 1) ⊕ Bool)

/-- The links of the refined cellulation: the ring links `inl ((r, q), false)`, the radial links
`inl ((r, q), true)`, the side links `inr (inl (s, j))` and the spokes `inr (inr u)`. -/
abbrev Link (n K L : ℕ) : Type :=
  (Fin L × Fin (4 * n * K)) × Bool ⊕ ((Fin n × Bool) × Fin K ⊕ Fin (2 * n * K))

/-- The faces of the refined cellulation: the squares `inl (r, q)` between the rings and the
central squares `inr u`. -/
abbrev Face (n K L : ℕ) : Type :=
  Fin L × Fin (4 * n * K) ⊕ Fin (2 * n * K)

variable (K L) in
/-- The point `i` of the side `s` of the polygon: the side point `(s, i - 1)` for `0 < i < K`, and
the corner for `i = 0` and `i ≥ K`. -/
def sidePoint (s : Fin n × Bool) (i : ℕ) : Vertex n K L :=
  if h : 0 < i ∧ i < K then .inr (.inl (s, ⟨i - 1, by omega⟩)) else .inr (.inr false)

/-- The point `0` of every side is the corner. -/
theorem sidePoint_zero (L : ℕ) (s : Fin n × Bool) : sidePoint K L s 0 = .inr (.inr false) :=
  dite_eq_right fun h ↦ Nat.lt_irrefl 0 h.1

/-- The point `i` of a side for `i ≥ K` is the corner. -/
theorem sidePoint_of_le (L : ℕ) (s : Fin n × Bool) {i : ℕ} (h : K ≤ i) :
    sidePoint K L s i = .inr (.inr false) :=
  dite_eq_right fun h' ↦ absurd h'.2 (Nat.not_lt.2 h)

/-- The point `j + 1` of the side `s` is the side point `(s, j)`. -/
theorem sidePoint_succ (L : ℕ) (s : Fin n × Bool) (j : Fin (K - 1)) :
    sidePoint K L s (j.val + 1) = .inr (.inl (s, j)) :=
  dite_eq_left ⟨Nat.succ_pos _, by omega⟩

variable [NeZero n] [NeZero K]

variable (n K L) in
/-- The point of the boundary of the polygon at the position `x`: with `x = K t + j` and `j < K`,
the point `j` of the `t`-th side read in the pattern, which is the point `j` of the side
`sideOf t` for a side followed forwards and its point `K - j` for a side followed backwards. -/
def boundary (x : ℕ) : Vertex n K L :=
  if x / K % 4 < 2 then sidePoint K L (sideOf (x / K)) (x % K)
  else sidePoint K L (sideOf (x / K)) (K - x % K)

variable (n K L) in
/-- The vertex at the ring `r` and the position `x` (taken modulo `4nK`): the ring vertex for
`r < L`, and the point of the boundary of the polygon at `x` for `r ≥ L`. -/
def vertex (r x : ℕ) : Vertex n K L :=
  if h : r < L then .inl (⟨r, h⟩, Fin.ofNat (4 * n * K) x) else boundary n K L x

end RefinedSquareSurface

open RefinedSquareSurface

/-- **The square cellulation of the closed orientable surface of genus `n` with every side of the
polygon cut into `K` links and `L` rings.** The ring link `inl ((r, q), false)` runs from the
ring vertex `(r, q)` to the next position, the radial link `inl ((r, q), true)` from `(r, q)` to
`(r + 1, q)` (the boundary of the polygon for `r = L - 1`), the side link `inr (inl (s, j))`
from the point `j` of the side `s` to its point `j + 1`, and the spoke `inr (inr u)` from the
center to the position `2u` of the innermost ring (the boundary of the polygon for `L = 0`). -/
abbrev refinedSquareSurface (n K L : ℕ) [NeZero n] [NeZero K] :
    Lattice (RefinedSquareSurface.Vertex n K L) (RefinedSquareSurface.Link n K L) where
  src
    | .inl ((r, q), _) => .inl (r, q)
    | .inr (.inl (s, j)) => sidePoint K L s j.val
    | .inr (.inr _) => .inr (.inr true)
  dst
    | .inl ((r, q), false) => vertex n K L r.val (q.val + 1)
    | .inl ((r, q), true) => vertex n K L (r.val + 1) q.val
    | .inr (.inl (s, j)) => sidePoint K L s (j.val + 1)
    | .inr (.inr u) => vertex n K L 0 (2 * u.val)

namespace RefinedSquareSurface

variable {n K L : ℕ} [NeZero n] [NeZero K]

/-! ### Positions -/

omit [NeZero n] [NeZero K] in
/-- The number `4nK` of positions on a ring, as `K` times the number of sides. -/
theorem ringSize_eq : 4 * n * K = K * (4 * n) := by ring

omit [NeZero n] [NeZero K] in
/-- The side of the polygon of a position depends on the position modulo `4nK` only. -/
theorem mod_ringSize_div (x : ℕ) : x % (4 * n * K) / K = x / K % (4 * n) := by
  rw [ringSize_eq, Nat.mod_mul_right_div_self]

omit [NeZero n] [NeZero K] in
/-- The offset on its side of a position depends on the position modulo `4nK` only. -/
theorem mod_ringSize_mod (x : ℕ) : x % (4 * n * K) % K = x % K := by
  rw [ringSize_eq, Nat.mod_mul_right_mod]

omit [NeZero K] in
/-- The side of the polygon at the corner `t` depends on `t` modulo `4n` only. -/
theorem sideOf_mod (t : ℕ) : sideOf (n := n) (t % (4 * n)) = sideOf t := by
  have h2 : t % (4 * n) % 2 = t % 2 := Nat.mod_mod_of_dvd t (Dvd.dvd.mul_right (by norm_num) n)
  simp only [sideOf, Nat.mod_mul_right_div_self, Nat.mod_mod, h2]

omit [NeZero K] in
/-- The point of the boundary of the polygon at a position depends on the position modulo
`4nK` only. -/
theorem boundary_mod (x : ℕ) : boundary n K L (x % (4 * n * K)) = boundary n K L x := by
  simp only [boundary, mod_ringSize_div, mod_ringSize_mod, sideOf_mod, Nat.mod_mul_right_mod]

/-- The vertex at a position depends on the position modulo `4nK` only. -/
theorem vertex_mod (r x : ℕ) : vertex n K L r (x % (4 * n * K)) = vertex n K L r x := by
  unfold vertex
  split_ifs
  · congr 2
    exact Fin.ext (by simp)
  · exact boundary_mod x

/-- Positions equal modulo `4nK` have the same vertex on every ring. -/
theorem vertex_congr {r x y : ℕ} (h : x % (4 * n * K) = y % (4 * n * K)) :
    vertex n K L r x = vertex n K L r y := by
  rw [← vertex_mod, h, vertex_mod]

/-- The vertex at the ring `r < L` is the ring vertex. -/
theorem vertex_of_lt {r : ℕ} (h : r < L) (x : ℕ) :
    vertex n K L r x = .inl (⟨r, h⟩, Fin.ofNat (4 * n * K) x) :=
  dite_eq_left h

/-- The vertex at the ring `r ≥ L` is the point of the boundary of the polygon. -/
theorem vertex_of_le {r : ℕ} (h : L ≤ r) (x : ℕ) : vertex n K L r x = boundary n K L x :=
  dite_eq_right (Nat.not_lt.2 h)

/-- The vertex at the ring `r < L` and the position `q` is the ring vertex `(r, q)`. -/
theorem vertex_val_of_lt {r : ℕ} (h : r < L) (q : Fin (4 * n * K)) :
    vertex n K L r q.val = .inl (⟨r, h⟩, q) := by
  rw [vertex_of_lt h, Fin.ofNat_val_eq_self]

/-- The vertex at the ring `r` and the position `q` is the ring vertex `(r, q)`. -/
theorem vertex_val (r : Fin L) (q : Fin (4 * n * K)) : vertex n K L r.val q.val = .inl (r, q) :=
  vertex_val_of_lt r.isLt q

omit [NeZero K] in
/-- On a side followed forwards, the point at offset `j` is the point `j` of the side. -/
theorem boundary_of_lt {x : ℕ} (h : x / K % 4 < 2) :
    boundary n K L x = sidePoint K L (sideOf (x / K)) (x % K) :=
  ite_eq_left h

omit [NeZero K] in
/-- On a side followed backwards, the point at offset `j` is the point `K - j` of the side. -/
theorem boundary_of_not_lt {x : ℕ} (h : ¬x / K % 4 < 2) :
    boundary n K L x = sidePoint K L (sideOf (x / K)) (K - x % K) :=
  ite_eq_right h

omit [NeZero n] [NeZero K] in
/-- The offset of the next position, inside a side. -/
theorem succ_mod_of_lt {x : ℕ} (h : x % K + 1 < K) : (x + 1) % K = x % K + 1 := by
  conv_lhs => rw [← Nat.div_add_mod x K, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

omit [NeZero n] in
/-- The next position, inside a side, lies on the same side. -/
theorem succ_div_of_lt {x : ℕ} (h : x % K + 1 < K) : (x + 1) / K = x / K := by
  conv_lhs => rw [← Nat.div_add_mod x K, add_assoc, Nat.mul_add_div (NeZero.pos K),
    Nat.div_eq_of_lt h, add_zero]

omit [NeZero n] [NeZero K] in
/-- The next position after the last step of a side has offset `0`. -/
theorem succ_mod_of_eq {x : ℕ} (h : x % K + 1 = K) : (x + 1) % K = 0 := by
  conv_lhs => rw [← Nat.div_add_mod x K, add_assoc, h, Nat.mul_add_mod, Nat.mod_self]

omit [NeZero n] in
/-- The position `K t + j` with `j < K` lies on the side `t`. -/
theorem mul_add_div {t j : ℕ} (hj : j < K) : (K * t + j) / K = t := by
  rw [Nat.mul_add_div (NeZero.pos K), Nat.div_eq_of_lt hj, add_zero]

omit [NeZero n] [NeZero K] in
/-- The position `K t + j` with `j < K` has offset `j`. -/
theorem mul_add_mod {t j : ℕ} (hj : j < K) : (K * t + j) % K = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

omit [NeZero K] in
/-- The point of the boundary of the polygon at offset `0` is the corner. -/
theorem boundary_of_mod_eq_zero {x : ℕ} (h : x % K = 0) : boundary n K L x = .inr (.inr false) := by
  unfold boundary
  rw [h, Nat.sub_zero, sidePoint_zero, sidePoint_of_le _ _ le_rfl, ite_self]

/-- The point of the boundary of the polygon at the next position, inside a side. -/
theorem boundary_succ_of_lt {x : ℕ} (h : x % K + 1 < K) :
    boundary n K L (x + 1) =
      if x / K % 4 < 2 then sidePoint K L (sideOf (x / K)) (x % K + 1)
      else sidePoint K L (sideOf (x / K)) (K - (x % K + 1)) := by
  rw [boundary, succ_div_of_lt h, succ_mod_of_lt h]

/-! ### Paths -/

variable (L) in
/-- The side link `(s, j)`, from the point `j` of the side `s` to its point `j + 1`. -/
def sideStep (s : Fin n × Bool) (j : ℕ) (hj : j < K) :
    (refinedSquareSurface n K L).Path (sidePoint K L s j) (sidePoint K L s (j + 1)) :=
  .forward (Λ := refinedSquareSurface n K L) (.inr (.inl (s, ⟨j, hj⟩))) (.nil _)

/-- On a side followed forwards, the side link at offset `j` ends at the next position. -/
theorem sidePoint_succ_eq_boundary_succ {x : ℕ} (h : x / K % 4 < 2) :
    sidePoint K L (sideOf (x / K)) (x % K + 1) = boundary n K L (x + 1) := by
  by_cases hj : x % K + 1 < K
  · rw [boundary_succ_of_lt hj, ite_eq_left h]
  · have hK : x % K + 1 = K := by have := Nat.mod_lt x (NeZero.pos K); omega
    rw [hK, sidePoint_of_le _ _ le_rfl, boundary_of_mod_eq_zero (succ_mod_of_eq hK)]

/-- On a side followed backwards, the side link `K - 1 - j` ends at the position of
offset `j`. -/
theorem sidePoint_rev_succ_eq_boundary {x : ℕ} (h : ¬x / K % 4 < 2) :
    sidePoint K L (sideOf (x / K)) ((Fin.ofNat K x).rev.val + 1) = boundary n K L x := by
  rw [boundary_of_not_lt h, Fin.val_rev, Fin.val_ofNat]
  have := Nat.mod_lt x (NeZero.pos K)
  congr 1
  omega

/-- On a side followed backwards, the side link `K - 1 - j` starts at the next position. -/
theorem sidePoint_rev_eq_boundary_succ {x : ℕ} (h : ¬x / K % 4 < 2) :
    sidePoint K L (sideOf (x / K)) (Fin.ofNat K x).rev.val = boundary n K L (x + 1) := by
  rw [Fin.val_rev, Fin.val_ofNat]
  by_cases hj : x % K + 1 < K
  · rw [boundary_succ_of_lt hj, ite_eq_right h]
  · have hK : x % K + 1 = K := by have := Nat.mod_lt x (NeZero.pos K); omega
    rw [hK, Nat.sub_self, sidePoint_zero, boundary_of_mod_eq_zero (succ_mod_of_eq hK)]

variable (L) in
/-- The step of the boundary of the polygon from the position `x` to the next: the side link
`(s, j)` forwards for `x = K t + j` on a side `s` followed forwards, and the side link
`(s, K - 1 - j)` backwards on a side followed backwards. -/
def boundaryStep (x : ℕ) :
    (refinedSquareSurface n K L).Path (boundary n K L x) (boundary n K L (x + 1)) :=
  if h : x / K % 4 < 2 then
    (sideStep L (sideOf (x / K)) (x % K) (Nat.mod_lt _ (NeZero.pos K))).cast
      (boundary_of_lt h).symm (sidePoint_succ_eq_boundary_succ h)
  else
    (Lattice.Path.backward (Λ := refinedSquareSurface n K L)
      (.inr (.inl (sideOf (x / K), (Fin.ofNat K x).rev))) (.nil _)).cast
      (sidePoint_rev_succ_eq_boundary h) (sidePoint_rev_eq_boundary_succ h)

variable (L) in
/-- The step from the position `x` to the next on the ring `r`: the ring link for `r < L`, and
for `r ≥ L`, on the boundary of the polygon, the step of the boundary. -/
def ringStep (r x : ℕ) :
    (refinedSquareSurface n K L).Path (vertex n K L r x) (vertex n K L r (x + 1)) :=
  if h : r < L then
    (Lattice.Path.forward (Λ := refinedSquareSurface n K L)
      (.inl ((⟨r, h⟩, Fin.ofNat (4 * n * K) x), false)) (.nil _)).cast (vertex_of_lt h x).symm
      (vertex_congr (by simp [Nat.mod_add_mod]))
  else (boundaryStep L x).cast (vertex_of_le (Nat.not_lt.1 h) x).symm
    (vertex_of_le (Nat.not_lt.1 h) _).symm

/-- **The square `(r, q)`**, at the ring vertex `(r, q)`: out along the radial link at `q`, along
the next ring (or the boundary of the polygon) to the next position, back in along the radial
link there, and back along the ring link at `(r, q)`. -/
def squarePath (r : Fin L) (q : Fin (4 * n * K)) :
    (refinedSquareSurface n K L).Path (.inl (r, q)) (.inl (r, q)) :=
  .forward (Λ := refinedSquareSurface n K L) (.inl ((r, q), true)) <|
    ((ringStep L (r.val + 1) q.val).cast rfl (vertex_congr (by simp))).append <|
      .backward (Λ := refinedSquareSurface n K L)
        (.inl ((r, Fin.ofNat (4 * n * K) (q.val + 1)), true)) <|
        (Lattice.Path.backward (Λ := refinedSquareSurface n K L) (.inl ((r, q), false))
          (.nil _)).cast (vertex_of_lt r.isLt _) rfl

/-- The spoke `u + 1` ends at the position `2u + 2` of the innermost ring. -/
theorem vertex_two_mul_succ (u : Fin (2 * n * K)) :
    vertex n K L 0 (2 * (Fin.ofNat (2 * n * K) (u.val + 1) : Fin (2 * n * K)).val) =
      vertex n K L 0 (2 * u.val + 1 + 1) := by
  refine vertex_congr ?_
  rw [Fin.val_ofNat, show 4 * n * K = 2 * (2 * n * K) by ring, ← Nat.mul_mod_mul_left,
    Nat.mod_mod]
  congr 1

variable (L) in
/-- **The central square `u`**, at the center: out along the spoke `u`, along the innermost ring
(or the boundary of the polygon, for `L = 0`) from the position `2u` through `2u + 1` to
`2u + 2`, and back along the spoke `u + 1`. -/
def centerPath (u : Fin (2 * n * K)) :
    (refinedSquareSurface n K L).Path (.inr (.inr true)) (.inr (.inr true)) :=
  .forward (Λ := refinedSquareSurface n K L) (.inr (.inr u)) <|
    (ringStep L 0 (2 * u.val)).append <|
    (ringStep L 0 (2 * u.val + 1)).append <|
      (Lattice.Path.backward (Λ := refinedSquareSurface n K L)
        (.inr (.inr (Fin.ofNat (2 * n * K) (u.val + 1)))) (.nil _)).cast (vertex_two_mul_succ u) rfl

end RefinedSquareSurface

open RefinedSquareSurface

/-- **The faces of the refined square cellulation of the surface of genus `n`**: the squares
`inl (r, q)` between the rings and the central squares `inr u`. -/
def refinedSquareSurfacePlaquettes (n K L : ℕ) [NeZero n] [NeZero K] :
    Face n K L → Σ x : Vertex n K L, (refinedSquareSurface n K L).Path x x
  | .inl (r, q) => ⟨_, squarePath r q⟩
  | .inr u => ⟨_, centerPath L u⟩

namespace RefinedSquareSurface

variable {n K L : ℕ} [NeZero n] [NeZero K]

/-! ### Counting -/

section Length

variable {V E : Type*} {Λ : Lattice V E}

/-- Transporting a path along equalities of its endpoints keeps its length. -/
private theorem length_cast {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) :
    (p.cast hx hy).length = p.length := by
  subst hx hy
  rfl

/-- The length of a concatenation is the sum of the lengths. -/
private theorem length_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [Lattice.Path.append, Lattice.Path.length]
  | _, _, _, .forward e p, q => by
    simp only [Lattice.Path.append, Lattice.Path.length, length_append p q]
    omega
  | _, _, _, .backward e p, q => by
    simp only [Lattice.Path.append, Lattice.Path.length, length_append p q]
    omega

end Length

/-- Every step along a ring, or along the boundary of the polygon, is one link. -/
theorem length_ringStep (r x : ℕ) : (ringStep (n := n) (K := K) L r x).length = 1 := by
  unfold ringStep boundaryStep sideStep
  split_ifs <;> simp [length_cast, Lattice.Path.length]

/-- **Every face of the refined cellulation is a quadrilateral**: its boundary path has four
links. -/
theorem length_plaquette (i : Face n K L) :
    (refinedSquareSurfacePlaquettes n K L i).2.length = 4 := by
  rcases i with ⟨r, q⟩ | u
  · simp [refinedSquareSurfacePlaquettes, squarePath, Lattice.Path.length, length_append,
      length_cast, length_ringStep]
  · simp [refinedSquareSurfacePlaquettes, centerPath, Lattice.Path.length, length_append,
      length_cast, length_ringStep]

omit [NeZero n] [NeZero K] in
/-- The refined cellulation has `4nKL + 2n(K - 1) + 2` vertices: the ring vertices, the side
points, the corner and the center. -/
theorem card_vertex : Fintype.card (Vertex n K L) = 4 * n * K * L + 2 * n * (K - 1) + 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

omit [NeZero n] [NeZero K] in
/-- The refined cellulation has `8nKL + 4nK` links: the ring and radial links, the side links
and the spokes. -/
theorem card_link : Fintype.card (Link n K L) = 8 * n * K * L + 4 * n * K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

omit [NeZero n] [NeZero K] in
/-- The refined cellulation has `4nKL + 2nK` faces: the squares and the central squares. -/
theorem card_face : Fintype.card (Face n K L) = 4 * n * K * L + 2 * n * K := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

omit [NeZero n] in
/-- **The Euler characteristic of the refined cellulation is `2 - 2n`**, that of the closed
orientable surface of genus `n`, for all `K ≥ 1` and `L`. -/
theorem euler_characteristic :
    (Fintype.card (Vertex n K L) : ℤ) - Fintype.card (Link n K L) + Fintype.card (Face n K L) =
      2 - 2 * n := by
  rw [card_vertex, card_link, card_face]
  push_cast [Nat.cast_sub (NeZero.one_le : 1 ≤ K)]
  ring

/-! ### The spanning tree -/

variable (L) in
/-- The tree path from the corner to the point `i` of the side `s`: along the side from its
start. -/
def sidePath (s : Fin n × Bool) : ∀ i, (refinedSquareSurface n K L).Path (.inr (.inr false))
    (sidePoint K L s i)
  | 0 => (Lattice.Path.nil _).cast rfl (sidePoint_zero L s).symm
  | i + 1 =>
    if h : i + 1 < K then (sidePath s i).append (sideStep L s i (by omega))
    else (Lattice.Path.nil _).cast rfl (sidePoint_of_le L s (Nat.not_lt.1 h)).symm

/-- The tree path to the point `0` of a side is empty. -/
theorem word_sidePath_zero (s : Fin n × Bool) :
    (sidePath (n := n) (K := K) L s 0).word = 1 := by
  rw [sidePath, Lattice.Path.word_cast]
  rfl

/-- The tree path to the point `i + 1 < K` of a side is that to the point `i` followed
by the side link `(s, i)`. -/
theorem word_sidePath_succ_of_lt (s : Fin n × Bool) {i : ℕ} (h : i + 1 < K) :
    (sidePath (n := n) L s (i + 1)).word =
      (sidePath L s i).word *
        (FreeGroup.of (.inr (.inl (s, (⟨i, by omega⟩ : Fin K)))) : FreeGroup (Link n K L)) := by
  rw [sidePath, dite_eq_left h]
  simp [sideStep]

/-- The tree path to the point `i ≥ K` of a side, the corner, is empty. -/
theorem word_sidePath_of_le (s : Fin n × Bool) {i : ℕ} (h : K ≤ i) :
    (sidePath (n := n) (K := K) L s i).word = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by have := NeZero.pos K; omega⟩
  rw [sidePath, dite_eq_right (by omega), Lattice.Path.word_cast]
  rfl

variable (L) in
/-- The tree path from the corner to the point of the boundary of the polygon at the position
`x`: along the side on which it lies. -/
def treeBoundary (x : ℕ) : (refinedSquareSurface n K L).Path (.inr (.inr false))
    (boundary n K L x) :=
  if h : x / K % 4 < 2 then (sidePath L (sideOf (x / K)) (x % K)).cast rfl (boundary_of_lt h).symm
  else (sidePath L (sideOf (x / K)) (K - x % K)).cast rfl (boundary_of_not_lt h).symm

variable (L) in
/-- The tree path from the corner to the vertex at the ring `r` and the position `q`: to the
point of the boundary of the polygon at `q`, and then inwards along the radial links at `q`. -/
def rayPath (r : ℕ) (q : Fin (4 * n * K)) :
    (refinedSquareSurface n K L).Path (.inr (.inr false)) (vertex n K L r q.val) :=
  if h : r < L then
    ((rayPath (r + 1) q).append (.backward (Λ := refinedSquareSurface n K L)
      (.inl ((⟨r, h⟩, q), true)) (.nil _))).cast rfl (vertex_val_of_lt h q).symm
  else (treeBoundary L q.val).cast rfl (vertex_of_le (Nat.not_lt.1 h) _).symm
termination_by L - r

/-- The tree path to the ring `r < L` is that to the ring `r + 1` followed inwards along the
radial link. -/
theorem word_rayPath_of_lt {r : ℕ} (h : r < L) (q : Fin (4 * n * K)) :
    (rayPath L r q).word =
      (rayPath L (r + 1) q).word * (FreeGroup.of (.inl ((⟨r, h⟩, q), true)))⁻¹ := by
  rw [rayPath, dite_eq_left h]
  simp

/-- The tree path to the ring `r ≥ L` is that to the boundary of the polygon. -/
theorem word_rayPath_of_le {r : ℕ} (h : L ≤ r) (q : Fin (4 * n * K)) :
    (rayPath L r q).word = (treeBoundary L q.val).word := by
  rw [rayPath, dite_eq_right (Nat.not_lt.2 h), Lattice.Path.word_cast]

variable (L) in
/-- The tree path to every vertex: to a ring vertex along the side to the boundary point below it
and inwards along the radial links, to a side point along its side, and to the center along the
spoke `0`. -/
def treePath : ∀ v, (refinedSquareSurface n K L).Path (.inr (.inr false)) v
  | .inl (r, q) => (rayPath L r.val q).cast rfl (vertex_val r q)
  | .inr (.inl (s, j)) => (sidePath L s (j.val + 1)).cast rfl (sidePoint_succ L s j)
  | .inr (.inr false) => .nil _
  | .inr (.inr true) =>
    (rayPath L 0 (Fin.ofNat (4 * n * K) 0)).append
      ((Lattice.Path.backward (Λ := refinedSquareSurface n K L) (.inr (.inr 0)) (.nil _)).cast
        (by simp) rfl)

/-- The tree path to a vertex equal to the point `i` of a side has the word of the path
along the side. -/
theorem word_treePath_eq (s : Fin n × Bool) (i : ℕ) :
    ∀ v, sidePoint K L s i = v → (treePath L v).word = (sidePath L s i).word := by
  intro v hv
  by_cases h : 0 < i ∧ i < K
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [sidePoint, dite_eq_left h] at hv
    subst hv
    simp only [treePath, Lattice.Path.word_cast]
    rfl
  · rw [sidePoint, dite_eq_right h] at hv
    subst hv
    rw [not_and_or, Nat.not_lt, Nat.not_lt] at h
    rcases h with h | h
    · obtain rfl : i = 0 := by omega
      rw [word_sidePath_zero]
      rfl
    · rw [word_sidePath_of_le _ h]
      rfl

/-- The tree path to the point `i` of a side has the word of the path along the side. -/
theorem word_treePath_sidePoint (s : Fin n × Bool) (i : ℕ) :
    (treePath L (sidePoint K L s i)).word = (sidePath L s i).word :=
  word_treePath_eq s i _ rfl

/-- The tree path to a point of the boundary of the polygon has the word of the path
along its side. -/
theorem word_treePath_boundary (x : ℕ) :
    (treePath L (boundary n K L x)).word = (treeBoundary L x).word := by
  unfold treeBoundary
  split_ifs with h
  · rw [Lattice.Path.word_cast, ← word_treePath_sidePoint, boundary_of_lt h]
  · rw [Lattice.Path.word_cast, ← word_treePath_sidePoint, boundary_of_not_lt h]

/-- The tree path to the vertex at a ring and a position has the word of the ray to it. -/
theorem word_treePath_vertex (r : ℕ) (q : Fin (4 * n * K)) :
    (treePath L (vertex n K L r q.val)).word = (rayPath L r q).word := by
  suffices ∀ v, vertex n K L r q.val = v → (treePath L v).word = (rayPath L r q).word from
    this _ rfl
  intro v hv
  by_cases h : r < L
  · rw [vertex_val_of_lt h] at hv
    subst hv
    rw [treePath, Lattice.Path.word_cast]
  · rw [vertex_of_le (Nat.not_lt.1 h)] at hv
    subst hv
    rw [word_treePath_boundary, word_rayPath_of_le (Nat.not_lt.1 h)]

/-- The tree links: the radial links, the side links `(s, j)` with `j < K - 1` and the
spoke `0`. -/
def IsTreeLink : Link n K L → Prop
  | .inl (_, b) => b = true
  | .inr (.inl (_, j)) => j.val + 1 < K
  | .inr (.inr u) => u = 0

/-- The paths along the sides use tree links only. -/
theorem word_sidePath_mem (s : Fin n × Bool) :
    ∀ i, (sidePath L s i).word ∈
      Subgroup.closure (FreeGroup.of '' {e : Link n K L | IsTreeLink e})
  | 0 => by
    rw [word_sidePath_zero]
    exact one_mem _
  | i + 1 => by
    by_cases h : i + 1 < K
    · rw [word_sidePath_succ_of_lt _ h]
      exact mul_mem (word_sidePath_mem s i) (Subgroup.subset_closure ⟨_, h, rfl⟩)
    · rw [word_sidePath_of_le _ (Nat.not_lt.1 h)]
      exact one_mem _

/-- The paths to the boundary of the polygon use tree links only. -/
theorem word_treeBoundary_mem (x : ℕ) :
    (treeBoundary L x).word ∈
      Subgroup.closure (FreeGroup.of '' {e : Link n K L | IsTreeLink e}) := by
  unfold treeBoundary
  split_ifs <;> rw [Lattice.Path.word_cast] <;> exact word_sidePath_mem _ _

/-- The rays use tree links only. -/
theorem word_rayPath_mem (r : ℕ) (q : Fin (4 * n * K)) :
    (rayPath L r q).word ∈ Subgroup.closure (FreeGroup.of '' {e : Link n K L | IsTreeLink e}) := by
  by_cases h : r < L
  · rw [word_rayPath_of_lt h]
    exact mul_mem (word_rayPath_mem (r + 1) q) (inv_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩))
  · rw [word_rayPath_of_le (Nat.not_lt.1 h)]
    exact word_treeBoundary_mem _
termination_by L - r

end RefinedSquareSurface

/-- **The spanning tree of the refined square cellulation of the surface of genus `n`**, rooted at
the corner: the radial links, the spoke `0`, and the side links `(s, j)` with `j < K - 1`, all
those of every side but the last. -/
def refinedSquareSurfaceTree (n K L : ℕ) [NeZero n] [NeZero K] :
    (refinedSquareSurface n K L).SpanningTree where
  root := .inr (.inr false)
  links := {e | IsTreeLink e}
  path := treePath L
  word_path_mem
    | .inl (r, q) => by
      rw [treePath, Lattice.Path.word_cast]
      exact word_rayPath_mem _ _
    | .inr (.inl (s, j)) => by
      rw [treePath, Lattice.Path.word_cast]
      exact word_sidePath_mem _ _
    | .inr (.inr false) => one_mem _
    | .inr (.inr true) => by
      rw [treePath, Lattice.Path.word_append, Lattice.Path.word_cast, Lattice.Path.word_backward,
        Lattice.Path.word_nil, mul_one]
      exact mul_mem (word_rayPath_mem _ _) (inv_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩))
  word_path_mul
    | .inl ((r, q), true), _ => by
      change (treePath L (.inl (r, q))).word * _ =
        (treePath L (vertex n K L (r.val + 1) q.val)).word
      rw [word_treePath_vertex, treePath, Lattice.Path.word_cast, word_rayPath_of_lt r.isLt]
      simp
    | .inl ((_, _), false), h => absurd h Bool.false_ne_true
    | .inr (.inl (s, j)), h => by
      change (treePath L (sidePoint K L s j.val)).word * _ =
        (treePath L (sidePoint K L s (j.val + 1))).word
      rw [word_treePath_sidePoint, word_treePath_sidePoint, word_sidePath_succ_of_lt _ h]
    | .inr (.inr u), h => by
      obtain rfl : u = 0 := h
      change (treePath L (.inr (.inr true))).word * _ =
        (treePath L (vertex n K L 0 (2 * (0 : Fin (2 * n * K)).val))).word
      rw [show 2 * (0 : Fin (2 * n * K)).val = (Fin.ofNat (4 * n * K) 0).val by simp,
        word_treePath_vertex, treePath, Lattice.Path.word_append, Lattice.Path.word_cast,
        Lattice.Path.word_backward, Lattice.Path.word_nil, mul_one, inv_mul_cancel_right]

namespace RefinedSquareSurface

variable {n K L : ℕ} [NeZero n] [NeZero K] {G : Type*} [Group G]

/-! ### Holonomies -/

/-- The holonomy of the step of the boundary of the polygon at the position `x = K t + j`, for
values `b` on the side links: `b (s, j)` on a side `s` followed forwards, and
`(b (s, K - 1 - j))⁻¹` on a side followed backwards. -/
def sideHol (b : (Fin n × Bool) × Fin K → G) (x : ℕ) : G :=
  if x / K % 4 < 2 then b (sideOf (x / K), Fin.ofNat K x)
  else (b (sideOf (x / K), (Fin.ofNat K x).rev))⁻¹

section Holonomy

variable (g : Link n K L → G)

/-- The holonomy of a step along the ring `r < L` is the value of the ring link. -/
theorem holonomy_ringStep_of_lt {r : ℕ} (h : r < L) (x : ℕ) :
    (ringStep L r x).holonomy g = g (.inl ((⟨r, h⟩, Fin.ofNat (4 * n * K) x), false)) := by
  rw [ringStep, dite_eq_left h]
  simp

/-- The holonomy of a step along the boundary of the polygon, by the values on the side
links. -/
theorem holonomy_ringStep_of_le {r : ℕ} (h : L ≤ r) (x : ℕ) :
    (ringStep L r x).holonomy g = sideHol (fun e ↦ g (.inr (.inl e))) x := by
  rw [ringStep, dite_eq_right (Nat.not_lt.2 h), Lattice.Path.holonomy_cast]
  unfold boundaryStep sideHol sideStep
  split_ifs <;> simp; rfl

/-- The holonomy around the square `(r, q)`. -/
theorem holonomy_squarePath (r : Fin L) (q : Fin (4 * n * K)) :
    (squarePath r q).holonomy g =
      g (.inl ((r, q), true)) * (ringStep L (r.val + 1) q.val).holonomy g *
        (g (.inl ((r, Fin.ofNat (4 * n * K) (q.val + 1)), true)))⁻¹ *
          (g (.inl ((r, q), false)))⁻¹ := by
  simp [squarePath, Lattice.Path.holonomy_append, mul_assoc]

/-- The holonomy around the central square `u`. -/
theorem holonomy_centerPath (u : Fin (2 * n * K)) :
    (centerPath L u).holonomy g =
      g (.inr (.inr u)) * (ringStep L 0 (2 * u.val)).holonomy g *
        (ringStep L 0 (2 * u.val + 1)).holonomy g *
          (g (.inr (.inr (Fin.ofNat (2 * n * K) (u.val + 1)))))⁻¹ := by
  simp [centerPath, Lattice.Path.holonomy_append, mul_assoc]

end Holonomy

/-! ### The configuration of the values on the sides -/

/-- The values on the side links of values `a` on the sides: the value of the side on its last
link `(s, K - 1)`, and the identity on the others. -/
def sideConfig (a : Fin n × Bool → G) (e : (Fin n × Bool) × Fin K) : G :=
  if e.2.val + 1 = K then a e.1 else 1

variable (K) in
/-- The step of the boundary of the polygon at the position `x` as a group element, for values
`a` on the sides: the holonomy of the step in the values `sideConfig a` on the side links. -/
def stepLetter (a : Fin n × Bool → G) (x : ℕ) : G :=
  sideHol (K := K) (sideConfig a) x

variable (K) in
/-- The product of the first `x` steps of the boundary of the polygon. -/
def stepProd (a : Fin n × Bool → G) : ℕ → G
  | 0 => 1
  | x + 1 => stepProd a x * stepLetter K a x

section Letters

variable (a : Fin n × Bool → G)

/-- The product of no steps is the identity. -/
@[simp]
theorem stepProd_zero : stepProd K a 0 = 1 :=
  rfl

/-- The product of the first `x + 1` steps. -/
theorem stepProd_succ (x : ℕ) : stepProd K a (x + 1) = stepProd K a x * stepLetter K a x :=
  rfl

/-- The step at the point `j` of the `t`-th side of the polygon in the pattern: the value of the
side at its last step when it is followed forwards, its inverse at its first step when it is
followed backwards, and the identity elsewhere. -/
theorem stepLetter_mul_add (t : ℕ) {j : ℕ} (hj : j < K) :
    stepLetter K a (K * t + j) =
      if t % 4 < 2 then (if j + 1 = K then a (sideOf t) else 1)
      else (if j = 0 then (a (sideOf t))⁻¹ else 1) := by
  have hm : Fin.ofNat K (K * t + j) = ⟨j, hj⟩ := Fin.ext (by simp [mul_add_mod hj])
  rw [stepLetter, sideHol, mul_add_div hj, hm]
  simp only [sideConfig, Fin.val_rev]
  split_ifs <;> first | omega | rfl | simp

/-- The product of the steps up to the offset `j ≤ K` on the side `t`, given that up to the
start of the side. -/
theorem stepProd_mul_add (t : ℕ) (ht : stepProd K a (K * t) = prefixProd a t) :
    ∀ j ≤ K, stepProd K a (K * t + j) = prefixProd a t *
      if t % 4 < 2 then (if j = K then a (sideOf t) else 1)
      else (if 0 < j then (a (sideOf t))⁻¹ else 1)
  | 0, _ => by
    rw [add_zero, ht]
    have := NeZero.ne K
    split_ifs <;> first | omega | simp_all
  | j + 1, hj => by
    rw [← add_assoc, stepProd_succ, stepProd_mul_add t ht j (by omega),
      stepLetter_mul_add a t (by omega), mul_assoc]
    congr 1
    split_ifs <;> first | omega | simp

/-- **The product of the steps along the first `t` sides of the polygon is the product of the
first `t` sides in the pattern**: the steps along a whole side multiply to the side read in the
pattern. -/
theorem stepProd_mul (t : ℕ) : stepProd K a (K * t) = prefixProd a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mul_add, mul_one, stepProd_mul_add a t ih K le_rfl, prefixProd_succ]
    congr 1
    unfold letter
    simp [NeZero.pos K]

/-- **The product of all steps of the boundary of the polygon is the relator**
`∏ᵢ ⁅aᵢ, bᵢ⁆`. -/
theorem stepProd_ringSize :
    stepProd K a (4 * n * K) = (List.ofFn fun i ↦ ⁅a (i, false), a (i, true)⁆).prod := by
  rw [ringSize_eq, stepProd_mul, SquareSurface.prefixProd_four_mul]

end Letters

variable (K L) in
/-- **The configuration on the refined cellulation of values `a` on the sides of the polygon**:
the step of the boundary at its position on every ring link, the identity on the radial links,
the value of the side on its last link and the identity on its other links, and on the spoke `u`
the product of the first `2u` steps of the boundary. -/
def refinedConfig (a : Fin n × Bool → G) : Link n K L → G
  | .inl ((_, q), false) => stepLetter K a q.val
  | .inl ((_, _), true) => 1
  | .inr (.inl e) => sideConfig a e
  | .inr (.inr u) => stepProd K a (2 * u.val)

/-- In the configuration of values on the sides, the step at every position `x < 4nK`, on
every ring and on the boundary of the polygon, carries the step of the boundary at `x`. -/
theorem holonomy_ringStep_refinedConfig (a : Fin n × Bool → G) (r : ℕ) {x : ℕ}
    (hx : x < 4 * n * K) : (ringStep L r x).holonomy (refinedConfig K L a) = stepLetter K a x := by
  by_cases h : r < L
  · rw [holonomy_ringStep_of_lt _ h]
    simp [refinedConfig, Nat.mod_eq_of_lt hx]
  · rw [holonomy_ringStep_of_le _ (Nat.not_lt.1 h)]
    rfl

/-- The configuration of values on the sides is trivial on the tree. -/
theorem refinedConfig_of_mem (a : Fin n × Bool → G) :
    ∀ e ∈ (refinedSquareSurfaceTree n K L).links, refinedConfig K L a e = 1
  | .inl ((_, _), true), _ => rfl
  | .inl ((_, _), false), h => absurd h Bool.false_ne_true
  | .inr (.inl (_, j)), h => ite_eq_right (Nat.ne_of_lt h)
  | .inr (.inr u), h => by
    obtain rfl : u = 0 := h
    simp [refinedConfig]

/-- **The holonomies of the configuration of values on the sides**: trivial around every square,
and around every central square trivial when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`. -/
theorem holonomy_refinedConfig (a : Fin n × Bool → G)
    (ha : (List.ofFn fun i ↦ ⁅a (i, false), a (i, true)⁆).prod = 1) :
    ∀ i, (refinedSquareSurfacePlaquettes n K L i).2.holonomy (refinedConfig K L a) = 1
  | .inl (r, q) => by
    rw [refinedSquareSurfacePlaquettes, holonomy_squarePath,
      holonomy_ringStep_refinedConfig _ _ q.isLt]
    simp [refinedConfig]
  | .inr u => by
    have hu := u.isLt
    have h4 : 2 * u.val + 1 < 4 * n * K := by
      have : 4 * n * K = 2 * (2 * n * K) := by ring
      omega
    rw [refinedSquareSurfacePlaquettes, holonomy_centerPath,
      holonomy_ringStep_refinedConfig _ _ (by omega), holonomy_ringStep_refinedConfig _ _ h4]
    simp only [refinedConfig, Fin.val_ofNat, mul_inv_eq_one]
    rw [← stepProd_succ, ← stepProd_succ]
    by_cases h : u.val + 1 < 2 * n * K
    · rw [Nat.mod_eq_of_lt h, mul_add, mul_one]
    · have he : u.val + 1 = 2 * n * K := by omega
      have h4' : 2 * u.val + 1 + 1 = 4 * n * K := by
        have : 4 * n * K = 2 * (2 * n * K) := by ring
        omega
      rw [he, Nat.mod_self, mul_zero, stepProd_zero, h4', stepProd_ringSize, ha]

omit [NeZero n] [NeZero K] in
/-- The values on the side links commute with group homomorphisms. -/
theorem map_sideConfig {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G)
    (e : (Fin n × Bool) × Fin K) : φ (sideConfig a e) = sideConfig (fun s ↦ φ (a s)) e := by
  unfold sideConfig
  split_ifs <;> simp

/-- The steps of the boundary commute with group homomorphisms. -/
theorem map_stepLetter {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) (x : ℕ) :
    φ (stepLetter K a x) = stepLetter K (fun s ↦ φ (a s)) x := by
  unfold stepLetter sideHol
  split_ifs <;> simp [map_sideConfig]

/-- The products of the steps of the boundary commute with group homomorphisms. -/
theorem map_stepProd {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) :
    ∀ x, φ (stepProd K a x) = stepProd K (fun s ↦ φ (a s)) x
  | 0 => map_one φ
  | x + 1 => by rw [stepProd_succ, stepProd_succ, map_mul, map_stepProd φ a x, map_stepLetter]

/-- The configuration of values on the sides commutes with group homomorphisms. -/
theorem map_refinedConfig {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) :
    ∀ e, φ (refinedConfig K L a e) = refinedConfig K L (fun s ↦ φ (a s)) e
  | .inl ((_, _), false) => map_stepLetter φ a _
  | .inl ((_, _), true) => map_one φ
  | .inr (.inl _) => map_sideConfig φ a _
  | .inr (.inr _) => map_stepProd φ a _

/-! ### Flat configurations trivial on the tree -/

variable (L) in
/-- The last link `(s, K - 1)` of the side `s`, which carries the value of the side. -/
def sideLink (s : Fin n × Bool) : Link n K L :=
  .inr (.inl (s, ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩))

section Unique

variable {g : Link n K L → G}
  (htree : ∀ e ∈ (refinedSquareSurfaceTree n K L).links, g e = 1)
  (hflat : ∀ i, (refinedSquareSurfacePlaquettes n K L i).2.holonomy g = 1)

include htree in
/-- In a configuration trivial on the tree, the side links carry the values `sideConfig` of the
values on the last links of the sides. -/
theorem side_eq_sideConfig :
    (fun e ↦ g (.inr (.inl e))) = sideConfig fun s ↦ g (sideLink L s) := by
  funext ⟨s, j⟩
  change _ = if j.val + 1 = K then _ else _
  split_ifs with h
  · obtain rfl : j = ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩ := Fin.ext (by
      simp only
      omega)
    rfl
  · exact htree _ (by have := j.isLt; change j.val + 1 < K; omega)

include htree hflat

/-- In a flat configuration trivial on the tree, every ring link carries the step of the boundary
of the polygon at its position: by the squares, inductively from the outside. -/
theorem holonomy_ringStep_of_flat (r : ℕ) (q : Fin (4 * n * K)) :
    (ringStep L r q.val).holonomy g = stepLetter K (fun s ↦ g (sideLink L s)) q.val := by
  by_cases h : r < L
  · have hs := hflat (.inl (⟨r, h⟩, q))
    rw [refinedSquareSurfacePlaquettes, holonomy_squarePath, htree _ rfl, htree _ rfl, one_mul,
      inv_one, mul_one, mul_inv_eq_one, holonomy_ringStep_of_flat (r + 1) q] at hs
    rw [holonomy_ringStep_of_lt _ h, Fin.ofNat_val_eq_self, ← hs]
  · rw [holonomy_ringStep_of_le _ (Nat.not_lt.1 h), side_eq_sideConfig htree]
    rfl
termination_by L - r

/-- In a flat configuration trivial on the tree, the spoke `v` carries the product of the first
`2v` steps of the boundary of the polygon: by the central squares, inductively. -/
theorem spoke_of_flat (v : ℕ) (hv : v ≤ 2 * n * K) :
    g (.inr (.inr (Fin.ofNat (2 * n * K) v))) = stepProd K (fun s ↦ g (sideLink L s)) (2 * v) := by
  induction v with
  | zero => simpa using htree (.inr (.inr 0)) rfl
  | succ v ih =>
    have h4 : 4 * n * K = 2 * (2 * n * K) := by ring
    have hvS : v % (2 * n * K) = v := Nat.mod_eq_of_lt (by omega)
    have hc := hflat (.inr (Fin.ofNat (2 * n * K) v))
    rw [refinedSquareSurfacePlaquettes, holonomy_centerPath,
      holonomy_ringStep_of_flat htree hflat 0 ⟨_, by simp only [Fin.val_ofNat]; omega⟩,
      holonomy_ringStep_of_flat htree hflat 0 ⟨_, by simp only [Fin.val_ofNat]; omega⟩,
      mul_inv_eq_one, ih (by omega)] at hc
    simp only [Fin.val_ofNat, hvS] at hc
    rw [← hc, show 2 * (v + 1) = 2 * v + 1 + 1 by ring, stepProd_succ, stepProd_succ]

/-- **The values on the sides of a flat configuration trivial on the tree satisfy the relator**
`∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`: the spoke `2nK` is the spoke `0`. -/
theorem relator_eq_one :
    (List.ofFn fun i ↦ ⁅g (sideLink L (i, false)), g (sideLink L (i, true))⁆).prod = 1 := by
  have h := spoke_of_flat htree hflat (2 * n * K) le_rfl
  rw [show Fin.ofNat (2 * n * K) (2 * n * K) = 0 from Fin.ext (by simp), htree _ rfl,
    show 2 * (2 * n * K) = 4 * n * K by ring, stepProd_ringSize] at h
  exact h.symm

/-- **A flat configuration trivial on the tree is the configuration of its values on the sides of
the polygon**, the values on the last links of the sides. -/
theorem eq_refinedConfig : g = refinedConfig K L fun s ↦ g (sideLink L s) := by
  funext e
  rcases e with ⟨⟨r, q⟩, _ | _⟩ | e | u
  · have h := holonomy_ringStep_of_flat htree hflat r.val q
    rw [holonomy_ringStep_of_lt _ r.isLt, Fin.ofNat_val_eq_self] at h
    exact h
  · exact htree _ rfl
  · exact congrFun (side_eq_sideConfig htree) e
  · have h := spoke_of_flat htree hflat u.val u.isLt.le
    rwa [Fin.ofNat_val_eq_self] at h

end Unique

end RefinedSquareSurface

end LGT
