/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FundamentalGroup
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.ZMod.Basic

/-!
# A square cellulation of the closed orientable surface of genus `n`

The closed orientable surface `Σ_n` of genus `n ≥ 1` is the `4n`-gon with its sides identified in
the pattern `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹` (`LGT.surfacePolygon`). Here the polygon is
cut into squares, with `L` concentric rings of `4n` vertices each, for any `L`:

* the **corner** is the one vertex of the polygon, and the **sides** `aᵢ = (i, false)` and
  `bᵢ = (i, true)` are the `2n` loops at it, as in the one-vertex cellulation;
* the **ring vertices** are `(r, p)` for a ring `r < L` and a position `p = (k, c)` with
  `k : ZMod (2n)` and `c : Bool`, the `4n` positions in the cyclic order `(0, false), (0, true),
  (1, false), …`; the position `(k, c)` lies below the corner `t = 2k + c` of the polygon, the
  start of its `t`-th side. The ring `r = 0` is the innermost one;
* every ring vertex `(r, p)` has a **ring link** `((r, p), false)` to the next position on its
  ring and a **radial link** `((r, p), true)` outwards, to `(r + 1, p)`, or to the corner for the
  outermost ring `r = L - 1`;
* the **center** is one more vertex inside the innermost ring, with a **spoke** `k` to every
  other position `(0, (k, false))` of that ring.

So the rings and the sides of the polygon (the ring `r = L`, the vertex at every position being
the corner and the link from the position `t` to the next being the `t`-th side, read in the
pattern) bound the `4n L` **squares** `(r, p)`, and the center with the innermost ring the `2n`
**central squares** `k`, with corners the center and the positions `(k, false), (k, true),
(k + 1, false)`. Every face is a quadrilateral, all of them are oriented coherently, and the
outer squares meet the sides of the polygon as the face of the polygon does. For `L = 0` there
are no rings: the polygon is cut by the center into `2n` quadrilaterals. The cellulation has
`4nL + 2` vertices, `8nL + 4n` links and `4nL + 2n` faces, of Euler characteristic `2 - 2n`.

The radial links and the spoke `0` form a spanning tree rooted at the corner
(`LGT.squareSurfaceTree`): the tree path to a ring vertex runs inwards along the radial links,
and the center is reached along the spoke `0`. A configuration of a group `G` on the links that
is trivial on the tree and flat is determined by its values on the sides
(`LGT.SquareSurface.eq_polygonConfig`): the square `(r, p)` makes the ring link at `(r, p)` equal
to the ring link outside it, and finally to the side of the polygon at the position `p`, and the
central square `k` gives the spoke `k + 1` as the spoke `k` times two sides. Conversely, the
values `a` on the sides extend to such a configuration exactly when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`
(`LGT.SquareSurface.polygonConfig`, `LGT.SquareSurface.holonomy_polygonConfig`): the last
central square closes the spokes with the relator of the polygon. In this way the fundamental
group of the cellulation is the surface group
(`LGT.QuantumDouble.squareSurfaceFundamentalGroupEquiv`).

## Main definitions

* `LGT.squareSurface` — the square cellulation of the surface of genus `n` with `L` rings.
* `LGT.SquareSurface.squarePath`, `LGT.SquareSurface.centerPath` — the squares and the central
  squares, closed paths.
* `LGT.squareSurfacePlaquettes` — the family of all faces.
* `LGT.squareSurfaceTree` — the spanning tree of the radial links and the spoke `0`.
* `LGT.SquareSurface.letter`, `LGT.SquareSurface.prefixProd` — the side of the polygon at a
  position as a group element, read in the pattern, and the product of the first `t` of them.
* `LGT.SquareSurface.polygonConfig` — the configuration on the cellulation of a configuration on
  the sides.

## Main results

* `LGT.SquareSurface.prefixProd_four_mul` — the product of the `4n` sides in the pattern is the
  relator `∏ᵢ ⁅aᵢ, bᵢ⁆`.
* `LGT.SquareSurface.polygonConfig_of_mem` — the configuration of a configuration on the sides is
  trivial on the tree.
* `LGT.SquareSurface.holonomy_polygonConfig` — it is flat when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`.
* `LGT.SquareSurface.eq_polygonConfig` — a flat configuration trivial on the tree is the
  configuration of its values on the sides.
* `LGT.SquareSurface.map_polygonConfig` — the configuration of values on the sides commutes with
  group homomorphisms.
* `LGT.SquareSurface.relator_eq_one` — the values on the sides of a flat configuration trivial on
  the tree satisfy `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`.
-/

open scoped commutatorElement

namespace LGT

namespace SquareSurface

variable {n : ℕ}

/-- The position after `p` on a ring: `(k, false)` is followed by `(k, true)`, and `(k, true)` by
`(k + 1, false)`. -/
abbrev next : ZMod (2 * n) × Bool → ZMod (2 * n) × Bool
  | (k, false) => (k, true)
  | (k, true) => (k + 1, false)

/-- The index `2k + c` of the position `(k, c)`: the corner of the `4n`-gon above it, and the
side of the polygon that starts there. -/
def index (p : ZMod (2 * n) × Bool) : ℕ :=
  2 * p.1.val + p.2.toNat

@[simp]
theorem index_false (k : ZMod (2 * n)) : index (k, false) = 2 * k.val :=
  rfl

@[simp]
theorem index_true (k : ZMod (2 * n)) : index (k, true) = 2 * k.val + 1 :=
  rfl

variable (L : ℕ) in
/-- The vertex at the ring `r` and the position `p`: the ring vertex `(r, p)` for `r < L`, and the
corner `inr false` for `r ≥ L`. -/
def vertex (r : ℕ) (p : ZMod (2 * n) × Bool) : Fin L × (ZMod (2 * n) × Bool) ⊕ Bool :=
  if h : r < L then .inl (⟨r, h⟩, p) else .inr false

theorem vertex_of_lt {L r : ℕ} (h : r < L) (p : ZMod (2 * n) × Bool) :
    vertex L r p = .inl (⟨r, h⟩, p) :=
  dite_eq_left h

theorem vertex_of_le {L r : ℕ} (h : L ≤ r) (p : ZMod (2 * n) × Bool) :
    vertex L r p = .inr false :=
  dite_eq_right (Nat.not_lt.2 h)

theorem vertex_val {L : ℕ} (r : Fin L) (p : ZMod (2 * n) × Bool) :
    vertex L r.val p = .inl (r, p) :=
  vertex_of_lt r.isLt p

end SquareSurface

open SquareSurface

/-- **The square cellulation of the closed orientable surface of genus `n` with `L` rings.**
The vertices are the ring vertices `inl (r, p)`, the corner `inr false` and the center
`inr true`. The links are the ring link `inl ((r, p), false)` from `(r, p)` to the next position,
the radial link `inl ((r, p), true)` from `(r, p)` to `(r + 1, p)` (the corner for `r = L - 1`),
the side `inr (inl s)` of the polygon, a loop at the corner, and the spoke `inr (inr k)` from the
center to the position `(k, false)` of the innermost ring (the corner for `L = 0`). -/
abbrev squareSurface (n L : ℕ) :
    Lattice (Fin L × (ZMod (2 * n) × Bool) ⊕ Bool)
      ((Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n))) where
  src
    | .inl ((r, p), _) => vertex L r.val p
    | .inr (.inl _) => .inr false
    | .inr (.inr _) => .inr true
  dst
    | .inl ((r, p), false) => vertex L r.val (next p)
    | .inl ((r, p), true) => vertex L (r.val + 1) p
    | .inr (.inl _) => .inr false
    | .inr (.inr k) => vertex L 0 (k, false)

namespace SquareSurface

variable {n L : ℕ} [NeZero n]

/-! ### The sides of the polygon in the pattern -/

/-- The side of the polygon at the corner `t`, in the pattern `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯`: the side
`aᵢ` or `bᵢ` for `i = ⌊t / 4⌋`, the second when `t` is odd (indices are taken modulo `4n`). -/
def sideOf (t : ℕ) : Fin n × Bool :=
  (⟨t / 4 % n, Nat.mod_lt _ (NeZero.pos n)⟩, decide (t % 2 = 1))

/-- The side of the polygon at the corner `t` as a group element, for the values `a` on the
sides: `a (sideOf t)`, inverted for the third and fourth side of every commutator. -/
def letter {G : Type*} [Group G] (a : Fin n × Bool → G) (t : ℕ) : G :=
  if t % 4 < 2 then a (sideOf t) else (a (sideOf t))⁻¹

/-- The product of the first `t` sides of the polygon in the pattern. -/
def prefixProd {G : Type*} [Group G] (a : Fin n × Bool → G) : ℕ → G
  | 0 => 1
  | t + 1 => prefixProd a t * letter a t

section Letters

variable {G : Type*} [Group G] (a : Fin n × Bool → G)

@[simp]
theorem prefixProd_zero : prefixProd a 0 = 1 :=
  rfl

theorem prefixProd_succ (t : ℕ) : prefixProd a (t + 1) = prefixProd a t * letter a t :=
  rfl

theorem letter_four_mul_add (i c : ℕ) (hc : c < 4) :
    letter a (4 * i + c) =
      if c < 2 then a (⟨i % n, Nat.mod_lt _ (NeZero.pos n)⟩, decide (c % 2 = 1))
      else (a (⟨i % n, Nat.mod_lt _ (NeZero.pos n)⟩, decide (c % 2 = 1)))⁻¹ := by
  have h4 : (4 * i + c) % 4 = c := by omega
  have hd : (4 * i + c) / 4 = i := by omega
  have h2 : (4 * i + c) % 2 = c % 2 := by omega
  simp only [letter, sideOf, h4, hd, h2]

/-- The commutator of the sides `aᵢ` and `bᵢ`, for `i` taken modulo `n`. -/
def commAt (i : ℕ) : G :=
  ⁅a (⟨i % n, Nat.mod_lt _ (NeZero.pos n)⟩, false), a (⟨i % n, Nat.mod_lt _ (NeZero.pos n)⟩, true)⁆

theorem prefixProd_four_mul_succ (i : ℕ) :
    prefixProd a (4 * (i + 1)) = prefixProd a (4 * i) * commAt a i := by
  have h := letter_four_mul_add a i
  rw [show 4 * (i + 1) = 4 * i + 3 + 1 by omega, prefixProd_succ, prefixProd_succ,
    prefixProd_succ, prefixProd_succ]
  change prefixProd a (4 * i) * letter a (4 * i + 0) * letter a (4 * i + 1) *
    letter a (4 * i + 2) * letter a (4 * i + 3) = _
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp [commAt, commutatorElement_def, mul_assoc]

theorem prefixProd_four_mul_eq_prod_range (i : ℕ) :
    prefixProd a (4 * i) = ((List.range i).map (commAt a)).prod := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prefixProd_four_mul_succ, ih, List.range_succ, List.map_append, List.prod_append]
    simp

/-- **The product of the `4n` sides of the polygon in the pattern is the relator**
`∏ᵢ ⁅aᵢ, bᵢ⁆`, the holonomy of the face of the polygon (`LGT.holonomy_surfacePlaquette`). -/
theorem prefixProd_four_mul :
    prefixProd a (4 * n) = (List.ofFn fun i ↦ ⁅a (i, false), a (i, true)⁆).prod := by
  rw [prefixProd_four_mul_eq_prod_range, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  congr 2
  funext i
  simp [commAt, Nat.mod_eq_of_lt i.isLt]

end Letters

/-! ### Paths -/

/-- The side of the polygon at the corner `t`, as a closed path at the corner: the loop
`sideOf t`, followed backwards for the third and fourth side of every commutator. -/
def sidePath (t : ℕ) : (squareSurface n L).Path (Sum.inr false) (Sum.inr false) :=
  if t % 4 < 2 then .forward (Sum.inr (Sum.inl (sideOf t))) (.nil _)
  else .backward (Sum.inr (Sum.inl (sideOf t))) (.nil _)

/-- The step from the position `p` to the next one on the ring `r`: the ring link for `r < L`,
and for `r ≥ L`, on the boundary of the polygon, the side of the polygon at the corner of `p`. -/
def ringStep (r : ℕ) (p : ZMod (2 * n) × Bool) :
    (squareSurface n L).Path (vertex L r p) (vertex L r (next p)) :=
  if h : r < L then .forward (Λ := squareSurface n L) (.inl ((⟨r, h⟩, p), false)) (.nil _)
  else (sidePath (index p)).cast (vertex_of_le (Nat.not_lt.1 h) p).symm
    (vertex_of_le (Nat.not_lt.1 h) _).symm

/-- **The square `(r, p)`**, at the ring vertex `(r, p)`: out along the radial link at `p`, along
the next ring (or the side of the polygon) to the next position, back in along the radial link
there, and back along the ring `r`. -/
def squarePath (r : Fin L) (p : ZMod (2 * n) × Bool) :
    (squareSurface n L).Path (vertex L r.val p) (vertex L r.val p) :=
  .forward (Sum.inl ((r, p), true)) <| (ringStep (r.val + 1) p).append <|
    .backward (Sum.inl ((r, next p), true)) <| (ringStep r.val p).reverse

/-- **The central square `k`**, at the center: out along the spoke `k`, along the innermost ring
(or the polygon, for `L = 0`) from the position `(k, false)` through `(k, true)` to
`(k + 1, false)`, and back along the spoke `k + 1`. -/
def centerPath (k : ZMod (2 * n)) : (squareSurface n L).Path (Sum.inr true) (Sum.inr true) :=
  .forward (Sum.inr (Sum.inr k)) <| (ringStep 0 (k, false)).append <|
    (ringStep 0 (k, true)).append <| .backward (Sum.inr (Sum.inr (k + 1))) (.nil _)

end SquareSurface

open SquareSurface

/-- **The faces of the square cellulation of the surface of genus `n`**: the squares `inl (r, p)`
between the rings and the central squares `inr k`. -/
def squareSurfacePlaquettes (n L : ℕ) [NeZero n] :
    Fin L × (ZMod (2 * n) × Bool) ⊕ ZMod (2 * n) →
      Σ x : Fin L × (ZMod (2 * n) × Bool) ⊕ Bool, (squareSurface n L).Path x x
  | .inl (r, p) => ⟨_, squarePath r p⟩
  | .inr k => ⟨_, centerPath k⟩

namespace SquareSurface

variable {n L : ℕ} [NeZero n]

/-! ### The spanning tree -/

/-- The tree path from the corner to the vertex at the ring `r` and the position `p`: inwards
along the radial links at `p`. -/
def rayPath (r : ℕ) (p : ZMod (2 * n) × Bool) :
    (squareSurface n L).Path (Sum.inr false) (vertex L r p) :=
  if h : r < L then
    (rayPath (r + 1) p).append (.backward (Λ := squareSurface n L) (.inl ((⟨r, h⟩, p), true))
      (.nil _))
  else (Lattice.Path.nil _).cast rfl (vertex_of_le (Nat.not_lt.1 h) p).symm
termination_by L - r

omit [NeZero n] in
theorem word_rayPath_of_lt {r : ℕ} (h : r < L) (p : ZMod (2 * n) × Bool) :
    (rayPath (L := L) r p).word =
      (rayPath (L := L) (r + 1) p).word * (FreeGroup.of (.inl ((⟨r, h⟩, p), true)))⁻¹ := by
  rw [rayPath, dite_eq_left h]
  simp

omit [NeZero n] in
theorem word_rayPath_of_le {r : ℕ} (h : L ≤ r) (p : ZMod (2 * n) × Bool) :
    (rayPath (L := L) r p).word = 1 := by
  rw [rayPath, dite_eq_right (Nat.not_lt.2 h)]
  simp

/-- The tree path to every vertex: inwards along the radial links to a ring vertex, and along the
spoke `0` to the center. -/
def treePath : ∀ v, (squareSurface n L).Path (Sum.inr false) v
  | .inl (r, p) => (rayPath r.val p).cast rfl (vertex_val r p)
  | .inr false => .nil _
  | .inr true => (rayPath 0 (0, false)).append (.backward (Sum.inr (Sum.inr 0)) (.nil _))

omit [NeZero n] in
theorem word_treePath_eq (r : ℕ) (p : ZMod (2 * n) × Bool) :
    ∀ v, vertex L r p = v → (treePath v).word = (rayPath (L := L) r p).word
  | .inl (r', p'), hv => by
    by_cases h : r < L
    · rw [vertex_of_lt h, Sum.inl.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp [treePath]
    · rw [vertex_of_le (Nat.not_lt.1 h)] at hv
      cases hv
  | .inr false, hv => by
    by_cases h : r < L
    · rw [vertex_of_lt h] at hv
      cases hv
    · rw [word_rayPath_of_le (Nat.not_lt.1 h)]
      rfl
  | .inr true, hv => by
    by_cases h : r < L
    · rw [vertex_of_lt h] at hv
      cases hv
    · rw [vertex_of_le (Nat.not_lt.1 h)] at hv
      cases hv

omit [NeZero n] in
theorem word_treePath_vertex (r : ℕ) (p : ZMod (2 * n) × Bool) :
    (treePath (vertex L r p)).word = (rayPath (L := L) r p).word :=
  word_treePath_eq r p _ rfl

/-- The tree links: the radial links and the spoke `0`. -/
def IsTreeLink : (Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n)) → Prop
  | .inl (_, b) => b = true
  | .inr (.inl _) => False
  | .inr (.inr k) => k = 0

omit [NeZero n] in
theorem word_rayPath_mem (r : ℕ) (p : ZMod (2 * n) × Bool) :
    (rayPath (L := L) r p).word ∈ Subgroup.closure (FreeGroup.of '' {e | IsTreeLink e}) := by
  by_cases h : r < L
  · rw [word_rayPath_of_lt h]
    exact mul_mem (word_rayPath_mem (r + 1) p)
      (inv_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩))
  · rw [word_rayPath_of_le (Nat.not_lt.1 h)]
    exact one_mem _
termination_by L - r

end SquareSurface

/-- **The spanning tree of the square cellulation of the surface of genus `n`**, rooted at the
corner: the radial links and the spoke `0`. -/
def squareSurfaceTree (n L : ℕ) : (squareSurface n L).SpanningTree where
  root := .inr false
  links := {e | IsTreeLink e}
  path := treePath
  word_path_mem
    | .inl (r, p) => by
      rw [treePath, Lattice.Path.word_cast]
      exact word_rayPath_mem _ _
    | .inr false => one_mem _
    | .inr true => by
      rw [treePath, Lattice.Path.word_append, Lattice.Path.word_backward, Lattice.Path.word_nil,
        mul_one]
      exact mul_mem (word_rayPath_mem _ _) (inv_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩))
  word_path_mul
    | .inl ((r, p), true), _ => by
      change (treePath (vertex L r.val p)).word * _ = (treePath (vertex L (r.val + 1) p)).word
      rw [word_treePath_vertex, word_treePath_vertex, word_rayPath_of_lt r.isLt]
      simp
    | .inl ((_, _), false), h => absurd h Bool.false_ne_true
    | .inr (.inl _), h => h.elim
    | .inr (.inr k), h => by
      obtain rfl : k = 0 := h
      change (treePath (Sum.inr true)).word * _ = (treePath (vertex L 0 (0, false))).word
      rw [word_treePath_vertex]
      simp [treePath]

namespace SquareSurface

variable {n L : ℕ} [NeZero n] {G : Type*} [Group G]

/-! ### Holonomies -/

section Holonomy

variable (g : (Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n)) → G)

theorem holonomy_sidePath (t : ℕ) :
    (sidePath (L := L) t).holonomy g = letter (fun s ↦ g (.inr (.inl s))) t := by
  unfold sidePath letter
  split_ifs <;> simp

theorem holonomy_ringStep_of_lt {r : ℕ} (h : r < L) (p : ZMod (2 * n) × Bool) :
    (ringStep r p).holonomy g = g (.inl ((⟨r, h⟩, p), false)) := by
  rw [ringStep, dite_eq_left h]
  simp

theorem holonomy_ringStep_of_le {r : ℕ} (h : L ≤ r) (p : ZMod (2 * n) × Bool) :
    (ringStep r p).holonomy g = letter (fun s ↦ g (.inr (.inl s))) (index p) := by
  rw [ringStep, dite_eq_right (Nat.not_lt.2 h), Lattice.Path.holonomy_cast, holonomy_sidePath]

theorem holonomy_squarePath (r : Fin L) (p : ZMod (2 * n) × Bool) :
    (squarePath r p).holonomy g =
      g (.inl ((r, p), true)) * (ringStep (L := L) (r.val + 1) p).holonomy g *
        (g (.inl ((r, next p), true)))⁻¹ * ((ringStep (L := L) r.val p).holonomy g)⁻¹ := by
  simp [squarePath, Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse, mul_assoc]

theorem holonomy_centerPath (k : ZMod (2 * n)) :
    (centerPath (L := L) k).holonomy g =
      g (.inr (.inr k)) * (ringStep (L := L) 0 (k, false)).holonomy g *
        (ringStep (L := L) 0 (k, true)).holonomy g * (g (.inr (.inr (k + 1))))⁻¹ := by
  simp [centerPath, Lattice.Path.holonomy_append, mul_assoc]

end Holonomy

/-! ### The configuration of the values on the sides -/

variable (L) in
/-- **The configuration on the cellulation of values `a` on the sides of the polygon**: the side
of the polygon at its position on every ring link, the identity on the radial links, and on the
spoke `k` the product of the first `2k` sides in the pattern. -/
def polygonConfig (a : Fin n × Bool → G) :
    (Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n)) → G
  | .inl ((_, p), false) => letter a (index p)
  | .inl ((_, _), true) => 1
  | .inr (.inl s) => a s
  | .inr (.inr k) => prefixProd a (2 * k.val)

theorem holonomy_ringStep_polygonConfig (a : Fin n × Bool → G) (r : ℕ)
    (p : ZMod (2 * n) × Bool) :
    (ringStep r p).holonomy (polygonConfig L a) = letter a (index p) := by
  by_cases h : r < L
  · rw [holonomy_ringStep_of_lt _ h]
    rfl
  · rw [holonomy_ringStep_of_le _ (Nat.not_lt.1 h)]
    rfl

/-- The configuration of values on the sides is trivial on the tree. -/
theorem polygonConfig_of_mem (a : Fin n × Bool → G) :
    ∀ e ∈ (squareSurfaceTree n L).links, polygonConfig L a e = 1
  | .inl ((_, _), true), _ => rfl
  | .inl ((_, _), false), h => absurd h Bool.false_ne_true
  | .inr (.inl _), h => h.elim
  | .inr (.inr k), h => by
    obtain rfl : k = 0 := h
    simp [polygonConfig]

theorem val_add_one_eq {m : ℕ} [NeZero m] (k : ZMod m) :
    (k + 1).val = k.val + 1 ∨ (k + 1 = 0 ∧ k.val + 1 = m) := by
  have hc : ((k.val + 1 : ℕ) : ZMod m) = k + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hle : k.val + 1 ≤ m := ZMod.val_lt k
  rcases hle.lt_or_eq with hlt | heq
  · left
    rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · right
    refine ⟨?_, heq⟩
    rw [← hc, heq, ZMod.natCast_self]

/-- **The holonomies of the configuration of values on the sides**: trivial around every square,
and around every central square trivial when `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`. -/
theorem holonomy_polygonConfig (a : Fin n × Bool → G)
    (ha : (List.ofFn fun i ↦ ⁅a (i, false), a (i, true)⁆).prod = 1) :
    ∀ i, (squareSurfacePlaquettes n L i).2.holonomy (polygonConfig L a) = 1
  | .inl (r, p) => by
    rw [squareSurfacePlaquettes, holonomy_squarePath, holonomy_ringStep_polygonConfig,
      holonomy_ringStep_polygonConfig]
    simp [polygonConfig]
  | .inr k => by
    rw [squareSurfacePlaquettes, holonomy_centerPath, holonomy_ringStep_polygonConfig,
      holonomy_ringStep_polygonConfig]
    simp only [polygonConfig, index_false, index_true, mul_inv_eq_one]
    rcases val_add_one_eq k with h | ⟨hk, h⟩
    · rw [h, mul_add, mul_one, show 2 * k.val + 2 = 2 * k.val + 1 + 1 by omega, prefixProd_succ,
        prefixProd_succ]
    · rw [hk, ZMod.val_zero, mul_zero, prefixProd_zero, ← prefixProd_succ, ← prefixProd_succ,
        show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by omega, h, ← mul_assoc,
        show 2 * 2 = 4 by rfl, prefixProd_four_mul, ha]

theorem map_letter {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) (t : ℕ) :
    φ (letter a t) = letter (fun s ↦ φ (a s)) t := by
  unfold letter
  split_ifs <;> simp

theorem map_prefixProd {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) :
    ∀ t, φ (prefixProd a t) = prefixProd (fun s ↦ φ (a s)) t
  | 0 => map_one φ
  | t + 1 => by rw [prefixProd_succ, prefixProd_succ, map_mul, map_prefixProd φ a t, map_letter]

/-- The configuration of values on the sides commutes with group homomorphisms. -/
theorem map_polygonConfig {H : Type*} [Group H] (φ : G →* H) (a : Fin n × Bool → G) :
    ∀ e, φ (polygonConfig L a e) = polygonConfig L (fun s ↦ φ (a s)) e
  | .inl ((_, _), false) => map_letter φ a _
  | .inl ((_, _), true) => map_one φ
  | .inr (.inl _) => rfl
  | .inr (.inr _) => map_prefixProd φ a _

/-! ### Flat configurations trivial on the tree -/

section Unique

variable {g : (Fin L × (ZMod (2 * n) × Bool)) × Bool ⊕ (Fin n × Bool ⊕ ZMod (2 * n)) → G}
  (htree : ∀ e ∈ (squareSurfaceTree n L).links, g e = 1)
  (hflat : ∀ i, (squareSurfacePlaquettes n L i).2.holonomy g = 1)
include htree hflat

/-- In a flat configuration trivial on the tree, every step on every ring is the side of the
polygon at its position: by the squares, inductively from the outside. -/
theorem holonomy_ringStep_of_flat (r : ℕ) (p : ZMod (2 * n) × Bool) :
    (ringStep (L := L) r p).holonomy g = letter (fun s ↦ g (.inr (.inl s))) (index p) := by
  by_cases h : r < L
  · have hs := hflat (.inl (⟨r, h⟩, p))
    rw [squareSurfacePlaquettes, holonomy_squarePath, htree _ rfl, htree _ rfl, one_mul,
      inv_one, mul_one, mul_inv_eq_one] at hs
    rw [← hs]
    exact holonomy_ringStep_of_flat (r + 1) p
  · exact holonomy_ringStep_of_le g (Nat.not_lt.1 h) p
termination_by L - r

/-- In a flat configuration trivial on the tree, the spoke `m` carries the product of the first
`2m` sides of the polygon: by the central squares, inductively. -/
theorem spoke_of_flat (m : ℕ) (hm : m ≤ 2 * n) :
    g (.inr (.inr (m : ZMod (2 * n)))) = prefixProd (fun s ↦ g (.inr (.inl s))) (2 * m) := by
  induction m with
  | zero => simpa using htree (.inr (.inr 0)) rfl
  | succ m ih =>
    have hc := hflat (.inr (m : ZMod (2 * n)))
    rw [squareSurfacePlaquettes, holonomy_centerPath, holonomy_ringStep_of_flat htree hflat,
      holonomy_ringStep_of_flat htree hflat, mul_inv_eq_one, ih (by omega)] at hc
    have hv : (m : ZMod (2 * n)).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.cast_succ, ← hc, index_false, index_true, hv, mul_add, mul_one,
      show 2 * m + 2 = 2 * m + 1 + 1 by omega, prefixProd_succ, prefixProd_succ]

/-- **The values on the sides of a flat configuration trivial on the tree satisfy the relator**
`∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`: the spoke `2n` is the spoke `0`. -/
theorem relator_eq_one :
    (List.ofFn fun i ↦ ⁅g (.inr (.inl (i, false))), g (.inr (.inl (i, true)))⁆).prod = 1 := by
  have h := spoke_of_flat htree hflat (2 * n) le_rfl
  rw [ZMod.natCast_self, htree _ rfl, ← mul_assoc, show 2 * 2 = 4 by rfl,
    prefixProd_four_mul] at h
  exact h.symm

/-- **A flat configuration trivial on the tree is the configuration of its values on the sides of
the polygon.** -/
theorem eq_polygonConfig : g = polygonConfig L fun s ↦ g (.inr (.inl s)) := by
  funext e
  rcases e with ⟨⟨r, p⟩, _ | _⟩ | s | k
  · rw [← holonomy_ringStep_of_lt g r.isLt p, holonomy_ringStep_of_flat htree hflat]
    rfl
  · exact htree _ rfl
  · rfl
  · rw [← ZMod.natCast_zmod_val k]
    rw [spoke_of_flat htree hflat _ (ZMod.val_lt k).le]
    simp only [polygonConfig, ZMod.natCast_zmod_val]

end Unique

end SquareSurface

end LGT
