/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicCells
import LGTLean.Net.ReflectedCells

/-!
# Reflections of the lattice `(ℤ/2ℓ)^d` in lattice hyperplanes

The reflection in the direction `μ` at the place `c` takes the coordinate `z_μ` of a vertex to
`2 (c + 1) - z_μ`. A link in the direction `μ` is reversed: its first vertex goes to the coordinate
`2 c + 1 - z_μ`, and its value is inverted. So the cube `b` goes to the cube with
`2 c + 1 - b_μ`, and a cube on one side of the two hyperplanes to one on the other side. The links
and vertices in the hyperplanes are fixed.

`LGT.Hypercubic.system`: with these reflections the cubes, with their links and vertices as
variables and with flat plaquettes and aligned links as constraints, are a system of cells in the
sense of `LGT.ReflectedCells.System`, for rates and weights that depend on the type of the variable
or constraint only. In `LGT.Hypercubic.rateSystem` the rates may depend on the old and the new value
(`LGT.Hypercubic.IsCubeRate`), for instance by a kernel for the links
(`LGT.Hypercubic.isCubeRate_kernel`).
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.Hypercubic

open ReflectedCells HistoryCells

variable {d ℓ : ℕ} [NeZero ℓ]

instance fact_one_lt (ℓ : ℕ) [NeZero ℓ] : Fact (1 < 2 * ℓ) := ⟨by have := NeZero.pos ℓ; omega⟩

/-! ### The maps -/

section Maps

variable {L : ℕ} (μ : Fin d) (c : ZMod L)

/-- The reflection of the coordinate `μ`; `s` is the sum of a coordinate and its image. -/
def flip (s : ZMod L) (z : Fin d → ZMod L) : Fin d → ZMod L := update z μ (s - z μ)

/-- The reflection of a vertex. -/
def flipVertex (z : Fin d → ZMod L) : Fin d → ZMod L := flip μ (2 * (c + 1)) z

/-- The reflection of a link. -/
def flipLink (e : Link L d) : Link L d :=
  (flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1, e.2)

/-- The reflection of a plaquette. -/
def flipSquare (p : Square L d) : Square L d :=
  (flip μ (if p.2.val.1 = μ ∨ p.2.val.2 = μ then 2 * c + 1 else 2 * (c + 1)) p.1, p.2)

/-- The reflection of the links and vertices. -/
def flipVar : Link L d ⊕ (Fin d → ZMod L) → Link L d ⊕ (Fin d → ZMod L) :=
  Sum.map (flipLink μ c) (flipVertex μ c)

/-- The reflection of the values: a link that is reversed has the reversed value, in a group the
inverse one. -/
def flipValue {G : Type*} [SquareValues G] : Link L d ⊕ (Fin d → ZMod L) → G → G :=
  Sum.elim (fun e a ↦ if e.2 = μ then SquareValues.rev a else a) fun _ a ↦ a

/-- The reflection of the constraints. -/
def flipCon : Square L d ⊕ Link L d → Square L d ⊕ Link L d :=
  Sum.map (flipSquare μ c) (flipLink μ c)

theorem flip_flip (s : ZMod L) (z : Fin d → ZMod L) : flip μ s (flip μ s z) = z := by
  simp [flip]

theorem flip_self (s : ZMod L) (z : Fin d → ZMod L) : flip μ s z μ = s - z μ := update_self _ _ _

theorem flip_of_ne (s : ZMod L) (z : Fin d → ZMod L) {i : Fin d} (h : i ≠ μ) :
    flip μ s z i = z i := update_of_ne h _ _

theorem flip_add_unit_self (s : ZMod L) (z : Fin d → ZMod L) :
    flip μ s (z + unit L μ) + unit L μ = flip μ s z := funext fun i ↦ by
  by_cases h : i = μ
  · subst h; simp [flip]; ring
  · simp [flip, h, unit_of_ne h]

theorem flip_add_one (s : ZMod L) (z : Fin d → ZMod L) :
    flip μ (s + 1) z = flip μ s z + unit L μ := funext fun i ↦ by
  by_cases h : i = μ
  · subst h; simp [flip]; ring
  · simp [flip, h, unit_of_ne h]

theorem flip_add_unit_of_ne (s : ZMod L) (z : Fin d → ZMod L) {ν : Fin d} (h : ν ≠ μ) :
    flip μ s (z + unit L ν) = flip μ s z + unit L ν := funext fun i ↦ by
  by_cases h1 : i = μ
  · subst h1; simp [flip, unit_of_ne h.symm]
  · simp [flip, h1]

theorem flipVertex_eq (z : Fin d → ZMod L) :
    flipVertex μ c z = flip μ (2 * c + 1) z + unit L μ := by
  rw [← flip_add_one, flipVertex]
  congr 1
  ring

theorem flipLink_flipLink (e : Link L d) : flipLink μ c (flipLink μ c e) = e :=
  Prod.ext (flip_flip μ _ _) rfl

theorem flipSquare_flipSquare (p : Square L d) : flipSquare μ c (flipSquare μ c p) = p :=
  Prod.ext (flip_flip μ _ _) rfl

end Maps

/-! ### Cubes -/

variable {μ : Fin d} {c : ZMod (2 * ℓ)} {b : Fin d → ZMod (2 * ℓ)}

/-- The reflection of a cube. -/
def flipCube (μ : Fin d) (c : ZMod (2 * ℓ)) (b : Fin d → ZMod (2 * ℓ)) : Fin d → ZMod (2 * ℓ) :=
  reflectAt (ℓ := fun _ ↦ ℓ) μ c b

omit [NeZero ℓ] in
theorem flipCube_self : flipCube μ c b μ = 2 * c + 1 - b μ := update_self _ _ _

omit [NeZero ℓ] in
theorem flipCube_of_ne {i : Fin d} (h : i ≠ μ) : flipCube μ c b i = b i := update_of_ne h _ _

omit [NeZero ℓ] in
theorem near_flip {x y : ZMod (2 * ℓ)} (h : Near x y) :
    Near (2 * c + 1 - x) (2 * (c + 1) - y) := by
  rcases h with rfl | rfl
  · exact .inr (by ring)
  · exact .inl (by ring)

omit [NeZero ℓ] in
theorem vertexIn_flip {z : Fin d → ZMod (2 * ℓ)} (h : VertexIn b z) :
    VertexIn (flipCube μ c b) (flipVertex μ c z) := fun i ↦ by
  by_cases hi : i = μ
  · subst hi
    rw [flipCube_self, flipVertex, flip_self]
    exact near_flip (h i)
  · rw [flipCube_of_ne hi, flipVertex, flip_of_ne _ _ _ hi]
    exact h i

omit [NeZero ℓ] in
theorem linkIn_flip {e : Link (2 * ℓ) d} (h : LinkIn b e) :
    LinkIn (flipCube μ c b) (flipLink μ c e) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · change flip μ _ e.1 e.2 = flipCube μ c b e.2
    by_cases h1 : e.2 = μ
    · have h2 := h.1
      rw [h1] at h2
      rw [if_pos h1, h1, flip_self, flipCube_self, h2]
    · rw [flip_of_ne _ _ _ h1, flipCube_of_ne h1, h.1]
  · have hi : i ≠ e.2 := hi
    change Near (flipCube μ c b i)
      (flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 i)
    by_cases h1 : i = μ
    · subst h1
      rw [if_neg (c := e.2 = i) (Ne.symm hi), flip_self, flipCube_self]
      exact near_flip (h.2 i hi)
    · rw [flip_of_ne _ _ _ h1, flipCube_of_ne h1]
      exact h.2 i hi

omit [NeZero ℓ] in
theorem squareIn_flip {p : Square (2 * ℓ) d} (h : SquareIn b p) :
    SquareIn (flipCube μ c b) (flipSquare μ c p) := by
  have key : ∀ ν, (ν = p.2.val.1 ∨ ν = p.2.val.2) → p.1 ν = b ν →
      flip μ (if p.2.val.1 = μ ∨ p.2.val.2 = μ then 2 * c + 1 else 2 * (c + 1)) p.1 ν =
        flipCube μ c b ν := fun ν hν h1 ↦ by
    by_cases h2 : ν = μ
    · subst h2
      rw [if_pos (hν.imp Eq.symm Eq.symm), flip_self, flipCube_self, h1]
    · rw [flip_of_ne _ _ _ h2, flipCube_of_ne h2, h1]
  refine ⟨key _ (.inl rfl) h.1, key _ (.inr rfl) h.2.1, fun i h1 h2 ↦ ?_⟩
  have h1 : i ≠ p.2.val.1 := h1
  have h2 : i ≠ p.2.val.2 := h2
  change Near (flipCube μ c b i) (flip μ _ p.1 i)
  by_cases h3 : i = μ
  · subst h3
    rw [if_neg fun h4 ↦ h4.elim h1.symm h2.symm, flip_self, flipCube_self]
    exact near_flip (h.2.2 i h1 h2)
  · rw [flip_of_ne _ _ _ h3, flipCube_of_ne h3]
    exact h.2.2 i h1 h2

/-- A variable on both sides of the hyperplanes is fixed. -/
theorem flip_eq_self {b' : Fin d → ZMod (2 * ℓ)} {z : Fin d → ZMod (2 * ℓ)}
    (h : Near (b μ) (z μ)) (h' : Near (b' μ) (z μ)) (hb : IsRight c (b μ))
    (hb' : ¬ IsRight c (b' μ)) : flip μ (2 * (c + 1)) z = z := by
  have h1 : ¬ (IsRight c (z μ) ↔ IsRight c (z μ - 1)) := by
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [← h, h'] at hb
      exact absurd hb hb'
    · rw [h'] at h ⊢
      rw [add_sub_cancel_right]
      rw [← h] at hb
      exact fun h2 ↦ hb' (h2.1 hb)
    · rw [h] at h' ⊢
      rw [add_sub_cancel_right]
      rw [← h'] at hb'
      exact fun h2 ↦ hb' (h2.2 hb)
    · have h2 : b μ = b' μ := add_right_cancel (h.symm.trans h')
      rw [h2] at hb
      exact absurd hb hb'
  rw [flip, two_mul_eq_of_straddle h1, update_eq_self]

/-! ### Constraints -/

/-- The links of a reflected plaquette, if neither direction is `μ`. -/
theorem flipLink_link_of_ne {p : Square (2 * ℓ) d} (h1 : p.2.val.1 ≠ μ) (h2 : p.2.val.2 ≠ μ)
    (i : Fin 4) : flipLink μ c ((squares (2 * ℓ) d).link p i) =
      (squares (2 * ℓ) d).link (flipSquare μ c p) i := by
  have h3 : ¬ (p.2.val.1 = μ ∨ p.2.val.2 = μ) := fun h ↦ h.elim h1 h2
  fin_cases i <;> simp [squares, flipLink, flipSquare, h1, h2, flip_add_unit_of_ne]

/-- The links of a reflected plaquette, if its first direction is `μ`. -/
theorem flipLink_link_first {p : Square (2 * ℓ) d} (h1 : p.2.val.1 = μ) (i : Fin 4) :
    flipLink μ c ((squares (2 * ℓ) d).link p i) =
      (squares (2 * ℓ) d).link (flipSquare μ c p) (![0, 3, 2, 1] i) := by
  have h2 : p.2.val.2 ≠ μ := fun h ↦ p.2.property.ne (h1.trans h.symm)
  have h3 : (2 * (c + 1) : ZMod (2 * ℓ)) = 2 * c + 1 + 1 := by ring
  fin_cases i <;>
    simp [squares, flipLink, flipSquare, h1, h2, h3, flip_add_unit_of_ne, flip_add_one,
      flip_add_unit_self]

/-- The links of a reflected plaquette, if its second direction is `μ`. -/
theorem flipLink_link_second {p : Square (2 * ℓ) d} (h2 : p.2.val.2 = μ) (i : Fin 4) :
    flipLink μ c ((squares (2 * ℓ) d).link p i) =
      (squares (2 * ℓ) d).link (flipSquare μ c p) (![2, 1, 0, 3] i) := by
  have h1 : p.2.val.1 ≠ μ := fun h ↦ p.2.property.ne (h.trans h2.symm)
  have h3 : (2 * (c + 1) : ZMod (2 * ℓ)) = 2 * c + 1 + 1 := by ring
  fin_cases i <;>
    simp [squares, flipLink, flipSquare, h1, h2, h3, flip_add_unit_of_ne, flip_add_one,
      flip_add_unit_self]

theorem exists_flipLink_link (p : Square (2 * ℓ) d) (i : Fin 4) :
    ∃ j, (squares (2 * ℓ) d).link (flipSquare μ c p) j =
      flipLink μ c ((squares (2 * ℓ) d).link p i) := by
  by_cases h1 : p.2.val.1 = μ
  · exact ⟨_, (flipLink_link_first h1 i).symm⟩
  by_cases h2 : p.2.val.2 = μ
  · exact ⟨_, (flipLink_link_second h2 i).symm⟩
  · exact ⟨i, (flipLink_link_of_ne h1 h2 i).symm⟩

/-- The ends of a reflected link. -/
theorem flipLink_ends (e : Link (2 * ℓ) d) :
    (e.2 = μ ∧ (squares (2 * ℓ) d).src (flipLink μ c e) =
        flipVertex μ c ((squares (2 * ℓ) d).dst e) ∧
      (squares (2 * ℓ) d).dst (flipLink μ c e) = flipVertex μ c ((squares (2 * ℓ) d).src e)) ∨
    (e.2 ≠ μ ∧ (squares (2 * ℓ) d).src (flipLink μ c e) =
        flipVertex μ c ((squares (2 * ℓ) d).src e) ∧
      (squares (2 * ℓ) d).dst (flipLink μ c e) =
        flipVertex μ c ((squares (2 * ℓ) d).dst e)) := by
  by_cases h : e.2 = μ
  · refine .inl ⟨h, ?_, ?_⟩
    · change flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 =
        flipVertex μ c (e.1 + unit (2 * ℓ) e.2)
      rw [if_pos h, h, flipVertex_eq, flip_add_unit_self]
    · change flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 + unit (2 * ℓ) e.2 =
        flipVertex μ c e.1
      rw [if_pos h, h, flipVertex_eq]
  · refine .inr ⟨h, ?_, ?_⟩
    · change flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 = flipVertex μ c e.1
      rw [if_neg h, flipVertex]
    · change flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 + unit (2 * ℓ) e.2 =
        flipVertex μ c (e.1 + unit (2 * ℓ) e.2)
      rw [if_neg h, flipVertex, flip_add_unit_of_ne _ _ _ h]

variable {G : Type*} [SquareValues G]

/-- The configuration after the reflection, at a reflected link. -/
theorem act_flipLink (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) (e : Link (2 * ℓ) d) :
    act (flipVar μ c) (flipValue μ) U (.inl (flipLink μ c e)) =
      if e.2 = μ then SquareValues.rev (U (.inl e)) else U (.inl e) := by
  change (if (flipLink μ c e).2 = μ then
    SquareValues.rev (U (.inl (flipLink μ c (flipLink μ c e))))
      else U (.inl (flipLink μ c (flipLink μ c e)))) = _
  rw [flipLink_flipLink]
  rfl

theorem act_flipVertex (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G)
    (z : Fin d → ZMod (2 * ℓ)) :
    act (flipVar μ c) (flipValue μ) U (.inr (flipVertex μ c z)) = U (.inr z) := by
  change U (.inr (flipVertex μ c (flipVertex μ c z))) = _
  rw [flipVertex, flipVertex, flip_flip]

/-- **A reflected plaquette is flat if the plaquette is.** -/
theorem flat_flip (p : Square (2 * ℓ) d) (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    (squares (2 * ℓ) d).Flat (flipSquare μ c p) (act (flipVar μ c) (flipValue μ) U) ↔
      (squares (2 * ℓ) d).Flat p U := by
  have hd : ((squares (2 * ℓ) d).link p 0).2 = p.2.val.1 ∧
      ((squares (2 * ℓ) d).link p 1).2 = p.2.val.2 ∧
      ((squares (2 * ℓ) d).link p 2).2 = p.2.val.1 ∧
      ((squares (2 * ℓ) d).link p 3).2 = p.2.val.2 := ⟨rfl, rfl, rfl, rfl⟩
  have hne := p.2.property.ne
  have key := fun i ↦ act_flipLink (μ := μ) (c := c) U ((squares (2 * ℓ) d).link p i)
  by_cases h1 : p.2.val.1 = μ
  · have h2 : p.2.val.2 ≠ μ := fun h ↦ hne (h1.trans h.symm)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    rw [flipLink_link_first h1] at k0 k1 k2 k3
    simp only [hd, h1, h2, ite_true, ite_false] at k0 k1 k2 k3
    change SquareValues.flat _ _ _ _ ↔ SquareValues.flat _ _ _ _
    erw [k0, k3, k2, k1]
    exact SquareValues.flat_first _ _ _ _
  by_cases h2 : p.2.val.2 = μ
  · have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    rw [flipLink_link_second h2] at k0 k1 k2 k3
    simp only [hd, h1, h2, ite_true, ite_false] at k0 k1 k2 k3
    change SquareValues.flat _ _ _ _ ↔ SquareValues.flat _ _ _ _
    erw [k2, k1, k0, k3]
    exact SquareValues.flat_second _ _ _ _
  · have k : ∀ i, act (flipVar μ c) (flipValue μ) U
        (.inl ((squares (2 * ℓ) d).link (flipSquare μ c p) i)) =
          U (.inl ((squares (2 * ℓ) d).link p i)) := fun i ↦ by
      rw [← flipLink_link_of_ne h1 h2, key, if_neg]
      fin_cases i
      exacts [h1, h2, h1, h2]
    rw [Squares.Flat, Squares.Flat, k, k, k, k]

/-- **A reflected link is aligned if the link is.** -/
theorem aligned_flip (e : Link (2 * ℓ) d) (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    (squares (2 * ℓ) d).Aligned (flipLink μ c e) (act (flipVar μ c) (flipValue μ) U) ↔
      (squares (2 * ℓ) d).Aligned e U := by
  rw [Squares.Aligned, Squares.Aligned, act_flipLink]
  rcases flipLink_ends (μ := μ) (c := c) e with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · rw [if_pos h, h1, h2, act_flipVertex, act_flipVertex, SquareValues.aligned_rev]
  · rw [if_neg h, h1, h2, act_flipVertex, act_flipVertex]

/-! ### The system -/

section System

variable {hd : 2 ≤ d}

theorem inl_mem_con {p : Square (2 * ℓ) d} :
    (.inl p : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) ∈ (cubes (2 * ℓ) hd).con b ↔ SquareIn b p := by
  classical
  simp [Squares.Cells.con, cubes, Squares.squareCon]

theorem inr_mem_con {e : Link (2 * ℓ) d} :
    (.inr e : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) ∈ (cubes (2 * ℓ) hd).con b ↔ LinkIn b e := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, h1⟩ := mem_biUnion.1 h
    have h1 : ∃ i, (squares (2 * ℓ) d).link p i = e := by simpa [Squares.squareCon] using h1
    obtain ⟨i, rfl⟩ := h1
    exact linkIn_link (mem_filter.1 hp).2 i
  · intro h
    obtain ⟨p, hp, i, rfl⟩ := exists_squareIn hd h
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, by simp [Squares.squareCon]⟩

theorem flipVar_flipVar (x : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) :
    flipVar μ c (flipVar μ c x) = x := by
  rcases x with e | z
  · exact congrArg Sum.inl (flipLink_flipLink μ c e)
  · exact congrArg Sum.inr (flip_flip μ _ z)

theorem flipCube_flipCube (b : Fin d → ZMod (2 * ℓ)) : flipCube μ c (flipCube μ c b) = b := by
  simp [flipCube, reflectAt, reflect_reflect]

theorem flipVar_mem {x : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))}
    (h : x ∈ (cubes (2 * ℓ) hd).var b) :
    flipVar μ c x ∈ (cubes (2 * ℓ) hd).var (flipCube μ c b) := by
  rcases x with e | z
  · exact inl_mem_var.2 (linkIn_flip (inl_mem_var.1 h))
  · exact inr_mem_var.2 (vertexIn_flip (inr_mem_var.1 h))

theorem image_flipVar (x : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)))
    (O : Finset (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)))) :
    x ∈ O.image (flipVar μ c) ↔ flipVar μ c x ∈ O := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_image.2 ⟨_, h, flipVar_flipVar x⟩⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 h
  rwa [flipVar_flipVar]

/-- The variables of the reflected cube. -/
theorem image_var (b : Fin d → ZMod (2 * ℓ)) : ((cubes (2 * ℓ) hd).var b).image (flipVar μ c) =
    (cubes (2 * ℓ) hd).var (flipCube μ c b) := by
  ext x
  rw [image_flipVar]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := flipVar_mem (μ := μ) (c := c) h
    rwa [flipVar_flipVar] at this
  · have := flipVar_mem (μ := μ) (c := c) h
    rwa [flipCube_flipCube] at this

variable (G) in
/-- **The reflection of the cubes** in the direction `μ` at the place `c`. -/
def reflection (hd : 2 ≤ d) (μ : Fin d) (c : ZMod (2 * ℓ)) :
    Reflection (X := G) (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat (cubes (2 * ℓ) hd).var
      (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds where
  move := flipVar μ c
  value := flipValue μ
  cons := flipCon μ c
  cell := flipCube μ c
  move_move := flipVar_flipVar
  cons_cons k := by
    rcases k with p | e
    · exact congrArg Sum.inl (flipSquare_flipSquare μ c p)
    · exact congrArg Sum.inr (flipLink_flipLink μ c e)
  cell_cell := flipCube_flipCube
  value_value x a := by
    rcases x with e | z
    · change (if e.2 = μ then SquareValues.rev (if e.2 = μ then SquareValues.rev a else a)
        else if e.2 = μ then SquareValues.rev a else a) = a
      split_ifs
      exacts [SquareValues.rev_rev a, rfl]
    · rfl
  var_mem _ _ h := flipVar_mem h
  con_mem _ k h := by
    rcases k with p | e
    · exact inl_mem_con.2 (squareIn_flip (inl_mem_con.1 h))
    · exact inr_mem_con.2 (linkIn_flip (inr_mem_con.1 h))
  bd_mem k x h := by
    rcases k with p | e
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      obtain ⟨j, hj⟩ := exists_flipLink_link (μ := μ) (c := c) p i
      exact mem_image.2 ⟨j, mem_univ _, congrArg Sum.inl hj⟩
    · simp only [Squares.bd, mem_insert, mem_singleton] at h
      change _ ∈ ({.inl (flipLink μ c e), .inr ((squares (2 * ℓ) d).src (flipLink μ c e)),
        .inr ((squares (2 * ℓ) d).dst (flipLink μ c e))} :
          Finset (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))))
      rcases flipLink_ends (μ := μ) (c := c) e with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
        rw [h1, h2] <;> rcases h with rfl | rfl | rfl <;> simp [flipVar]
  flat_act k U := by
    rcases k with p | e
    exacts [flat_flip p U, aligned_flip e U]
  kinds_image b O h := by
    rcases h with rfl | rfl | rfl
    · exact .inl (image_empty _)
    · refine .inr (.inl (ext fun x ↦ ?_))
      rw [image_flipVar, mem_filter, mem_filter, ← image_var b, image_flipVar]
      refine and_congr_right fun _ ↦ ?_
      rcases x with e | z <;> simp [flipVar]
    · exact .inr (.inr (image_var b))

/-- The values of a function of the type of a variable or a constraint. -/
def byType {α β : Type*} (s t : ℝ) : α ⊕ β → ℝ := Sum.elim (fun _ ↦ s) fun _ ↦ t

/-- **Rates for the old and the new value** that are the same for all links and for all vertices,
and do not change if the values are exchanged, or if the links are reversed. -/
structure IsCubeRate (s : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G → G → ℝ) : Prop where
  nonneg : ∀ u a b, 0 ≤ s u a b
  symm : ∀ u a b, s u a b = s u b a
  link : ∀ e e' a b, s (.inl e) a b = s (.inl e') a b
  vertex : ∀ v v' a b, s (.inr v) a b = s (.inr v') a b
  rev : ∀ e a b, s (.inl e) (SquareValues.rev a) (SquareValues.rev b) = s (.inl e) a b

/-- The uniform choice of the new values. -/
theorem isCubeRate_byType {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsCubeRate (G := G) (ℓ := ℓ) (d := d) fun u _ _ ↦ byType x y u :=
  ⟨fun u _ _ ↦ by rcases u with e | z <;> assumption, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The matrices for the new values: `K` for a link, and a uniform choice for a vertex. -/
def linkKernel {α β X : Type*} (K : X → X → ℝ) : α ⊕ β → X → X → ℝ :=
  Sum.elim (fun _ ↦ K) fun _ _ _ ↦ 1

/-- A kernel for the new values of the links. -/
theorem isCubeRate_kernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {K : G → G → ℝ}
    (h0 : ∀ a b, 0 ≤ K a b) (h1 : ∀ a b, K a b = K b a)
    (h2 : ∀ a b, K (SquareValues.rev a) (SquareValues.rev b) = K a b) :
    IsCubeRate (G := G) (ℓ := ℓ) (d := d) fun u a b ↦ byType x y u * linkKernel K u a b := by
  refine ⟨fun u a b ↦ ?_, fun u a b ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun e a b ↦ ?_⟩
  · rcases u with e | z
    exacts [mul_nonneg hx (h0 a b), mul_nonneg hy zero_le_one]
  · rcases u with e | z
    exacts [congrArg (x * ·) (h1 a b), rfl]
  · exact congrArg (x * ·) (h2 a b)

/-- **The cubes of `(ℤ/2ℓ)^d` with their reflections**, for rates `s` that depend on the old and the
new value, and the weights `β` of a flat plaquette and `η` of an aligned link. -/
def rateSystem (hd : 2 ≤ d) {s : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G → G → ℝ}
    (hs : IsCubeRate s) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    System (X := G) (Fin d) ℓ (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
      (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds s
        (byType β η) where
  refl := reflection G hd
  cell_eq _ _ _ := rfl
  plane μ c b b' u h h' hb hb' := by
    rcases u with e | z
    · have h1 := inl_mem_var.1 h
      have h2 := inl_mem_var.1 h'
      have h3 : e.2 ≠ μ := fun h3 ↦ by
        have h4 := h1.1.symm.trans h2.1
        rw [h3] at h4
        rw [h4] at hb
        exact hb' hb
      have h4 := flip_eq_self (h1.2 μ h3.symm) (h2.2 μ h3.symm) hb hb'
      refine ⟨congrArg Sum.inl (Prod.ext ?_ rfl), fun a ↦ ?_⟩
      · change flip μ (if e.2 = μ then 2 * c + 1 else 2 * (c + 1)) e.1 = e.1
        rw [if_neg h3, h4]
      · change (if e.2 = μ then SquareValues.rev a else a) = a
        rw [if_neg h3]
    · exact ⟨congrArg Sum.inr (flip_eq_self (inr_mem_var.1 h μ) (inr_mem_var.1 h' μ) hb hb'),
        fun _ ↦ rfl⟩
  rate_move μ c u a b := by
    rcases u with e | z
    · change s (.inl (flipLink μ c e))
        (if (flipLink μ c e).2 = μ then SquareValues.rev a else a)
          (if (flipLink μ c e).2 = μ then SquareValues.rev b else b) = _
      split_ifs
      · rw [hs.rev]
        exact hs.link _ _ a b
      · exact hs.link _ _ a b
    · exact hs.vertex _ _ a b
  rate_symm := hs.symm
  weight_cons _ _ k := by rcases k with p | e <;> rfl
  rate_nonneg := hs.nonneg
  weight_nonneg k := by rcases k with p | e <;> assumption
  bd_subset := (cubes (2 * ℓ) hd).bd_subset
  flat_congr := (squares (2 * ℓ) d).sat_congr
  exists_var u := by
    rcases u with e | z
    · exact ⟨e.1, inl_mem_var.2 ⟨rfl, fun _ _ ↦ near_self _⟩⟩
    · exact ⟨z, inr_mem_var.2 fun _ ↦ near_self _⟩
  exists_con k := by
    rcases k with p | e
    · exact ⟨p.1, inl_mem_con.2 ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩⟩
    · exact ⟨e.1, inr_mem_con.2 ⟨rfl, fun _ _ ↦ near_self _⟩⟩

variable (G) in
/-- **The cubes of `(ℤ/2ℓ)^d` with their reflections**, for the rates `x` of a link and `y` of a
vertex. -/
def system (ℓ : ℕ) [NeZero ℓ] (hd : 2 ≤ d) {x y β η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β)
    (hη : 0 ≤ η) : System (X := G) (Fin d) ℓ (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
      (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds
        (fun u _ _ ↦ byType x y u) (byType β η) :=
  rateSystem hd (isCubeRate_byType hx hy) hβ hη

end System

end LGT.Hypercubic

end
