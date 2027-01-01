/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.ShortSinglets
import LGTLean.Models.QuantumLink.Triangle
import LGTLean.Net.DeterminantState

/-!
# Sublattice scars with `O_kin = ±2` exist on every torus with `Lx, Ly ≥ 4`

Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, find numerically sublattice scars with
`O_kin = ±2`, and scars with `O_kin = 0` and unequal numbers of clockwise and counterclockwise
plaquettes, on the lattices `4 × 4`, `6 × 4`, `8 × 4` and `6 × 6`
(`table:scarOkin2`, `table:scarOkin0`). This file constructs one on every torus with even dimensions
at least four.

The inactive plaquettes in the even rows are the vertices, and those in the odd rows the faces, of
a square lattice `H` on the torus whose edges are the active plaquettes. Let `∂` be the incidence
matrix of vertices and edges of `H` and `∂*` that of faces and edges; `∂ ∂*ᵀ = 0`. The scar is
```
Φ(σ) = det ( ∂ diag(s(σ)) ∂*ᵀ ) ,   s_a(σ) = 1 for a counterclockwise, -1 for a clockwise ,
```
with one row and one column left out. If all edges at a vertex, or all edges of a face, have the
same sign, a row or a column vanishes. The determinant is homogeneous of degree `Lx Ly / 4 - 1` and
linear in every sign, which gives the eigenvalue. It does not vanish identically because `H` has a
spanning tree whose edges are also a spanning tree of the dual lattice.

## Main definitions

* `LGT.QuantumLink.vertexRow`, `LGT.QuantumLink.faceRow` — the incidence matrices.
* `LGT.QuantumLink.tripletState` — the state `Φ`.

## Main results

* `LGT.QuantumLink.tripletState_mem_spinScars`, `LGT.QuantumLink.tripletState_ne_zero`.
* `LGT.QuantumLink.nearEqualScars_ne_bot`, `LGT.QuantumLink.unequalScars_ne_bot` — all three
  corners of the triangle relation are nonzero.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

variable {M N : ℕ}

/-! ### The square lattice of the inactive plaquettes -/

/-- The first column with vertices of `H`. -/
def firstColumn (M : ℕ) (c : ZMod 2) : ZMod M :=
  if c = 0 then 1 else 0

/-- **The vertices of the lattice `H`**: the inactive plaquettes in the even rows. -/
def vertexAt (c : ZMod 2) (p : Strip M × Strip N) : ZMod M × ZMod N :=
  (firstColumn M c + p.1.val, p.2.val)

/-- The indicator function of an equality. -/
def delta (r r' : ZMod M × ZMod N) : ℂ :=
  if r = r' then 1 else 0

/-- **The incidence matrix of the vertices and the edges of `H`**, a row for the inactive plaquette
`r`. -/
def vertexRow (r s : ZMod M × ZMod N) : ℂ :=
  delta s (r.1 + 1, r.2) - delta s (r.1 - 1, r.2) + delta s (r.1, r.2 + 1) - delta s (r.1, r.2 - 1)

/-- **The incidence matrix of the faces and the edges of `H`**, a row for the inactive plaquette
`r`. -/
def faceRow (r s : ZMod M × ZMod N) : ℂ :=
  delta s (r.1 + 1, r.2) - delta s (r.1 - 1, r.2) - delta s (r.1, r.2 + 1) + delta s (r.1, r.2 - 1)

section Even

variable [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)] {c : ZMod 2}

omit hN in
theorem cast_firstColumn (c : ZMod 2) : (ZMod.cast (firstColumn M c) : ZMod 2) = c + 1 := by
  rw [firstColumn]
  split_ifs with h
  · rw [h, ZMod.cast_one hM.out, zero_add]
  · rw [ZMod.cast_zero]
    revert h c
    decide

omit hN in
theorem cast_add' (x y : ZMod M) : (ZMod.cast (x + y) : ZMod 2) = ZMod.cast x + ZMod.cast y :=
  ZMod.cast_add hM.out x y

omit hN in
theorem cast_sub' (x y : ZMod M) : (ZMod.cast (x - y) : ZMod 2) = ZMod.cast x - ZMod.cast y :=
  ZMod.cast_sub hM.out x y

omit hN in
/-- The vertices of `H` are the inactive plaquettes in the even rows. -/
theorem exists_vertexAt_eq_iff (r : ZMod M × ZMod N) :
    (∃ p, vertexAt c p = r) ↔ checkerboard r = c + 1 ∧ (ZMod.cast r.2 : ZMod 2) = 0 := by
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    refine ⟨?_, hy⟩
    simp only [checkerboard, vertexAt, cast_add', cast_firstColumn, hx, hy, add_zero]
  · obtain ⟨x, y⟩ := r
    rintro ⟨h1, h2⟩
    simp only [checkerboard] at h1 h2
    refine ⟨(⟨x - firstColumn M c, ?_⟩, ⟨y, h2⟩), ?_⟩
    · rw [cast_sub', cast_firstColumn]
      rw [h2, add_zero] at h1
      rw [h1, sub_self]
    · simp [vertexAt]

omit hM hN in
theorem vertexAt_injective :
    Function.Injective (vertexAt c : Strip M × Strip N → ZMod M × ZMod N) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
  simpa [vertexAt] using h

omit hM hN in
/-- **The rows are orthogonal**: every vertex of a face is on two edges of the face, which enter
with opposite signs. -/
theorem vertexRow_faceRow {r f : ZMod M × ZMod N} (hr : checkerboard r = c + 1) (hf : checkerboard f
    = c + 1)
    (hr0 : (ZMod.cast r.2 : ZMod 2) = 0) (hf0 : (ZMod.cast f.2 : ZMod 2) = 1) :
    faceRow f (r.1 + 1, r.2) - faceRow f (r.1 - 1, r.2) + faceRow f (r.1, r.2 + 1) -
      faceRow f (r.1, r.2 - 1) = 0 := by
  obtain ⟨x, y⟩ := r
  obtain ⟨u, v⟩ := f
  have h1 : y ≠ v := by
    rintro rfl
    simp_all
  have h2 : x ≠ u := by
    rintro rfl
    simp only [checkerboard] at hr hf hr0 hf0
    rw [hr0] at hr
    rw [hf0] at hf
    rw [← hf] at hr
    simp at hr
  have e1 : (x + 1, y) = (u, v + 1) ↔ (x, y - 1) = (u - 1, v) := by
    simp only [Prod.mk.injEq, eq_sub_iff_add_eq, sub_eq_iff_eq_add]
  have e2 : (x + 1, y) = (u, v - 1) ↔ (x, y + 1) = (u - 1, v) := by
    simp only [Prod.mk.injEq, eq_sub_iff_add_eq]
  have e3 : (x - 1, y) = (u, v + 1) ↔ (x, y - 1) = (u + 1, v) := by
    simp only [Prod.mk.injEq, sub_eq_iff_eq_add]
  have e4 : (x - 1, y) = (u, v - 1) ↔ (x, y + 1) = (u + 1, v) := by
    simp only [Prod.mk.injEq, sub_eq_iff_eq_add, eq_sub_iff_add_eq]
  simp only [faceRow, delta, e1, e2, e3, e4]
  simp [h1, h2]
  ring

variable [NeZero M] [NeZero N]

omit hM hN in
/-- A sum over the active plaquettes with an indicator function. -/
theorem sum_active_delta (g : ZMod M × ZMod N → ℂ) {r : ZMod M × ZMod N} (hr : checkerboard r = c) :
    ∑ a : Active M N c, delta a.val r * g a.val = g r := by
  rw [sum_eq_single ⟨r, hr⟩ (fun a _ ha ↦ ?_) (by simp)]
  · simp [delta]
  · have h : a.val ≠ r := fun h ↦ ha (Subtype.ext h)
    simp [delta, h]

/-- The sum over the active plaquettes with a row of the incidence matrix of the vertices. -/
theorem sum_active_vertexRow (g : ZMod M × ZMod N → ℂ) {r : ZMod M × ZMod N}
    (hr : checkerboard r = c + 1) :
    ∑ a : Active M N c, vertexRow r a.val * g a.val =
      g (r.1 + 1, r.2) - g (r.1 - 1, r.2) + g (r.1, r.2 + 1) - g (r.1, r.2 - 1) := by
  obtain ⟨x, y⟩ := r
  have h0 : checkerboard (x, y) + 1 = c := by
    rw [hr, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [vertexRow, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [sum_active_delta g ((checkerboard_add_one_left x y).trans h0),
    sum_active_delta g ((checkerboard_sub_one_left x y).trans h0),
    sum_active_delta g ((checkerboard_add_one_right x y).trans h0),
    sum_active_delta g ((checkerboard_sub_one_right x y).trans h0)]

/-- The sum over the active plaquettes with a row of the incidence matrix of the faces. -/
theorem sum_active_faceRow (g : ZMod M × ZMod N → ℂ) {r : ZMod M × ZMod N}
    (hr : checkerboard r = c + 1) :
    ∑ a : Active M N c, faceRow r a.val * g a.val =
      g (r.1 + 1, r.2) - g (r.1 - 1, r.2) - g (r.1, r.2 + 1) + g (r.1, r.2 - 1) := by
  obtain ⟨x, y⟩ := r
  have h0 : checkerboard (x, y) + 1 = c := by
    rw [hr, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [faceRow, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [sum_active_delta g ((checkerboard_add_one_left x y).trans h0),
    sum_active_delta g ((checkerboard_sub_one_left x y).trans h0),
    sum_active_delta g ((checkerboard_add_one_right x y).trans h0),
    sum_active_delta g ((checkerboard_sub_one_right x y).trans h0)]

/-- The face of `H` to the upper right of a vertex. -/
def faceAt (c : ZMod 2) (p : Strip M × Strip N) : ZMod M × ZMod N :=
  ((vertexAt c p).1 + 1, (vertexAt c p).2 + 1)

omit hN [NeZero M] [NeZero N] in
theorem checkerboard_vertexAt (p : Strip M × Strip N) : checkerboard (vertexAt c p) = c + 1 :=
  ((exists_vertexAt_eq_iff _).mp ⟨p, rfl⟩).1

omit [NeZero M] [NeZero N] in
theorem checkerboard_faceAt (p : Strip M × Strip N) : checkerboard (faceAt c p) = c + 1 := by
  rw [faceAt, checkerboard_add_one_left, checkerboard_add_one_right, add_assoc,
      CharTwo.add_self_eq_zero,
    add_zero, Prod.mk.eta, checkerboard_vertexAt]

omit [NeZero M] [NeZero N] in
theorem exists_faceAt_eq_iff (r : ZMod M × ZMod N) :
    (∃ p, faceAt c p = r) ↔ checkerboard r = c + 1 ∧ (ZMod.cast r.2 : ZMod 2) = 1 := by
  obtain ⟨x, y⟩ := r
  have h1 : (∃ p, faceAt c p = (x, y)) ↔ ∃ p, vertexAt c p = (x - 1, y - 1) := by
    simp only [faceAt, Prod.ext_iff, eq_sub_iff_add_eq]
  rw [h1, exists_vertexAt_eq_iff, checkerboard_sub_one_left, checkerboard_sub_one_right, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, cast_sub_one, add_one_eq_iff_ne]
  have h2 : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
  rw [h2]

omit hM hN [NeZero M] [NeZero N] in
/-- A sum of indicator functions over a family of plaquettes. -/
private theorem sum_delta {P : Type*} [Fintype P] {f : P → ZMod M × ZMod N}
    (hf : Function.Injective f) (r : ZMod M × ZMod N) [Decidable (∃ p, f p = r)] :
    ∑ p, delta r (f p) = if ∃ p, f p = r then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨p, rfl⟩ := h
    rw [sum_eq_single p (fun q _ hq ↦ by simp [delta, hf.eq_iff, hq.symm]) (by simp)]
    simp [delta]
  · push Not at h
    exact sum_eq_zero fun p _ ↦ by simp [delta, (h p).symm]

/-- **Every edge has two ends**, which enter with opposite signs. -/
theorem sum_vertexRow (a : Active M N c) : ∑ p, vertexRow (vertexAt c p) a.val = 0 := by
  classical
  obtain ⟨⟨x, y⟩, ha⟩ := a
  have e1 (p : Strip M × Strip N) : delta (x, y) ((vertexAt c p).1 + 1, (vertexAt c p).2) =
      delta (x - 1, y) (vertexAt c p) := by
    simp only [delta, Prod.ext_iff, sub_eq_iff_eq_add]
  have e2 (p : Strip M × Strip N) : delta (x, y) ((vertexAt c p).1 - 1, (vertexAt c p).2) =
      delta (x + 1, y) (vertexAt c p) := by
    simp only [delta, Prod.ext_iff, eq_sub_iff_add_eq]
  have e3 (p : Strip M × Strip N) : delta (x, y) ((vertexAt c p).1, (vertexAt c p).2 + 1) =
      delta (x, y - 1) (vertexAt c p) := by
    simp only [delta, Prod.ext_iff, sub_eq_iff_eq_add]
  have e4 (p : Strip M × Strip N) : delta (x, y) ((vertexAt c p).1, (vertexAt c p).2 - 1) =
      delta (x, y + 1) (vertexAt c p) := by
    simp only [delta, Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [vertexRow, e1, e2, e3, e4, sum_add_distrib, sum_sub_distrib,
    sum_delta vertexAt_injective, exists_vertexAt_eq_iff, checkerboard_add_one_left,
        checkerboard_sub_one_left,
    checkerboard_add_one_right, checkerboard_sub_one_right, cast_add_one, cast_sub_one]
  ring

/-- **Every edge is on two faces**, which enter with opposite signs. -/
theorem sum_faceRow (a : Active M N c) : ∑ p, faceRow (faceAt c p) a.val = 0 := by
  classical
  obtain ⟨⟨x, y⟩, ha⟩ := a
  have hinj : Function.Injective (faceAt c : Strip M × Strip N → ZMod M × ZMod N) := by
    intro p q h
    refine vertexAt_injective (c := c) ?_
    simpa [faceAt, Prod.ext_iff] using h
  have e1 (p : Strip M × Strip N) : delta (x, y) ((faceAt c p).1 + 1, (faceAt c p).2) =
      delta (x - 1, y) (faceAt c p) := by
    simp only [delta, Prod.ext_iff, sub_eq_iff_eq_add]
  have e2 (p : Strip M × Strip N) : delta (x, y) ((faceAt c p).1 - 1, (faceAt c p).2) =
      delta (x + 1, y) (faceAt c p) := by
    simp only [delta, Prod.ext_iff, eq_sub_iff_add_eq]
  have e3 (p : Strip M × Strip N) : delta (x, y) ((faceAt c p).1, (faceAt c p).2 + 1) =
      delta (x, y - 1) (faceAt c p) := by
    simp only [delta, Prod.ext_iff, sub_eq_iff_eq_add]
  have e4 (p : Strip M × Strip N) : delta (x, y) ((faceAt c p).1, (faceAt c p).2 - 1) =
      delta (x, y + 1) (faceAt c p) := by
    simp only [delta, Prod.ext_iff, eq_sub_iff_add_eq]
  simp only [faceRow, e1, e2, e3, e4, sum_add_distrib, sum_sub_distrib,
    sum_delta hinj, exists_faceAt_eq_iff, checkerboard_add_one_left, checkerboard_sub_one_left,
    checkerboard_add_one_right, checkerboard_sub_one_right, cast_add_one, cast_sub_one]
  ring

/-- The rows of the two incidence matrices are orthogonal. -/
theorem sum_vertexRow_mul_faceRow (p q : Strip M × Strip N) :
    ∑ a : Active M N c, vertexRow (vertexAt c p) a.val * faceRow (faceAt c q) a.val = 0 := by
  rw [sum_active_vertexRow _ (checkerboard_vertexAt p)]
  exact vertexRow_faceRow (checkerboard_vertexAt p) (checkerboard_faceAt q)
    ((exists_vertexAt_eq_iff _).mp ⟨p, rfl⟩).2 ((exists_faceAt_eq_iff _).mp ⟨q, rfl⟩).2

/-! ### The state -/

/-- The vertex of `H` that is left out. -/
def originStrip : Strip M × Strip N :=
  (⟨0, ZMod.cast_zero⟩, ⟨0, ZMod.cast_zero⟩)

variable (M N c) in
/-- **The determinant** `Φ(σ) = det (∂ diag(s(σ)) ∂*ᵀ)`, with one vertex and one face left out. -/
def tripletState : Finset (Active M N c) → ℂ :=
  detState (fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      vertexRow (vertexAt c i.val) a.val)
    fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      faceRow (faceAt c i.val) a.val

/-- The state in terms of the counterclockwise plaquettes. -/
theorem tripletState_eq (σ : Finset (Active M N c)) : tripletState M N c σ =
    2 ^ Fintype.card {p : Strip M × Strip N // p ≠ originStrip} *
      (Matrix.of fun i j : {p : Strip M × Strip N // p ≠ originStrip} ↦
        ∑ a ∈ σ, vertexRow (vertexAt c i.val) a.val * faceRow (faceAt c j.val) a.val).det :=
  detState_eq (u := fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      vertexRow (vertexAt c i.val) a.val)
    (v := fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      faceRow (faceAt c i.val) a.val) (fun i j ↦ sum_vertexRow_mul_faceRow i.val j.val) σ

/-- The support of the state. -/
theorem card_le_of_tripletState_ne_zero {σ : Finset (Active M N c)}
    (h : tripletState M N c σ ≠ 0) :
    Fintype.card {p : Strip M × Strip N // p ≠ originStrip} ≤ #σ ∧
      Fintype.card {p : Strip M × Strip N // p ≠ originStrip} ≤ #σᶜ :=
  card_le_of_detState_ne_zero
    (u := fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      vertexRow (vertexAt c i.val) a.val)
    (v := fun (i : {p : Strip M × Strip N // p ≠ originStrip}) (a : Active M N c) ↦
      faceRow (faceAt c i.val) a.val) (fun i j ↦ sum_vertexRow_mul_faceRow i.val j.val) h

/-- The number of rows of the determinant is `M N / 4 - 1`. -/
theorem card_rows_add_one :
    Fintype.card {p : Strip M × Strip N // p ≠ originStrip} + 1 = M * N / 4 := by
  have h1 : Fintype.card (Strip M × Strip N) = M * N / 4 := by
    rw [Fintype.card_prod, card_strip, card_strip]
    obtain ⟨m, hm⟩ := hM.out
    obtain ⟨n, hn⟩ := hN.out
    rw [hm, hn, show 2 * m * (2 * n) = 4 * (m * n) by ring]
    simp
  have h2 := Fintype.card_subtype_compl fun p : Strip M × Strip N ↦ p = originStrip
  have h3 : 0 < Fintype.card (Strip M × Strip N) := Fintype.card_pos_iff.mpr ⟨originStrip⟩
  rw [Fintype.card_subtype_eq] at h2
  change Fintype.card {p : Strip M × Strip N // p ≠ originStrip} = _ at h2
  omega

/-- **The determinant is a sublattice scar of the spin model with `O_kin = -2`.** -/
theorem tripletState_mem_spinScars (hM4 : 4 ≤ M) :
    tripletState M N c ∈ spinScars M N c (2 * -1) := by
  constructor
  · rw [tripletState, flipSum_detState]
    congr 1
    have h1 := card_rows_add_one (M := M) (N := N)
    have h2 := card_active_eq (M := M) (N := N) c
    rw [h2, ← h1]
    push_cast
    ring
  · rintro ⟨⟨x, y⟩, hr⟩ σ hσ
    have hr : checkerboard (x, y) = c + 1 := by
      have h : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
      exact h _ _ hr
    have : Nontrivial (Strip M × Strip N) := by
      refine ⟨originStrip, (⟨2, ?_⟩, ⟨0, ZMod.cast_zero⟩), ?_⟩
      · have h : (2 : ZMod M) = 1 + 1 := by norm_num
        rw [h, cast_add_one, ZMod.cast_one hM.out]
        decide
      · intro h
        have h1 : (0 : ZMod M) = 2 := congrArg Subtype.val (congrArg Prod.fst h)
        have h2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by exact_mod_cast h1.symm)
        have := Nat.le_of_dvd two_pos h2
        omega
    -- the spins at the neighbours are equal
    obtain ⟨t, ht⟩ : ∃ t, ∀ a ∈ neighbours c (x, y), spin σ a = t := by
      rcases hσ with hσ | hσ
      · exact ⟨-1, fun a ha ↦ ite_eq_right (disjoint_left.mp hσ ha)⟩
      · exact ⟨1, fun a ha ↦ ite_eq_left (hσ ha)⟩
    have hmem (a : Active M N c) (h : a.val ≠ (x + 1, y) ∧ a.val ≠ (x - 1, y) ∧
        a.val ≠ (x, y + 1) ∧ a.val ≠ (x, y - 1) → False) : a ∈ neighbours c (x, y) := by
      simp only [neighbours, mem_filter, mem_univ, true_and]
      tauto
    by_cases hy : (ZMod.cast y : ZMod 2) = 0
    · obtain ⟨p, hp⟩ := (exists_vertexAt_eq_iff (x, y)).mpr ⟨hr, hy⟩
      refine detState_eq_zero_of_const (u := fun p (a : Active M N c) ↦
        vertexRow (vertexAt c p) a.val) (v := fun p (a : Active M N c) ↦
          faceRow (faceAt c p) a.val) sum_vertexRow sum_vertexRow_mul_faceRow originStrip p
          (t := t) fun a ha ↦ ht a (hmem a fun h ↦ ha ?_)
      simp [vertexRow, hp, delta, h]
    · have hy : (ZMod.cast y : ZMod 2) = 1 := by
        have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact h _ hy
      obtain ⟨p, hp⟩ := (exists_faceAt_eq_iff (x, y)).mpr ⟨hr, hy⟩
      rw [tripletState, detState_comm]
      refine detState_eq_zero_of_const (u := fun p (a : Active M N c) ↦
        faceRow (faceAt c p) a.val) (v := fun p (a : Active M N c) ↦
          vertexRow (vertexAt c p) a.val) sum_faceRow (fun p q ↦ ?_) originStrip p
          (t := t) fun a ha ↦ ht a (hmem a fun h ↦ ha ?_)
      · rw [← sum_vertexRow_mul_faceRow (c := c) q p]
        exact sum_congr rfl fun a _ ↦ mul_comm _ _
      · simp [faceRow, hp, delta, h]

/-! ### The determinant does not vanish identically -/

/-- A plaquette in terms of natural numbers, the first one counted from the first column with
vertices. -/
private def pt (M N : ℕ) (c : ZMod 2) (r y : ℕ) : ZMod M × ZMod N :=
  (firstColumn M c + r, y)

/-- The edges of a spanning tree of `H` that is also a spanning tree of the dual lattice: all
horizontal edges of the first row but the last one, the vertical edges between consecutive rows in
all columns but the last one, and the last horizontal edge of every other row. -/
private def InTree (M N r y : ℕ) : Prop :=
  (y = 0 ∧ r + 1 < M) ∨ (y % 2 = 1 ∧ r + 2 < M ∧ y + 2 < N) ∨ (r + 1 = M ∧ 0 < y ∧ y % 2 = 0)

private instance (M N r y : ℕ) : Decidable (InTree M N r y) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable (M N c) in
private def tree : Finset (Active M N c) :=
  univ.filter fun a ↦ InTree M N (a.val.1 - firstColumn M c).val a.val.2.val

omit [NeZero M] [NeZero N] in
private theorem checkerboard_pt (r y : ℕ) (h : (r + y) % 2 = 1) :
    checkerboard (pt M N c r y) = c := by
  have h1 : ((r + y : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h
  rw [pt, checkerboard, cast_add', cast_firstColumn, ZMod.cast_natCast hM.out,
      ZMod.cast_natCast hN.out]
  push_cast at h1
  rw [add_assoc, h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem isUp_tree (r y : ℕ) (hr : r < M) (hy : y < N) (h : (r + y) % 2 = 1) :
    IsUp (tree M N c) (pt M N c r y) ↔ InTree M N r y := by
  rw [isUp_iff (⟨pt M N c r y, checkerboard_pt r y h⟩ : Active M N c), tree]
  simp only [mem_filter, mem_univ, true_and, pt, add_sub_cancel_left, ZMod.val_natCast_of_lt hr,
    ZMod.val_natCast_of_lt hy]

omit hM hN [NeZero M] [NeZero N] in
private theorem ptM (y : ℕ) : pt M N c M y = pt M N c 0 y := by simp [pt]

omit hM hN [NeZero M] [NeZero N] in
private theorem ptN (r : ℕ) : pt M N c r N = pt M N c r 0 := by simp [pt]

/-- **The tree has no weights orthogonal to it**: this says that its edges connect the vertices of
`H` and contain no cycle of the dual lattice. -/
private theorem eq_zero_of_tree (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) {w : Strip M × Strip N → ℂ}
    (h0 : w originStrip = 0)
    (h : ∀ q, ∑ a ∈ tree M N c, (∑ p, w p * vertexRow (vertexAt c p) a.val) *
      faceRow (faceAt c q) a.val = 0) : w = 0 := by
  classical
  -- the weights `W`, their differences `g` along the edges, and the restriction `G` to the tree
  set W : ZMod M × ZMod N → ℂ := fun r ↦ ∑ p, w p * delta (vertexAt c p) r with hW
  have hW0 (r : ZMod M × ZMod N) (hr : (ZMod.cast r.2 : ZMod 2) ≠ 0) : W r = 0 := by
    refine sum_eq_zero fun p _ ↦ ?_
    have h1 : vertexAt c p ≠ r := by
      rintro rfl
      exact hr p.2.property
    simp [delta, h1]
  have hWp (p : Strip M × Strip N) : W (vertexAt c p) = w p := by
    refine (sum_eq_single p (fun q _ hq ↦ ?_) (by simp)).trans (by simp [delta])
    simp [delta, vertexAt_injective.eq_iff, hq]
  set g : ZMod M × ZMod N → ℂ := fun r ↦
    W (r.1 - 1, r.2) - W (r.1 + 1, r.2) + W (r.1, r.2 - 1) - W (r.1, r.2 + 1) with hg
  have hgw (r : ZMod M × ZMod N) : ∑ p, w p * vertexRow (vertexAt c p) r = g r := by
    obtain ⟨x, y⟩ := r
    simp only [hg, hW, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [vertexRow, delta, Prod.ext_iff]
    simp only [eq_sub_iff_add_eq, ← sub_eq_iff_eq_add, eq_comm (a := x), eq_comm (a := y)]
    ring
  set G : ZMod M × ZMod N → ℂ := fun r ↦ if IsUp (tree M N c) r then g r else 0 with hG
  have hclosed (i j : ℕ) (hi : i % 2 = 0) (hj : j % 2 = 0) :
      G (pt M N c (i + 2) (j + 1)) - G (pt M N c i (j + 1)) - G (pt M N c (i + 1) (j + 2)) +
        G (pt M N c (i + 1) j) = 0 := by
    have hi' : (ZMod.cast (i : ZMod M) : ZMod 2) = 0 := by
      rw [ZMod.cast_natCast hM.out, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hi
    have hj' : (ZMod.cast (j : ZMod N) : ZMod 2) = 0 := by
      rw [ZMod.cast_natCast hN.out, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hj
    set q : Strip M × Strip N := (⟨i, hi'⟩, ⟨j, hj'⟩) with hq
    have h1 := sum_active_faceRow (c := c) G (checkerboard_faceAt q)
    have h2 : ∑ a : Active M N c, faceRow (faceAt c q) a.val * G a.val = 0 := by
      rw [← h q, ← sum_subset (subset_univ (tree M N c)) fun a _ ha ↦ by
        simp [hG, isUp_iff, ha]]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [hgw, mul_comm]
      simp [hG, isUp_iff, ha]
    rw [h2] at h1
    simp only [faceAt, vertexAt, hq] at h1
    have e1 : pt M N c (i + 2) (j + 1) = (firstColumn M c + i + 1 + 1, (j : ZMod N) + 1) := by
      simp only [pt, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
    have e2 : pt M N c i (j + 1) = (firstColumn M c + i + 1 - 1, (j : ZMod N) + 1) := by
      simp [pt]
    have e3 : pt M N c (i + 1) (j + 2) = (firstColumn M c + i + 1, (j : ZMod N) + 1 + 1) := by
      simp only [pt, Prod.mk.injEq]
      constructor <;> push_cast <;> ring
    have e4 : pt M N c (i + 1) j = (firstColumn M c + i + 1, (j : ZMod N) + 1 - 1) := by
      simp [pt, add_assoc]
    rw [e1, e2, e3, e4]
    exact h1.symm
  have hfalse (r y : ℕ) (hr : r < M) (hy : y < N) (ho : (r + y) % 2 = 1) (ht : ¬InTree M N r y) :
      G (pt M N c r y) = 0 := by
    rw [hG]
    exact ite_eq_right fun h ↦ ht ((isUp_tree r y hr hy ho).mp h)
  have htrue (r y : ℕ) (hr : r < M) (hy : y < N) (ho : (r + y) % 2 = 1) (ht : InTree M N r y)
      (h0 : G (pt M N c r y) = 0) : g (pt M N c r y) = 0 := by
    exact (ite_eq_left ((isUp_tree r y hr hy ho).mpr ht)).symm.trans h0
  have hMe : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hM.out
  have hNe : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hN.out
  -- no cycle of the dual lattice: `G` vanishes
  have s1 (i : ℕ) (hi : i % 2 = 0) (hi2 : i + 2 < M) : G (pt M N c (i + 1) 0) = 0 := by
    have h1 := hclosed i (N - 2) hi (by omega)
    rw [show N - 2 + 1 = N - 1 by omega, show N - 2 + 2 = N by omega, ptN,
      hfalse (i + 2) (N - 1) (by omega) (by omega) (by omega) (by unfold InTree; omega),
      hfalse i (N - 1) (by omega) (by omega) (by omega) (by unfold InTree; omega),
      hfalse (i + 1) (N - 2) (by omega) (by omega) (by omega) (by unfold InTree; omega)] at h1
    linear_combination -h1
  have s2 (j : ℕ) (hj : j % 2 = 0) (hj2 : j + 3 < N) (k : ℕ) :
      ∀ i, i % 2 = 0 → i + 2 * k + 2 = M → G (pt M N c i (j + 1)) = 0 := by
    induction k with
    | zero =>
      intro i hi hik
      exact hfalse i (j + 1) (by omega) (by omega) (by omega) (by unfold InTree; omega)
    | succ k ih =>
      intro i hi hik
      have h1 := hclosed i j hi hj
      have h2 : G (pt M N c (i + 1) j) = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact s1 i hi (by omega)
        · exact hfalse (i + 1) j (by omega) (by omega) (by omega) (by unfold InTree; omega)
      rw [ih (i + 2) (by omega) (by omega), h2,
        hfalse (i + 1) (j + 2) (by omega) (by omega) (by omega) (by unfold InTree; omega)] at h1
      linear_combination -h1
  have s3 (k : ℕ) : ∀ j, j = 2 * k → j + 2 < N → G (pt M N c (M - 1) (j + 2)) = 0 := by
    induction k with
    | zero =>
      rintro j rfl hj
      have h1 := hclosed (M - 2) 0 (by omega) (by omega)
      rw [show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega, ptM,
        s2 0 (by omega) (by omega) (M / 2 - 1) 0 (by omega) (by omega),
        s2 0 (by omega) (by omega) 0 (M - 2) (by omega) (by omega),
        hfalse (M - 1) 0 (by omega) (by omega) (by omega) (by unfold InTree; omega)] at h1
      simp only [mul_zero]
      linear_combination -h1
    | succ k ih =>
      rintro j rfl hj
      have h1 := hclosed (M - 2) (2 * (k + 1)) (by omega) (by omega)
      rw [show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega, ptM,
        s2 _ (by omega) (by omega) (M / 2 - 1) 0 (by omega) (by omega),
        s2 _ (by omega) (by omega) 0 (M - 2) (by omega) (by omega),
        show 2 * (k + 1) = 2 * k + 2 by ring, ih (2 * k) rfl (by omega)] at h1
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      linear_combination -h1
  -- the differences of `W` in terms of `g`
  have hhor (i j : ℕ) (hj : j % 2 = 0) :
      g (pt M N c (i + 1) j) = W (pt M N c i j) - W (pt M N c (i + 2) j) := by
    have h1 : W ((pt M N c (i + 1) j).1, (pt M N c (i + 1) j).2 - 1) = 0 := by
      refine hW0 _ ?_
      rw [pt, cast_sub_one, ZMod.cast_natCast hN.out,
        (ZMod.natCast_eq_zero_iff j 2).mpr (Nat.dvd_of_mod_eq_zero hj)]
      decide
    have h2 : W ((pt M N c (i + 1) j).1, (pt M N c (i + 1) j).2 + 1) = 0 := by
      refine hW0 _ ?_
      rw [pt, cast_add_one, ZMod.cast_natCast hN.out,
        (ZMod.natCast_eq_zero_iff j 2).mpr (Nat.dvd_of_mod_eq_zero hj)]
      decide
    rw [hg]
    dsimp only
    rw [h1, h2, add_zero, sub_zero]
    congr 2
    · simp [pt, ← add_assoc]
    · simp only [pt, Prod.mk.injEq, and_true]
      push_cast
      ring
  have hver (i j : ℕ) (hj : j % 2 = 0) :
      g (pt M N c i (j + 1)) = W (pt M N c i j) - W (pt M N c i (j + 2)) := by
    have h3 : (ZMod.cast ((j + 1 : ℕ) : ZMod N) : ZMod 2) ≠ 0 := by
      rw [ZMod.cast_natCast hN.out, ne_eq, ZMod.natCast_eq_zero_iff]
      omega
    have h1 : W ((pt M N c i (j + 1)).1 - 1, (pt M N c i (j + 1)).2) = 0 := hW0 _ h3
    have h2 : W ((pt M N c i (j + 1)).1 + 1, (pt M N c i (j + 1)).2) = 0 := hW0 _ h3
    rw [hg]
    dsimp only
    rw [h1, h2, sub_zero, zero_add]
    congr 2
    · simp [pt]
    · simp only [pt, Prod.mk.injEq, true_and]
      push_cast
      ring
  -- the tree connects the vertices: `W` is constant
  have t0 : W (pt M N c 0 0) = 0 := by
    rw [← h0, ← hWp]
    simp [pt, vertexAt, originStrip]
  have t1 (k : ℕ) : 2 * k < M → W (pt M N c (2 * k) 0) = 0 := by
    induction k with
    | zero => exact fun _ ↦ t0
    | succ k ih =>
      intro hk
      have h1 := htrue (2 * k + 1) 0 (by omega) (by omega) (by omega)
        (by unfold InTree; omega) (s1 (2 * k) (by omega) (by omega))
      rw [hhor _ _ rfl, ih (by omega), zero_sub, neg_eq_zero] at h1
      exact h1
  have t2 (i k l : ℕ) (hi : i % 2 = 0) (hil : i + 2 * l + 2 = M) (hl : 0 < l) :
      2 * k < N → W (pt M N c i (2 * k)) = 0 := by
    induction k with
    | zero =>
      intro _
      obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m := ⟨i / 2, by omega⟩
      exact t1 m (by omega)
    | succ k ih =>
      intro hk
      have h1 := htrue i (2 * k + 1) (by omega) (by omega) (by omega)
        (by unfold InTree; omega) (s2 (2 * k) (by omega) (by omega) l i hi hil)
      have h2 := hver i (2 * k) (by omega)
      rw [h1, ih (by omega), zero_sub] at h2
      exact neg_eq_zero.mp h2.symm
  have t3 (i k : ℕ) (hi : i % 2 = 0) (hiM : i < M) (hkN : 2 * k < N) :
      W (pt M N c i (2 * k)) = 0 := by
    by_cases h1 : i + 2 < M
    · exact t2 i k ((M - i - 2) / 2) hi (by omega) (by omega) hkN
    · cases k with
      | zero =>
        obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m := ⟨i / 2, by omega⟩
        exact t1 m hiM
      | succ k =>
        have h2 := s3 k (2 * k) rfl (by omega)
        have h3 := htrue (M - 1) (2 * k + 2) (by omega) (by omega) (by omega)
          (by unfold InTree; omega) h2
        have h4 := hhor i (2 * k + 2) (by omega)
        have h5 := t2 0 (k + 1) (M / 2 - 1) rfl (by omega) (by omega) hkN
        rw [show i + 2 = M by omega, show i + 1 = M - 1 by omega, h3, ptM] at h4
        rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h5 ⊢
        rw [h5, sub_zero] at h4
        exact h4.symm
  funext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hx2 : x.val % 2 = 0 := by
    rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hM.out, ZMod.natCast_eq_zero_iff] at hx
    exact Nat.mod_eq_zero_of_dvd hx
  have hy2 : y.val % 2 = 0 := by
    rw [← ZMod.natCast_zmod_val y, ZMod.cast_natCast hN.out, ZMod.natCast_eq_zero_iff] at hy
    exact Nat.mod_eq_zero_of_dvd hy
  have h1 := t3 x.val (y.val / 2) hx2 (ZMod.val_lt x) (by have := ZMod.val_lt y; omega)
  have h2 : pt M N c x.val (2 * (y.val / 2)) = vertexAt c (⟨x, hx⟩, ⟨y, hy⟩) := by
    rw [show 2 * (y.val / 2) = y.val by omega]
    simp [pt, vertexAt]
  rw [h2, hWp] at h1
  exact h1

/-- **The determinant does not vanish identically** if both dimensions are at least four. -/
theorem tripletState_ne_zero (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) : tripletState M N c ≠ 0 := by
  intro h
  have h1 := congrFun h (tree M N c)
  rw [tripletState_eq, Pi.zero_apply] at h1
  obtain ⟨w, hw, h2⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    ((mul_eq_zero.mp h1).resolve_left (by positivity))
  refine hw ?_
  -- extend the weights by zero to the vertex that is left out
  set w' : Strip M × Strip N → ℂ := fun p ↦ if hp : p ≠ originStrip then w ⟨p, hp⟩ else 0 with hw'
  have h3 (a : Active M N c) : ∑ p, w' p * vertexRow (vertexAt c p) a.val =
      ∑ i, w i * vertexRow (vertexAt c i.val) a.val := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ originStrip]
    simp only [hw', ne_eq, not_true_eq_false, dite_false, zero_mul, zero_add]
    exact Fintype.sum_congr _ _ fun i ↦ by rw [dite_eq_left i.property]
  have h4 (j : {p : Strip M × Strip N // p ≠ originStrip}) : ∑ a ∈ tree M N c,
      (∑ p, w' p * vertexRow (vertexAt c p) a.val) * faceRow (faceAt c j.val) a.val = 0 := by
    have h5 := congrFun h2 j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sum, Pi.zero_apply] at h5
    rw [sum_comm] at h5
    rw [← h5]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h3, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  have h6 : w' = 0 := by
    refine eq_zero_of_tree (c := c) hM4 hN4 (by simp [hw']) fun q ↦ ?_
    by_cases hq : q = originStrip
    · -- the sum of all rows of the faces vanishes
      subst hq
      have h7 : ∑ q, ∑ a ∈ tree M N c, (∑ p, w' p * vertexRow (vertexAt c p) a.val) *
          faceRow (faceAt c q) a.val = 0 := by
        rw [sum_comm]
        exact sum_eq_zero fun a _ ↦ by rw [← mul_sum, sum_faceRow, mul_zero]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ originStrip, Fintype.sum_eq_zero _ h4, add_zero] at h7
      exact h7
    · exact h4 ⟨q, hq⟩
  funext i
  have h7 := congrFun h6 i.val
  rw [hw'] at h7
  dsimp only at h7
  rwa [dite_eq_left i.property] at h7

/-! ### The corners of the triangle -/

private theorem nearEqualScars_neg_ne_bot (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) :
    nearEqualScars M N c (2 * -1) ≠ ⊥ := by
  obtain ⟨ψ, hψ⟩ := (scarEquiv M N c (2 * -1)).surjective
    ⟨tripletState M N c, tripletState_mem_spinScars hM4⟩
  have h1 (σ : Finset (Active M N c)) : ψ.val (linkConfig σ) = tripletState M N c σ :=
    congrFun (congrArg Subtype.val hψ) σ
  refine (Submodule.ne_bot_iff _).mpr ⟨ψ.val, mem_nearEqualScars_iff.mpr ⟨ψ.property,
    fun σ hσ ↦ ?_⟩, fun h2 ↦ tripletState_ne_zero (c := c) hM4 hN4 (funext fun σ ↦ ?_)⟩
  · rw [h1] at hσ
    have h2 := card_le_of_tripletState_ne_zero hσ
    have h3 := card_rows_add_one (M := M) (N := N)
    have h4 := card_active_eq (M := M) (N := N) c
    have h5 := card_compl_add_card σ
    omega
  · rw [← h1, h2]
    rfl

/-- **There are sublattice scars with `O_kin = 0` and unequal numbers of clockwise and
counterclockwise active plaquettes** on every torus with even dimensions at least four. -/
theorem unequalScars_ne_bot (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) : unequalScars M N c ≠ ⊥ := by
  intro h
  refine nearEqualScars_neg_ne_bot (c := c) hM4 hN4 ?_
  rw [← Submodule.finrank_eq_zero (R := ℂ), finrank_nearEqualScars (.inr rfl), h, finrank_bot]

/-- **There are sublattice scars with `O_kin = 2` and with `O_kin = -2`** on every torus with even
dimensions at least four, so that the triangle relation is nowhere empty. Source of the scars on
small lattices: arXiv:2311.06773v1, `table:scarOkin2`. -/
theorem nearEqualScars_ne_bot (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    nearEqualScars M N c (2 * ε) ≠ ⊥ := by
  intro h
  refine unequalScars_ne_bot (c := c) hM4 hN4 ?_
  rw [← Submodule.finrank_eq_zero (R := ℂ), ← finrank_nearEqualScars hε, h, finrank_bot]

end Even

end QuantumLink

end LGT

end
