/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.YangMills.ReflectedLattice
import LGTLean.Net.TorusReflection

/-!
# The reflections of a torus

The reflection of the torus `(ℤ/L)^D`, `L` even, through the centres of the links from `x_i = c` to
`x_i = c + 1` (`LGT.reflectVertex`) exchanges the half `c + 1 ≤ x_i ≤ c + L/2` with the other one.
It is a reflection of the lattice (`LGT.YangMills.torusReflection`) that cuts the links in the
direction `i` that begin at `x_i = c`, from the right to the left half, and at `x_i = c + L/2`, from
the left to the right half. The links in the direction `i` are reversed.

A *cell* is a vertex `x` with a label, and some labels extend by one step in the direction `i`, as
the links in this direction and the squares that contain it. The cells are divided into those of the
left half, their mirror images, and the cut ones (`LGT.YangMills.cellEquiv`). This is used for the
links and for the squares.
-/

open Function

noncomputable section

namespace LGT

namespace YangMills

variable {D L : ℕ} [NeZero L] (i : Fin D) (c : ZMod L)

/-- A step in the direction `ν`. -/
def torusStep (ν : Fin D) (x : Fin D → ZMod L) : Fin D → ZMod L := x + Pi.single ν 1

omit [NeZero L] in
theorem reflect_step_same (x : Fin D → ZMod L) :
    torusStep i (reflectVertex i c (torusStep i x)) = reflectVertex i c x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [torusStep, reflectVertex]
    ring
  · simp [torusStep, reflectVertex, hj]

omit [NeZero L] in
theorem reflect_step_ne {ν : Fin D} (hν : ν ≠ i) (x : Fin D → ZMod L) :
    reflectVertex i c (torusStep ν x) = torusStep ν (reflectVertex i c x) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [torusStep, reflectVertex, Pi.single_eq_of_ne hν.symm]
  · simp [torusStep, reflectVertex, hj]

/-- The coordinate of the reflected vertex, counted from the beginning of the half. -/
theorem val_neg_one_sub (u : ZMod L) : (-1 - u : ZMod L).val = L - 1 - u.val := by
  have h3 := ZMod.val_lt u
  have h1 : (-1 - u : ZMod L) = ((L - 1 - u.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The coordinate after a step. -/
theorem val_add_one' (u : ZMod L) : (u + 1).val = if u.val = L - 1 then 0 else u.val + 1 := by
  have h3 := ZMod.val_lt u
  have h1 : u + 1 = ((u.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  split_ifs with h
  · rw [h1, h, Nat.sub_add_cancel (by omega), ZMod.natCast_self, ZMod.val_zero]
  · rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **The reflection exchanges the two halves.** -/
theorem reflect_mem_half (hL : 2 ∣ L) (x : Fin D → ZMod L) :
    reflectVertex i c x ∈ halfTorus i c ↔ x ∉ halfTorus i c := by
  have h1 : (reflectVertex i c x) i - (c + 1) = -1 - (x i - (c + 1)) := by
    simp [reflectVertex]
    ring
  simp only [halfTorus, Set.mem_ofPred_eq, h1]
  generalize x i - (c + 1) = u
  have h3 := ZMod.val_lt u
  rw [val_neg_one_sub]
  omega

omit [NeZero L] in
/-- A step in another direction does not leave the half. -/
theorem step_mem_half {ν : Fin D} (hν : ν ≠ i) (x : Fin D → ZMod L) :
    torusStep ν x ∈ halfTorus i c ↔ x ∈ halfTorus i c := by
  simp [halfTorus, torusStep, Pi.single_eq_of_ne hν.symm]

/-- **A step in the direction `i` that leaves the half ends at the mirror image.** -/
theorem step_eq_reflect (hL : 2 ∣ L) {x : Fin D → ZMod L}
    (h : ¬(torusStep i x ∈ halfTorus i c ↔ x ∈ halfTorus i c)) :
    torusStep i x = reflectVertex i c x := by
  have h1 : (torusStep i x) i - (c + 1) = x i - (c + 1) + 1 := by
    simp [torusStep]
    ring
  simp only [halfTorus, Set.mem_ofPred_eq, h1, val_add_one'] at h
  have h3 := ZMod.val_lt (x i - (c + 1))
  -- the coordinate and its mirror image
  have h2 : x i - (c + 1) + 1 = -1 - (x i - (c + 1)) := by
    refine ZMod.val_injective L ?_
    rw [val_neg_one_sub, val_add_one']
    split_ifs at h ⊢ with h4 <;> omega
  funext j
  by_cases hj : j = i
  · subst hj
    have h4 : (torusStep j x) j = x j + 1 := by simp [torusStep]
    have h5 : (reflectVertex j c x) j = 2 * c + 1 - x j := by simp [reflectVertex]
    rw [h4, h5]
    linear_combination h2
  · simp [torusStep, reflectVertex, hj]

/-! ### Cells -/

variable {Θ : Type*} (ext : Θ → Prop)

/-- A cell of the left half. -/
def IsLeftCell (p : (Fin D → ZMod L) × Θ) : Prop :=
  p.1 ∈ halfTorus i c ∧ (ext p.2 → torusStep i p.1 ∈ halfTorus i c)

/-- A cell that is cut. -/
def IsCutCell (p : (Fin D → ZMod L) × Θ) : Prop :=
  ext p.2 ∧ ¬(torusStep i p.1 ∈ halfTorus i c ↔ p.1 ∈ halfTorus i c)

/-- The mirror image of a cell. -/
def reflectCell [DecidablePred ext] (p : (Fin D → ZMod L) × Θ) : (Fin D → ZMod L) × Θ :=
  (reflectVertex i c (if ext p.2 then torusStep i p.1 else p.1), p.2)

/-- **The cells of the left half, the cut cells, and the mirror images.** -/
def cellMap [DecidablePred ext] : {p : (Fin D → ZMod L) × Θ // IsLeftCell i c ext p} ⊕
    ({p : (Fin D → ZMod L) × Θ // IsCutCell i c ext p} ⊕
      {p : (Fin D → ZMod L) × Θ // IsLeftCell i c ext p}) → (Fin D → ZMod L) × Θ :=
  Sum.elim (fun p ↦ p) (Sum.elim (fun p ↦ p) fun p ↦ reflectCell i c ext p)

theorem cellMap_bijective [DecidablePred ext] (hL : 2 ∣ L) : Bijective (cellMap i c ext) := by
  -- the half of the base point of a mirror image
  have hR : ∀ p, IsLeftCell i c ext p → (reflectCell i c ext p).1 ∉ halfTorus i c ∧
      (ext p.2 → torusStep i (reflectCell i c ext p).1 ∉ halfTorus i c) := by
    rintro ⟨x, q⟩ ⟨h1, h2⟩
    simp only [reflectCell]
    split_ifs with hq
    · refine ⟨fun h ↦ (reflect_mem_half i c hL _).1 h (h2 hq), fun _ ↦ ?_⟩
      rw [reflect_step_same]
      exact fun h ↦ (reflect_mem_half i c hL _).1 h h1
    · exact ⟨fun h ↦ (reflect_mem_half i c hL _).1 h h1, fun h ↦ absurd h hq⟩
  have hinj : ∀ p p', reflectCell i c ext p = reflectCell i c ext p' → p = p' := by
    rintro ⟨x, q⟩ ⟨x', q'⟩ h
    simp only [reflectCell, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h2 := congrArg (reflectVertex i c) h1
    rw [reflectVertex_reflectVertex, reflectVertex_reflectVertex] at h2
    refine Prod.ext ?_ rfl
    split_ifs at h2 with hq
    · exact add_right_cancel h2
    · exact h2
  constructor
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩) (⟨p', hp'⟩ | ⟨p', hp'⟩ | ⟨p', hp'⟩) h <;>
      simp only [cellMap, Sum.elim_inl, Sum.elim_inr] at h
    · subst h; rfl
    · subst h; exact (hp'.2 ⟨fun _ ↦ hp.1, fun _ ↦ hp.2 hp'.1⟩).elim
    · subst h; exact ((hR p' hp').1 hp.1).elim
    · subst h; exact (hp.2 ⟨fun _ ↦ hp'.1, fun _ ↦ hp'.2 hp.1⟩).elim
    · subst h; rfl
    · subst h
      exact (hp.2 ⟨fun h1 ↦ ((hR p' hp').2 hp.1 h1).elim, fun h1 ↦ ((hR p' hp').1 h1).elim⟩).elim
    · subst h; exact ((hR p hp).1 hp'.1).elim
    · subst h
      exact (hp'.2 ⟨fun h1 ↦ ((hR p hp).2 hp'.1 h1).elim, fun h1 ↦ ((hR p hp).1 h1).elim⟩).elim
    · have h1 := hinj p p' h
      subst h1
      rfl
  · rintro ⟨x, q⟩
    by_cases hq : ext q
    · by_cases h1 : x ∈ halfTorus i c <;> by_cases h2 : torusStep i x ∈ halfTorus i c
      · exact ⟨.inl ⟨(x, q), h1, fun _ ↦ h2⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨(x, q), hq, fun h ↦ h2 (h.2 h1)⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨(x, q), hq, fun h ↦ h1 (h.1 h2)⟩), rfl⟩
      · refine ⟨.inr (.inr ⟨(reflectVertex i c (torusStep i x), q),
          (reflect_mem_half i c hL _).2 h2, fun _ ↦ ?_⟩), ?_⟩
        · rw [reflect_step_same]
          exact (reflect_mem_half i c hL _).2 h1
        · simp only [cellMap, Sum.elim_inr, reflectCell, hq, ite_true, reflect_step_same,
            reflectVertex_reflectVertex]
    · by_cases h1 : x ∈ halfTorus i c
      · exact ⟨.inl ⟨(x, q), h1, fun h ↦ absurd h hq⟩, rfl⟩
      · refine ⟨.inr (.inr ⟨(reflectVertex i c x, q), (reflect_mem_half i c hL _).2 h1,
          fun h ↦ absurd h hq⟩), ?_⟩
        simp only [cellMap, Sum.elim_inr, reflectCell, hq, ite_false, reflectVertex_reflectVertex]

/-- The division of the cells. -/
def cellEquiv [DecidablePred ext] (hL : 2 ∣ L) :
    {p : (Fin D → ZMod L) × Θ // IsLeftCell i c ext p} ⊕
      ({p : (Fin D → ZMod L) × Θ // IsCutCell i c ext p} ⊕
        {p : (Fin D → ZMod L) × Θ // IsLeftCell i c ext p}) ≃ (Fin D → ZMod L) × Θ :=
  Equiv.ofBijective _ (cellMap_bijective i c ext hL)

/-! ### The reflection of the lattice -/

/-- The vertices of the left half. -/
abbrev HalfVertex : Type := {x : Fin D → ZMod L // x ∈ halfTorus i c}

/-- The links of the left half. -/
abbrev HalfLink : Type := {p : (Fin D → ZMod L) × Fin D // IsLeftCell i c (· = i) p}

/-- The links that are cut. -/
abbrev CutLink : Type := {p : (Fin D → ZMod L) × Fin D // IsCutCell i c (· = i) p}

instance : DecidablePred (· ∈ halfTorus (L := L) i c) := fun x ↦
  inferInstanceAs (Decidable ((x i - (c + 1)).val < L / 2))

instance [DecidablePred ext] : DecidablePred (IsLeftCell (L := L) i c ext) := fun p ↦
  inferInstanceAs (Decidable (p.1 ∈ halfTorus i c ∧ (ext p.2 → torusStep i p.1 ∈ halfTorus i c)))

instance [DecidablePred ext] : DecidablePred (IsCutCell (L := L) i c ext) := fun p ↦
  inferInstanceAs (Decidable (ext p.2 ∧
    ¬(torusStep i p.1 ∈ halfTorus i c ↔ p.1 ∈ halfTorus i c)))

theorem vert_bijective (hL : 2 ∣ L) : Bijective (Sum.elim (fun v : HalfVertex i c ↦ v.val)
    fun v : HalfVertex i c ↦ reflectVertex i c v.val) := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · subst h; rfl
    · subst h; exact ((reflect_mem_half i c hL y).1 hx hy).elim
    · subst h; exact ((reflect_mem_half i c hL x).1 hy hx).elim
    · have h1 := congrArg (reflectVertex i c) h
      rw [reflectVertex_reflectVertex, reflectVertex_reflectVertex] at h1
      subst h1
      rfl
  · intro x
    by_cases hx : x ∈ halfTorus i c
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨_, (reflect_mem_half i c hL x).2 hx⟩, reflectVertex_reflectVertex i c x⟩

omit [NeZero L] in
/-- A step of a link of the left half stays in the half. -/
theorem HalfLink.step_mem (p : HalfLink (L := L) i c) :
    torusStep p.val.2 p.val.1 ∈ halfTorus i c := by
  obtain ⟨⟨x, ν⟩, h1, h2⟩ := p
  by_cases h : ν = i
  · subst h
    exact h2 rfl
  · exact (step_mem_half i c h _).2 h1

/-- The left end of a cut link. -/
def cutFoot (p : CutLink (L := L) i c) : HalfVertex i c :=
  if h : p.val.1 ∈ halfTorus i c then ⟨p.val.1, h⟩ else
    ⟨torusStep i p.val.1, by
      by_contra h1
      exact p.property.2 ⟨fun h2 ↦ absurd h2 h1, fun h2 ↦ absurd h2 h⟩⟩

/-- **The reflection of the torus** in the direction `i`, through the centres of the links between
`c` and `c + 1`. -/
def torusReflection (hL : 2 ∣ L) :
    LatticeReflection (hypercubicTorus L D) (HalfVertex i c) (CutLink i c) (HalfLink i c) where
  vert := Equiv.ofBijective _ (vert_bijective i c hL)
  link := cellEquiv i c (· = i) hL
  src p := ⟨p.val.1, p.property.1⟩
  dst p := ⟨torusStep p.val.2 p.val.1, p.step_mem⟩
  flip p := decide (p.val.2 = i)
  foot := cutFoot i c
  dir p := !decide (p.val.1 ∈ halfTorus i c)
  src_left _ := rfl
  dst_left _ := rfl
  src_right p := by
    by_cases h : p.val.2 = i
    · simp [cellEquiv, cellMap, reflectCell, h]
    · simp [cellEquiv, cellMap, reflectCell, h]
  dst_right p := by
    by_cases h : p.val.2 = i
    · simp only [cellEquiv, cellMap, reflectCell, h, Equiv.ofBijective_apply, Sum.elim_inr,
        ite_true, decide_true]
      exact reflect_step_same i c _
    · simp only [cellEquiv, cellMap, reflectCell, h, Equiv.ofBijective_apply, Sum.elim_inr,
        ite_false, decide_false, Bool.false_eq_true]
      exact (reflect_step_ne i c h _).symm
  src_cut p := by
    by_cases h : p.val.1 ∈ halfTorus i c
    · simp [cellEquiv, cellMap, cutFoot, h]
    · simp only [cellEquiv, cellMap, cutFoot, h, Equiv.ofBijective_apply, Sum.elim_inr,
        Sum.elim_inl, decide_false, Bool.not_false, ite_true, dite_false]
      rw [step_eq_reflect i c hL p.property.2, reflectVertex_reflectVertex]
  dst_cut p := by
    have h1 : p.val.2 = i := p.property.1
    have h2 : p.val.1 + Pi.single p.val.2 1 = torusStep i p.val.1 := by rw [h1]; rfl
    by_cases h : p.val.1 ∈ halfTorus i c
    · simp only [cellEquiv, cellMap, cutFoot, h, Equiv.ofBijective_apply, Sum.elim_inr,
        Sum.elim_inl, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, dite_true]
      rw [h2, step_eq_reflect i c hL p.property.2]
    · simp only [cellEquiv, cellMap, cutFoot, h, Equiv.ofBijective_apply, Sum.elim_inr,
        Sum.elim_inl, decide_false, Bool.not_false, ite_true, dite_false]
      exact h2

end YangMills

end LGT

end
