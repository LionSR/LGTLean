/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ReflectedGibbs
import LGTLean.Models.YangMills.ReflectedSquares
import LGTLean.Models.YangMills.TorusHalves

/-!
# The squares of a torus with a reflection

The reflection `LGT.YangMills.torusReflection` divides the squares of the torus into those of the
left half, their mirror images, and the squares through the cut. The square term of the Hamiltonian
below the cutoff acts accordingly on one half (`LGT.YangMills.halves_square_left`,
`LGT.YangMills.halves_square_right`) or is a sum of products of a link on the left, its mirror image
and the two cut links (`LGT.YangMills.halves_square_cut`). Together:
`LGT.YangMills.hasReflectedSquares_torus`, the hypothesis on the squares in
`LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection`, for every even `L > 2`.
-/

open ManyBody Matrix LGT.RepFunctions LGT.FermionFock Function
open scoped Kronecker

noncomputable section

namespace LGT

namespace YangMills

open MatterSites LatticeReflection

/-! ### A square as a trace of four link variables -/

section Steps

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (r : ℝ)
  [Fintype {k // ev k ≤ r}] (V : Type*) {E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- The Wilson line of a list of steps, below the cutoff. -/
def stepLine : List (E × Bool) → n → n →
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ
  | [], i, j => if i = j then 1 else 0
  | (e, false) :: l, i, j => ∑ k, upBox b ev r V e i k * stepLine l k j
  | (e, true) :: l, i, j => ∑ k, downBox b ev r V e i k * stepLine l k j

theorem boxLine_eq_stepLine {Λ : Lattice V E} {v w : V} (p : Λ.Path v w) :
    boxLine ev r b p = stepLine b ev r V p.steps := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    funext i j
    rw [boxLine, ih]
    rfl
  | backward e p ih =>
    funext i j
    rw [boxLine, ih]
    rfl

theorem sum_stepLine_four (e₁ e₂ e₃ e₄ : E) :
    ∑ i, stepLine b ev r V [(e₁, false), (e₂, false), (e₃, true), (e₄, true)] i i =
      loopBox b ev r V e₁ e₂ e₃ e₄ := by
  rw [loopBox]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stepLine, fourTerm, Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_assoc]

end Steps

section Squares

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {r : ℝ}
  [Fintype {k // ev k ≤ r}] {d L : ℕ} [NeZero L]

/-- **A square of the torus.** -/
theorem squareSum_hypercubicSquares
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    squareSum b ev r (hypercubicSquares L d p) =
      loopBox b ev r (Fin d → ZMod L) (p.1, p.2.val.1) (torusStep p.2.val.1 p.1, p.2.val.2)
          (torusStep p.2.val.2 p.1, p.2.val.1) (p.1, p.2.val.2) +
        loopBox b ev r (Fin d → ZMod L) (p.1, p.2.val.2) (torusStep p.2.val.2 p.1, p.2.val.1)
          (torusStep p.2.val.1 p.1, p.2.val.2) (p.1, p.2.val.1) := by
  have h1 : (hypercubicSquares L d p).2.steps = [((p.1, p.2.val.1), false),
      ((torusStep p.2.val.1 p.1, p.2.val.2), false), ((torusStep p.2.val.2 p.1, p.2.val.1), true),
        ((p.1, p.2.val.2), true)] := by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps, Lattice.Path.steps_cast,
      torusStep]
  have h2 : (hypercubicSquares L d p).2.reverse.steps = [((p.1, p.2.val.2), false),
      ((torusStep p.2.val.2 p.1, p.2.val.1), false), ((torusStep p.2.val.1 p.1, p.2.val.2), true),
        ((p.1, p.2.val.1), true)] := by
    rw [Lattice.Path.steps_reverse, h1]
    rfl
  rw [squareSum, Finset.sum_add_distrib]
  simp only [boxLine_eq_stepLine, h1, h2, sum_stepLine_four]

end Squares

/-! ### The squares of the halves -/

section Classification

variable {d L : ℕ} [NeZero L] (i : Fin d) (c : ZMod L)

/-- The directions of a square. -/
abbrev Plane (d : ℕ) : Type := {μν : Fin d × Fin d // μν.1 < μν.2}

/-- The square contains the direction `i`. -/
def squareExt (q : Plane d) : Prop := q.val.1 = i ∨ q.val.2 = i

instance : DecidablePred (squareExt i) := fun q ↦
  inferInstanceAs (Decidable (q.val.1 = i ∨ q.val.2 = i))

/-- The squares of the left half. -/
abbrev HalfSquare : Type := {p : (Fin d → ZMod L) × Plane d // IsLeftCell i c (squareExt i) p}

/-- The squares that are cut. -/
abbrev CutSquare : Type := {p : (Fin d → ZMod L) × Plane d // IsCutCell i c (squareExt i) p}

omit [NeZero L] in
theorem step_comm (μ ν : Fin d) (x : Fin d → ZMod L) :
    torusStep μ (torusStep ν x) = torusStep ν (torusStep μ x) := add_right_comm _ _ _

/-- A link with both ends in the left half. -/
def mkLink (x : Fin d → ZMod L) (ν : Fin d) (h1 : x ∈ halfTorus i c)
    (h2 : torusStep ν x ∈ halfTorus i c) : HalfLink i c :=
  ⟨(x, ν), h1, fun h ↦ by
    have h3 : ν = i := h
    rw [← h3]
    rwa [← h3] at h2⟩

variable {i c}

omit [NeZero L] in
/-- The corners of a square of the left half. -/
theorem HalfSquare.corners (p : HalfSquare (L := L) i c) :
    p.val.1 ∈ halfTorus i c ∧ torusStep p.val.2.val.1 p.val.1 ∈ halfTorus i c ∧
      torusStep p.val.2.val.2 p.val.1 ∈ halfTorus i c ∧
      torusStep p.val.2.val.2 (torusStep p.val.2.val.1 p.val.1) ∈ halfTorus i c := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, h1, h2⟩ := p
  have hne : μ ≠ ν := hμν.ne
  change x ∈ halfTorus i c ∧ torusStep μ x ∈ halfTorus i c ∧ torusStep ν x ∈ halfTorus i c ∧
    torusStep ν (torusStep μ x) ∈ halfTorus i c
  by_cases hμ : μ = i
  · subst hμ
    have h3 := h2 (.inl rfl)
    exact ⟨h1, h3, (step_mem_half _ c hne.symm _).2 h1, (step_mem_half _ c hne.symm _).2 h3⟩
  · by_cases hν : ν = i
    · subst hν
      have h3 := h2 (.inr rfl)
      refine ⟨h1, (step_mem_half _ c hμ _).2 h1, h3, ?_⟩
      rw [step_comm]
      exact (step_mem_half _ c hμ _).2 h3
    · exact ⟨h1, (step_mem_half _ c hμ _).2 h1, (step_mem_half _ c hν _).2 h1,
        (step_mem_half _ c hν _).2 ((step_mem_half _ c hμ _).2 h1)⟩

/-- The four links of a square of the left half. -/
def HalfSquare.link (p : HalfSquare (L := L) i c) : Fin 4 → HalfLink i c :=
  ![mkLink i c p.val.1 p.val.2.val.1 p.corners.1 p.corners.2.1,
    mkLink i c (torusStep p.val.2.val.1 p.val.1) p.val.2.val.2 p.corners.2.1 p.corners.2.2.2,
    mkLink i c (torusStep p.val.2.val.2 p.val.1) p.val.2.val.1 p.corners.2.2.1
      (step_comm p.val.2.val.1 p.val.2.val.2 p.val.1 ▸ p.corners.2.2.2),
    mkLink i c p.val.1 p.val.2.val.2 p.corners.1 p.corners.2.2.1]

/-- The other direction of a square that contains the direction `i`. -/
def otherDir (i : Fin d) (q : Plane d) : Fin d := if q.val.1 = i then q.val.2 else q.val.1

theorem otherDir_ne {q : Plane d} (_ : squareExt i q) : otherDir i q ≠ i := by
  have h1 := q.property.ne
  rw [otherDir]
  split_ifs with h2
  · exact fun h3 ↦ h1 (h2.trans h3.symm)
  · exact h2

/-- The cut link at the base of a cut square. -/
def CutSquare.near (p : CutSquare (L := L) i c) : CutLink i c := ⟨(p.val.1, i), rfl, p.property.2⟩

/-- The opposite cut link of a cut square. -/
def CutSquare.far (p : CutSquare (L := L) i c) : CutLink i c :=
  ⟨(torusStep (otherDir i p.val.2) p.val.1, i), rfl, by
    have h := otherDir_ne p.property.1
    rw [step_comm, step_mem_half i c h, step_mem_half i c h]
    exact p.property.2⟩

/-- The link of a cut square on the left side. -/
def CutSquare.side (p : CutSquare (L := L) i c) : HalfLink i c :=
  if h : p.val.1 ∈ halfTorus i c then
    mkLink i c p.val.1 (otherDir i p.val.2) h
      ((step_mem_half i c (otherDir_ne p.property.1) _).2 h) else
    mkLink i c (torusStep i p.val.1) (otherDir i p.val.2)
      (by_contra fun h1 ↦ p.property.2 ⟨fun h2 ↦ absurd h2 h1, fun h2 ↦ absurd h2 h⟩)
      ((step_mem_half i c (otherDir_ne p.property.1) _).2
        (by_contra fun h1 ↦ p.property.2 ⟨fun h2 ↦ absurd h2 h1, fun h2 ↦ absurd h2 h⟩))

theorem CutSquare.side_flip (p : CutSquare (L := L) i c) (hL : 2 ∣ L) :
    (torusReflection i c hL).flip p.side = false := by
  have h := otherDir_ne p.property.1
  rw [CutSquare.side]
  split_ifs <;> exact decide_eq_false h

end Classification

/-! ### The squares in the two halves -/

private theorem sum_kron {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kron_sum {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

section Halves

set_option synthInstance.maxSize 1024

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {r : ℝ}
  [Fintype {k // ev k ≤ r}] {d L : ℕ} [NeZero L] {i : Fin d} {c : ZMod L} (hL : 2 ∣ L)

variable (b ev r) in
/-- A square with the links `l`, in both orientations, on the left half. -/
def linksBox (l₁ l₂ l₃ l₄ : HalfLink (L := L) i c) :
    Matrix ((HalfVertex i c → Finset n) × (HalfLink i c → {k // ev k ≤ r}))
      ((HalfVertex i c → Finset n) × (HalfLink i c → {k // ev k ≤ r})) ℂ :=
  loopBox b ev r (HalfVertex i c) l₁ l₂ l₃ l₄ + loopBox b ev r (HalfVertex i c) l₄ l₃ l₂ l₁

variable (b ev r) in
/-- The mirror image of a square of the left half, on the right half. -/
def mirrorSquare (p : HalfSquare (L := L) i c) :
    Matrix ((HalfVertex i c → Finset n) × (HalfLink i c → {k // ev k ≤ r}))
      ((HalfVertex i c → Finset n) × (HalfLink i c → {k // ev k ≤ r})) ℂ :=
  if p.val.2.val.1 = i then linksBox b ev r (p.link 0) (p.link 3) (p.link 2) (p.link 1) else
    if p.val.2.val.2 = i then linksBox b ev r (p.link 2) (p.link 1) (p.link 0) (p.link 3) else
      linksBox b ev r (p.link 0) (p.link 1) (p.link 2) (p.link 3)

/-- **A square of the left half.** -/
theorem halves_square_left (p : HalfSquare (L := L) i c) :
    (torusReflection i c hL).halves (squareSum b ev r (hypercubicSquares L d p.val)) =
      linksBox b ev r (p.link 0) (p.link 1) (p.link 2) (p.link 3) ⊗ₖ 1 := by
  rw [squareSum_hypercubicSquares, map_add, linksBox, add_kronecker]
  exact congrArg₂ (· + ·)
    (halves_loopBox_left (torusReflection i c hL) (p.link 0) (p.link 1) (p.link 2) (p.link 3))
    (halves_loopBox_left (torusReflection i c hL) (p.link 3) (p.link 2) (p.link 1) (p.link 0))

/-- **A square of the right half.** -/
theorem halves_square_right (p : HalfSquare (L := L) i c) :
    (torusReflection i c hL).halves
        (squareSum b ev r (hypercubicSquares L d (reflectCell i c (squareExt i) p.val))) =
      1 ⊗ₖ (1 ⊗ₖ mirrorSquare b ev r p) := by
  -- squares in terms of the mirror images of links
  have key : ∀ (q : (Fin d → ZMod L) × Plane d) (l₁ l₂ l₃ l₄ : HalfLink (L := L) i c),
      reflectCell i c (· = i) l₁.val = (q.1, q.2.val.1) →
      reflectCell i c (· = i) l₂.val = (torusStep q.2.val.1 q.1, q.2.val.2) →
      reflectCell i c (· = i) l₃.val = (torusStep q.2.val.2 q.1, q.2.val.1) →
      reflectCell i c (· = i) l₄.val = (q.1, q.2.val.2) →
      (torusReflection i c hL).halves (squareSum b ev r (hypercubicSquares L d q)) =
        1 ⊗ₖ (1 ⊗ₖ linksBox b ev r l₁ l₂ l₃ l₄) := by
    intro q l₁ l₂ l₃ l₄ h1 h2 h3 h4
    rw [squareSum_hypercubicSquares, map_add, linksBox, kronecker_add, kronecker_add, ← h1, ← h2,
      ← h3, ← h4]
    exact congrArg₂ (· + ·) (halves_loopBox_right (torusReflection i c hL) l₁ l₂ l₃ l₄)
      (halves_loopBox_right (torusReflection i c hL) l₄ l₃ l₂ l₁)
  have hne := p.val.2.property.ne
  rw [mirrorSquare]
  split_ifs with hμ hν
  · have hν : p.val.2.val.2 ≠ i := fun h ↦ hne (hμ.trans h.symm)
    have hext : squareExt i p.val.2 := .inl hμ
    refine key _ _ _ _ _ ?_ ?_ ?_ ?_
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, hν, reflect_step_same]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, step_comm i,
        reflect_step_ne i c hν]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, hν]
  · have hext : squareExt i p.val.2 := .inr hν
    refine key _ _ _ _ _ ?_ ?_ ?_ ?_
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, hν]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hν, step_comm i,
        reflect_step_ne i c hμ]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, hν, reflect_step_same]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hν]
  · have hext : ¬squareExt i p.val.2 := fun h ↦ h.elim hμ hν
    refine key _ _ _ _ _ ?_ ?_ ?_ ?_
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hν, reflect_step_ne i c hμ]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hμ, reflect_step_ne i c hν]
    · simp [reflectCell, HalfSquare.link, mkLink, hext, hν]

/-- **A square through the cut.** -/
theorem halves_square_cut (hL4 : 2 < L) (p : CutSquare (L := L) i c) :
    (torusReflection i c hL).halves (squareSum b ev r (hypercubicSquares L d p.val)) =
      ∑ τ, squareBox b ev r (HalfVertex i c) (torusReflection i c hL).dir p.side p.near p.far
        τ := by
  set o := otherDir i p.val.2 with ho
  have hoi : o ≠ i := otherDir_ne p.property.1
  -- the square in terms of the direction `i` and the other one
  have h1 : squareSum b ev r (hypercubicSquares L d p.val) =
      loopBox b ev r (Fin d → ZMod L) (p.val.1, i) (torusStep i p.val.1, o)
          (torusStep o p.val.1, i) (p.val.1, o) +
        loopBox b ev r (Fin d → ZMod L) (p.val.1, o) (torusStep o p.val.1, i)
          (torusStep i p.val.1, o) (p.val.1, i) := by
    rw [squareSum_hypercubicSquares]
    by_cases hμ : p.val.2.val.1 = i
    · have h2 : o = p.val.2.val.2 := by rw [ho, otherDir, ite_eq_left hμ]
      rw [h2, hμ]
    · have h2 : o = p.val.2.val.1 := by rw [ho, otherDir, ite_eq_right hμ]
      have h3 : p.val.2.val.2 = i := p.property.1.resolve_left hμ
      rw [h2, h3, add_comm]
  have h2 := step_eq_reflect i c hL p.property.2
  have hnf : (p.near.val.1 ∈ halfTorus i c ↔ p.val.1 ∈ halfTorus i c) ∧
      (p.far.val.1 ∈ halfTorus i c ↔ p.val.1 ∈ halfTorus i c) :=
    ⟨Iff.rfl, step_mem_half i c hoi _⟩
  rw [h1]
  by_cases hx : p.val.1 ∈ halfTorus i c
  · have hdir : ∀ q : CutLink (L := L) i c, (q.val.1 ∈ halfTorus i c) →
        (torusReflection i c hL).dir q = false := fun q hq ↦ by
      simp [torusReflection, hq]
    have hs : p.side.val = (p.val.1, o) := by simp [CutSquare.side, hx, mkLink, ho]
    have hs' : reflectCell i c (· = i) p.side.val = (torusStep i p.val.1, o) := by
      rw [hs, h2]
      simp [reflectCell, hoi]
    rw [← halves_loopBox_cut (torusReflection i c hL) (hdir _ (hnf.1.2 hx)) (hdir _ (hnf.2.2 hx))
      p.side]
    refine congrArg _ ?_
    rw [← hs, ← hs']
    rfl
  · have hdir : ∀ q : CutLink (L := L) i c, (q.val.1 ∉ halfTorus i c) →
        (torusReflection i c hL).dir q = true := fun q hq ↦ by
      simp [torusReflection, hq]
    have hs : p.side.val = (torusStep i p.val.1, o) := by simp [CutSquare.side, hx, mkLink, ho]
    have hs' : reflectCell i c (· = i) p.side.val = (p.val.1, o) := by
      rw [hs, h2]
      simp [reflectCell, hoi, reflectVertex_reflectVertex]
    have hne : p.near ≠ p.far := fun h ↦ by
      have h3 : p.val.1 = torusStep o p.val.1 := congrArg (fun q ↦ q.val.1) h
      have h4 := congrFun h3 o
      simp only [torusStep, Pi.add_apply, Pi.single_eq_same] at h4
      have : Fact (1 < L) := ⟨by omega⟩
      exact one_ne_zero (left_eq_add.1 h4)
    rw [← halves_loopBox_cut_dir (torusReflection i c hL) (hdir _ (fun h ↦ hx (hnf.1.1 h)))
      (hdir _ (fun h ↦ hx (hnf.2.1 h))) hne p.side]
    refine congrArg _ ?_
    rw [← hs, ← hs']
    rfl

variable {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

omit [NeZero L] in
/-- The four links of a square are different. -/
theorem HalfSquare.link_ne (hL1 : 1 < L) (p : HalfSquare (L := L) i c) :
    p.link 0 ≠ p.link 1 ∧ p.link 0 ≠ p.link 2 ∧ p.link 0 ≠ p.link 3 ∧ p.link 1 ≠ p.link 2 ∧
      p.link 1 ≠ p.link 3 ∧ p.link 2 ≠ p.link 3 := by
  have : Fact (1 < L) := ⟨hL1⟩
  have hne := p.val.2.property.ne
  have hstep : ∀ (ν : Fin d) (x : Fin d → ZMod L), x ≠ torusStep ν x := fun ν x h ↦ by
    have h4 := congrFun h ν
    simp only [torusStep, Pi.add_apply, Pi.single_eq_same] at h4
    exact one_ne_zero (left_eq_add.1 h4)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h1 := congrArg Subtype.val h <;>
    simp only [HalfSquare.link, mkLink, Matrix.cons_val, Prod.mk.injEq] at h1
  · exact hne h1.2
  · exact hstep _ _ h1.1
  · exact hne h1.2
  · exact hne h1.2.symm
  · exact hstep _ _ h1.1.symm
  · exact hne h1.2

/-- The reflection of the half reverses the links in the direction `i`. -/
theorem HalfSquare.flip_link (p : HalfSquare (L := L) i c) :
    (torusReflection i c hL).flip (p.link 0) = decide (p.val.2.val.1 = i) ∧
      (torusReflection i c hL).flip (p.link 1) = decide (p.val.2.val.2 = i) ∧
      (torusReflection i c hL).flip (p.link 2) = decide (p.val.2.val.1 = i) ∧
      (torusReflection i c hL).flip (p.link 3) = decide (p.val.2.val.2 = i) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hTh hev in
/-- **The mirror image of a square of the left half.** -/
theorem isReflected_mirrorSquare (hL1 : 1 < L) {rk : HalfVertex i c → ℕ} {ζ : HalfVertex i c → ℂ}
    (p : HalfSquare (L := L) i c) :
    IsReflected (mirrorHalfPhase b hU ev r rk (torusReflection i c hL).flip ζ)
      (linksBox b ev r (p.link 0) (p.link 1) (p.link 2) (p.link 3)) (mirrorSquare b ev r p) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := p.link_ne hL1
  obtain ⟨f0, f1, f2, f3⟩ := p.flip_link hL
  have hne := p.val.2.property.ne
  rw [mirrorSquare]
  split_ifs with hμ hν
  · have hν : p.val.2.val.2 ≠ i := fun h ↦ hne (hμ.trans h.symm)
    rw [decide_eq_true hμ] at f0 f2
    rw [decide_eq_false hν] at f1 f3
    exact (isReflected_loopBox_of_flip hT hTh hev f0 f1 f2 f3 h12 h13 h23).add
      (isReflected_loopBox_of_flip' hT hTh hev f3 f2 f1 f0 h23.symm h13.symm h12.symm)
  · rw [decide_eq_false hμ] at f0 f2
    rw [decide_eq_true hν] at f1 f3
    exact (isReflected_loopBox_of_flip' hT hTh hev f0 f1 f2 f3 h01 h02 h12).add
      (isReflected_loopBox_of_flip hT hTh hev f3 f2 f1 f0 h12.symm h02.symm h01.symm)
  · rw [decide_eq_false hμ] at f0 f2
    rw [decide_eq_false hν] at f1 f3
    have h1 := (isReflected_loopBox_of_parallel (V := HalfVertex i c) (hU := hU) (rk := rk) (r := r)
      (ζ := ζ) hT hTh hev f0 f1 f2 f3 h01 h02 h03 h12 h13 h23).add
        (isReflected_loopBox_of_parallel (V := HalfVertex i c) (hU := hU) (rk := rk) (r := r)
          (ζ := ζ) hT hTh hev f3 f2 f1 f0 h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm)
    unfold linksBox
    rwa [add_comm (loopBox b ev r (HalfVertex i c) (p.link 3) (p.link 2) (p.link 1) (p.link 0))
      (loopBox b ev r (HalfVertex i c) (p.link 0) (p.link 1) (p.link 2) (p.link 3))] at h1

include hT hTh hev in
/-- **The squares of the torus have the form that reflection positivity needs.** -/
theorem hasReflectedSquares_torus (hL4 : 2 < L) (rk : (Fin d → ZMod L) → ℕ)
    (ζ : HalfVertex i c → ℂ) :
    HasReflectedSquares (torusReflection i c hL) b hU ev (hypercubicSquares L d) rk ζ
      (Q := CutSquare i c) (fun p ↦ p.side) (fun p ↦ p.near) fun p ↦ p.far := by
  intro r _
  refine ⟨∑ p : HalfSquare (L := L) i c,
      linksBox b ev r (p.link 0) (p.link 1) (p.link 2) (p.link 3),
    ∑ p : HalfSquare (L := L) i c, mirrorSquare b ev r p, ?_, ?_, ?_⟩
  · rw [← (cellEquiv i c (squareExt i) hL).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
      map_add, map_add, map_sum, map_sum, map_sum]
    have h1 : ∀ p : HalfSquare (L := L) i c, (torusReflection i c hL).halves (squareSum b ev r
        (hypercubicSquares L d (cellEquiv i c (squareExt i) hL (.inl p)))) =
          linksBox b ev r (p.link 0) (p.link 1) (p.link 2) (p.link 3) ⊗ₖ 1 :=
      fun p ↦ halves_square_left hL p
    have h2 : ∀ p : HalfSquare (L := L) i c, (torusReflection i c hL).halves (squareSum b ev r
        (hypercubicSquares L d (cellEquiv i c (squareExt i) hL (.inr (.inr p))))) =
          1 ⊗ₖ (1 ⊗ₖ mirrorSquare b ev r p) :=
      fun p ↦ halves_square_right hL p
    have h3 : ∀ p : CutSquare (L := L) i c, (torusReflection i c hL).halves (squareSum b ev r
        (hypercubicSquares L d (cellEquiv i c (squareExt i) hL (.inr (.inl p))))) =
          ∑ τ, squareBox b ev r (HalfVertex i c) (torusReflection i c hL).dir p.side p.near p.far
            τ :=
      fun p ↦ halves_square_cut hL hL4 p
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_congr rfl fun p _ ↦ h2 p,
      Finset.sum_congr rfl fun p _ ↦ h3 p, sum_kron, kron_sum, kron_sum, add_assoc,
      add_comm (∑ p : CutSquare (L := L) i c, _)]
  · exact .sum _ fun p _ ↦ isReflected_mirrorSquare hL hT hTh hev (by omega) p
  · exact Commute.sum_right _ _ _ fun p _ ↦
      (commute_parity_loopBox _ _ _ _).add_right (commute_parity_loopBox _ _ _ _)

end Halves

end YangMills

end LGT

end
