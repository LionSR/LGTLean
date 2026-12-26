/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cycles and surfaces in a box of the cubic lattice

Chains modulo two on the links and the plaquettes of the lattice `ℤ³`. A link is given by its first
vertex and its direction, a plaquette by its lowest vertex and its normal direction. A box is a
product of three intervals.

* `LGT.Box.exists_boundary_eq`: **a cycle in a box is the boundary of a surface in the same box.**
* `LGT.Box.exists_volume_eq`: **a closed surface in a box is the boundary of a volume in the same
  box.**
* `LGT.Box.exists_volume_interior`: a surface whose boundary is in the surface of the box can be
  changed by a volume such that it is in the surface of the box.

The proofs push a chain down in one direction after the other. The statements mention no gauge
theory; the file moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT

namespace Box

/-- The coefficients. -/
local notation "𝔽" => ZMod 2

/-- A chain of links: the coefficients of the links in the three directions. -/
@[ext] structure Links where
  x : ℤ → ℤ → ℤ → 𝔽
  y : ℤ → ℤ → ℤ → 𝔽
  z : ℤ → ℤ → ℤ → 𝔽

/-- A chain of plaquettes: `yz` has the normal direction `x`, and so on. -/
@[ext] structure Plaquettes where
  yz : ℤ → ℤ → ℤ → 𝔽
  xz : ℤ → ℤ → ℤ → 𝔽
  xy : ℤ → ℤ → ℤ → 𝔽

/-- The boundary of a chain of plaquettes. -/
def boundary (S : Plaquettes) : Links where
  x i j l := S.xy i j l + S.xy i (j - 1) l + S.xz i j l + S.xz i j (l - 1)
  y i j l := S.xy i j l + S.xy (i - 1) j l + S.yz i j l + S.yz i j (l - 1)
  z i j l := S.xz i j l + S.xz (i - 1) j l + S.yz i j l + S.yz i (j - 1) l

/-- The surface of a chain of cubes. -/
def surface (V : ℤ → ℤ → ℤ → 𝔽) : Plaquettes where
  yz i j l := V i j l + V (i - 1) j l
  xz i j l := V i j l + V i (j - 1) l
  xy i j l := V i j l + V i j (l - 1)

/-- A chain of links is a cycle if its boundary vanishes at every vertex. -/
def IsCycle (Γ : Links) : Prop := ∀ i j l,
  Γ.x i j l + Γ.x (i - 1) j l + Γ.y i j l + Γ.y i (j - 1) l + Γ.z i j l + Γ.z i j (l - 1) = 0

/-- A box, the product of the intervals `[a, a']`, `[b, b']` and `[c, c']`. -/
structure Region where
  a : ℤ
  a' : ℤ
  b : ℤ
  b' : ℤ
  c : ℤ
  c' : ℤ

variable (B : Region)

/-- The chain only has links of the box. -/
structure Links.On (Γ : Links) : Prop where
  x : ∀ i j l, Γ.x i j l ≠ 0 →
    (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j ≤ B.b') ∧ B.c ≤ l ∧ l ≤ B.c'
  y : ∀ i j l, Γ.y i j l ≠ 0 →
    (B.a ≤ i ∧ i ≤ B.a') ∧ (B.b ≤ j ∧ j < B.b') ∧ B.c ≤ l ∧ l ≤ B.c'
  z : ∀ i j l, Γ.z i j l ≠ 0 →
    (B.a ≤ i ∧ i ≤ B.a') ∧ (B.b ≤ j ∧ j ≤ B.b') ∧ B.c ≤ l ∧ l < B.c'

/-- The chain only has plaquettes of the box. -/
structure Plaquettes.On (S : Plaquettes) : Prop where
  yz : ∀ i j l, S.yz i j l ≠ 0 →
    (B.a ≤ i ∧ i ≤ B.a') ∧ (B.b ≤ j ∧ j < B.b') ∧ B.c ≤ l ∧ l < B.c'
  xz : ∀ i j l, S.xz i j l ≠ 0 →
    (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j ≤ B.b') ∧ B.c ≤ l ∧ l < B.c'
  xy : ∀ i j l, S.xy i j l ≠ 0 →
    (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j < B.b') ∧ B.c ≤ l ∧ l ≤ B.c'

/-- The chain only has cubes of the box. -/
def CubesOn (V : ℤ → ℤ → ℤ → 𝔽) : Prop := ∀ i j l, V i j l ≠ 0 →
  (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j < B.b') ∧ B.c ≤ l ∧ l < B.c'

theorem two_eq_zero' (u : 𝔽) : u + u = 0 := by revert u; decide

/-- The sum of the values above `l`. -/
def above (f : ℤ → 𝔽) (n l : ℤ) : 𝔽 := ∑ t ∈ Ioc l n, f t

/-- The differences of the sums above are the values. -/
theorem above_add_above {f : ℤ → 𝔽} {n l : ℤ} (hf : ∀ t, n < t → f t = 0) :
    above f n l + above f n (l - 1) = f l := by
  by_cases h : l ≤ n
  · have h1 : Ioc (l - 1) n = insert l (Ioc l n) := by
      ext t
      simp only [mem_Ioc, mem_insert]
      omega
    rw [above, above, h1, sum_insert (by simp), add_left_comm, two_eq_zero', add_zero]
  · rw [above, above, Ioc_eq_empty (by omega), Ioc_eq_empty (by omega), hf l (by omega)]
    rfl

theorem above_ne_zero {f : ℤ → 𝔽} {n l : ℤ} (h : above f n l ≠ 0) :
    ∃ t, l < t ∧ t ≤ n ∧ f t ≠ 0 := by
  obtain ⟨t, ht, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, (mem_Ioc.1 ht).1, (mem_Ioc.1 ht).2, h1⟩

/-- A function that is constant from step to step above `n₀` and vanishes far above is zero. -/
theorem eq_zero_of_steps {f : ℤ → 𝔽} {n₀ n : ℤ} (hf : ∀ t, n < t → f t = 0)
    (h : ∀ t, n₀ < t → f t + f (t - 1) = 0) : ∀ t, n₀ ≤ t → f t = 0 := by
  have key : ∀ (r : ℕ) (t : ℤ), n₀ ≤ t → n < t + r → f t = 0 := fun r ↦ by
    induction r with
    | zero => exact fun t _ ht ↦ hf t (by simpa using ht)
    | succ r ih =>
      intro t ht ht'
      have h1 := h (t + 1) (by omega)
      rw [ih (t + 1) (by omega) (by push_cast at ht'; omega), zero_add,
        show t + 1 - 1 = t by ring] at h1
      exact h1
  intro t ht
  exact key (n - t + 1).toNat t ht (by omega)

/-- The sum of two chains of plaquettes. -/
def Plaquettes.add (S S' : Plaquettes) : Plaquettes := ⟨S.yz + S'.yz, S.xz + S'.xz, S.xy + S'.xy⟩

theorem Plaquettes.On.add {B : Region} {S S' : Plaquettes} (h : S.On B) (h' : S'.On B) :
    (S.add S').On B := by
  refine ⟨fun i j l g ↦ ?_, fun i j l g ↦ ?_, fun i j l g ↦ ?_⟩
  · by_cases h1 : S.yz i j l = 0
    · exact h'.yz i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.yz i j l h1
  · by_cases h1 : S.xz i j l = 0
    · exact h'.xz i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.xz i j l h1
  · by_cases h1 : S.xy i j l = 0
    · exact h'.xy i j l fun h2 ↦ g (by simp [Plaquettes.add, h1, h2])
    · exact h.xy i j l h1

/-- The boundary of a surface is a cycle. -/
theorem isCycle_boundary (S : Plaquettes) : IsCycle (boundary S) := fun i j l ↦ by
  simp only [boundary]
  have h : (2 : 𝔽) = 0 := rfl
  ring_nf
  simp only [h, mul_zero, add_zero]

/-- The surface of a volume is closed. -/
theorem boundary_surface (V : ℤ → ℤ → ℤ → 𝔽) (i j l : ℤ) : (boundary (surface V)).x i j l = 0 ∧
    (boundary (surface V)).y i j l = 0 ∧ (boundary (surface V)).z i j l = 0 := by
  simp only [boundary, surface]
  have h : (2 : 𝔽) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · ring_nf
    simp only [h, mul_zero, add_zero]

variable {B}

theorem ne_zero_of_add {u v : 𝔽} (h : u + v ≠ 0) : u ≠ 0 ∨ v ≠ 0 := by revert u v; decide

/-- The boundary of a chain in a box is in the box. -/
theorem Plaquettes.On.boundary {S : Plaquettes} (h : S.On B) : (Box.boundary S).On B := by
  refine ⟨fun i j l g ↦ ?_, fun i j l g ↦ ?_, fun i j l g ↦ ?_⟩
  · rcases ne_zero_of_add g with g | g
    · rcases ne_zero_of_add g with g | g
      · rcases ne_zero_of_add g with g | g
        · have := h.xy _ _ _ g; omega
        · have := h.xy _ _ _ g; omega
      · have := h.xz _ _ _ g; omega
    · have := h.xz _ _ _ g; omega
  · rcases ne_zero_of_add g with g | g
    · rcases ne_zero_of_add g with g | g
      · rcases ne_zero_of_add g with g | g
        · have := h.xy _ _ _ g; omega
        · have := h.xy _ _ _ g; omega
      · have := h.yz _ _ _ g; omega
    · have := h.yz _ _ _ g; omega
  · rcases ne_zero_of_add g with g | g
    · rcases ne_zero_of_add g with g | g
      · rcases ne_zero_of_add g with g | g
        · have := h.xz _ _ _ g; omega
        · have := h.xz _ _ _ g; omega
      · have := h.yz _ _ _ g; omega
    · have := h.yz _ _ _ g; omega

/-- The first step: the chain of plaquettes below the horizontal links above the lowest level. -/
def curtain (Γ : Links) (c c' : ℤ) : Plaquettes where
  yz i j l := if c ≤ l then above (Γ.y i j) c' l else 0
  xz i j l := if c ≤ l then above (Γ.x i j) c' l else 0
  xy _ _ _ := 0

/-- The second step: the horizontal plaquettes in the lowest level. -/
def floor (g : ℤ → ℤ → 𝔽) (b b' c : ℤ) : Plaquettes where
  yz _ _ _ := 0
  xz _ _ _ := 0
  xy i j l := if l = c ∧ b ≤ j then above (g i) b' j else 0

/-- **A cycle in a box is the boundary of a surface in the same box.** -/
theorem exists_boundary_eq {Γ : Links} (hΓ : Γ.On B) (hc : IsCycle Γ) :
    ∃ S : Plaquettes, S.On B ∧ boundary S = Γ := by
  have hx0 : ∀ i j t, B.c' < t → Γ.x i j t = 0 := fun i j t ht ↦ by
    by_contra h
    have := (hΓ.x i j t h).2.2
    omega
  have hy0 : ∀ i j t, B.c' < t → Γ.y i j t = 0 := fun i j t ht ↦ by
    by_contra h
    have := (hΓ.y i j t h).2.2
    omega
  set S₁ := curtain Γ B.c B.c' with hS₁
  have on₁ : S₁.On B := by
    refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ (h rfl).elim⟩
    · by_cases hl : B.c ≤ l
      · obtain ⟨t, h1, h2, h3⟩ := above_ne_zero ((ite_eq_left hl).symm.trans_ne h)
        have := hΓ.y i j t h3
        omega
      · exact (h (ite_eq_right hl)).elim
    · by_cases hl : B.c ≤ l
      · obtain ⟨t, h1, h2, h3⟩ := above_ne_zero ((ite_eq_left hl).symm.trans_ne h)
        have := hΓ.x i j t h3
        omega
      · exact (h (ite_eq_right hl)).elim
  -- the rest in the lowest level
  set g : ℤ → ℤ → 𝔽 := fun i j ↦ Γ.x i j B.c + S₁.xz i j B.c with hg
  have hg0 : ∀ i j, g i j ≠ 0 → (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j ≤ B.b') ∧ B.c ≤ B.c' :=
    fun i j h ↦ by
      by_cases h1 : Γ.x i j B.c = 0
      · have := on₁.xz i j B.c fun h2 ↦ h (by rw [hg]; dsimp only; rw [h1, h2, add_zero])
        omega
      · have := hΓ.x i j _ h1
        omega
  set S₂ := floor g B.b B.b' B.c with hS₂
  have on₂ : S₂.On B := by
    refine ⟨fun i j l h ↦ (h rfl).elim, fun i j l h ↦ (h rfl).elim, fun i j l h ↦ ?_⟩
    by_cases hl : l = B.c ∧ B.b ≤ j
    · obtain ⟨t, h1, h2, h3⟩ := above_ne_zero ((ite_eq_left hl).symm.trans_ne h)
      have := hg0 i t h3
      omega
    · exact (h (ite_eq_right hl)).elim
  refine ⟨S₁.add S₂, on₁.add on₂, ?_⟩
  -- the difference is a cycle, and zero by the steps
  let R : Links := ⟨fun i j l ↦ Γ.x i j l + (boundary (S₁.add S₂)).x i j l,
    fun i j l ↦ Γ.y i j l + (boundary (S₁.add S₂)).y i j l,
    fun i j l ↦ Γ.z i j l + (boundary (S₁.add S₂)).z i j l⟩
  have hR : IsCycle R := fun i j l ↦ by
    have h1 := hc i j l
    have h2 := isCycle_boundary (S₁.add S₂) i j l
    dsimp only [R]
    linear_combination h1 + h2
  have onR : R.On B := by
    have h1 := (on₁.add on₂).boundary
    refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ ?_⟩
    · exact (ne_zero_of_add h).elim (hΓ.x i j l) (h1.x i j l)
    · exact (ne_zero_of_add h).elim (hΓ.y i j l) (h1.y i j l)
    · exact (ne_zero_of_add h).elim (hΓ.z i j l) (h1.z i j l)
  have hRx : ∀ i j l, l ≠ B.c ∨ j ≠ B.b → R.x i j l = 0 := fun i j l hl ↦ by
    by_contra h
    have h1 := onR.x i j l h
    refine h ?_
    change Γ.x i j l + (0 + S₂.xy i j l + (0 + S₂.xy i (j - 1) l) + (S₁.xz i j l + 0) +
      (S₁.xz i j (l - 1) + 0)) = 0
    by_cases hc' : l = B.c
    · have hj : B.b < j := by omega
      have e1 : S₂.xy i j l = above (g i) B.b' j := ite_eq_left ⟨hc', hj.le⟩
      have e2 : S₂.xy i (j - 1) l = above (g i) B.b' (j - 1) := ite_eq_left ⟨hc', by omega⟩
      have e3 : S₁.xz i j (l - 1) = 0 := ite_eq_right (by omega)
      have h2 := above_add_above (f := g i) (n := B.b') (l := j) fun t ht ↦ by
        by_contra h
        have := hg0 i t h
        omega
      have h3 : g i j = Γ.x i j l + S₁.xz i j l := by rw [hc']
      rw [e1, e2, e3]
      have h4 := two_eq_zero' (g i j)
      linear_combination h2 + h4 - h3
    · have e1 : S₂.xy i j l = 0 := ite_eq_right fun h ↦ hc' h.1
      have e2 : S₂.xy i (j - 1) l = 0 := ite_eq_right fun h ↦ hc' h.1
      have e3 : S₁.xz i j l = above (Γ.x i j) B.c' l := ite_eq_left (by omega)
      have e4 : S₁.xz i j (l - 1) = above (Γ.x i j) B.c' (l - 1) := ite_eq_left (by omega)
      rw [e1, e2, e3, e4]
      linear_combination above_add_above (l := l) (hx0 i j) + two_eq_zero' (Γ.x i j l)
  have hRy' : ∀ i j l, l ≠ B.c → R.y i j l = 0 := fun i j l hl ↦ by
    by_contra h
    have h1 := onR.y i j l h
    refine h ?_
    change Γ.y i j l + (0 + S₂.xy i j l + (0 + S₂.xy (i - 1) j l) + (S₁.yz i j l + 0) +
      (S₁.yz i j (l - 1) + 0)) = 0
    have e1 : S₂.xy i j l = 0 := ite_eq_right fun h ↦ hl h.1
    have e2 : S₂.xy (i - 1) j l = 0 := ite_eq_right fun h ↦ hl h.1
    have e3 : S₁.yz i j l = above (Γ.y i j) B.c' l := ite_eq_left (by omega)
    have e4 : S₁.yz i j (l - 1) = above (Γ.y i j) B.c' (l - 1) := ite_eq_left (by omega)
    rw [e1, e2, e3, e4]
    linear_combination above_add_above (l := l) (hy0 i j) + two_eq_zero' (Γ.y i j l)
  have hRz : ∀ i j l, R.z i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := R.z i j) (n₀ := B.c) (n := B.c') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) l (onR.z i j l h).2.2.1)
    · by_contra h
      have := onR.z i j t h
      omega
    · have h1 := hR i j t
      rwa [hRx i j t (.inl ht.ne'), hRx (i - 1) j t (.inl ht.ne'), hRy' i j t ht.ne',
        hRy' i (j - 1) t ht.ne', add_zero, add_zero, add_zero, zero_add] at h1
  have hRy : ∀ i j l, R.y i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := fun j ↦ R.y i j l) (n₀ := B.b) (n := B.b') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) j (onR.y i j l h).2.1.1)
    · by_contra h
      have := onR.y i t l h
      omega
    · have h1 := hR i t l
      rwa [hRx i t l (.inr ht.ne'), hRx (i - 1) t l (.inr ht.ne'), hRz, hRz, add_zero, add_zero,
        add_zero, zero_add] at h1
  have hRx' : ∀ i j l, R.x i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := fun i ↦ R.x i j l) (n₀ := B.a) (n := B.a') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) i (onR.x i j l h).1.1)
    · by_contra h
      have := onR.x t j l h
      omega
    · have h1 := hR t j l
      rwa [hRy, hRy, hRz, hRz, add_zero, add_zero, add_zero, add_zero] at h1
  have key : ∀ {u v : 𝔽}, u + v = 0 → v = u := fun {u v} ↦ by revert u v; decide
  refine Links.ext ?_ ?_ ?_ <;> funext i j l
  exacts [key (hRx' i j l), key (hRy i j l), key (hRz i j l)]

/-- **A closed surface in a box is the boundary of a volume in the same box.** -/
theorem exists_volume_eq {S : Plaquettes} (hS : S.On B) (hc : boundary S = ⟨0, 0, 0⟩) :
    ∃ V : ℤ → ℤ → ℤ → 𝔽, CubesOn B V ∧ surface V = S := by
  have hx : ∀ i j l, S.xy i j l + S.xy i (j - 1) l + S.xz i j l + S.xz i j (l - 1) = 0 :=
    fun i j l ↦ congrFun (congrFun (congrFun (congrArg Links.x hc) i) j) l
  have hy : ∀ i j l, S.xy i j l + S.xy (i - 1) j l + S.yz i j l + S.yz i j (l - 1) = 0 :=
    fun i j l ↦ congrFun (congrFun (congrFun (congrArg Links.y hc) i) j) l
  let V : ℤ → ℤ → ℤ → 𝔽 := fun i j l ↦ if B.c ≤ l then above (S.xy i j) B.c' l else 0
  have onV : CubesOn B V := fun i j l h ↦ by
    by_cases hl : B.c ≤ l
    · obtain ⟨t, h1, h2, h3⟩ := above_ne_zero ((ite_eq_left hl).symm.trans_ne h)
      have := hS.xy i j t h3
      omega
    · exact (h (ite_eq_right hl)).elim
  have hV : (surface V).On B := by
    refine ⟨fun i j l g ↦ ?_, fun i j l g ↦ ?_, fun i j l g ↦ ?_⟩ <;>
    · rcases ne_zero_of_add g with g | g <;> have := onV _ _ _ g <;> omega
  refine ⟨V, onV, ?_⟩
  let R : Plaquettes := S.add (surface V)
  have onR : R.On B := hS.add hV
  have hRx : ∀ i j l, R.xy i j l + R.xy i (j - 1) l + R.xz i j l + R.xz i j (l - 1) = 0 :=
    fun i j l ↦ by
      have h2 := (boundary_surface V i j l).1
      dsimp only [boundary] at h2
      dsimp only [R, Plaquettes.add, Pi.add_apply]
      linear_combination hx i j l + h2
  have hRy : ∀ i j l, R.xy i j l + R.xy (i - 1) j l + R.yz i j l + R.yz i j (l - 1) = 0 :=
    fun i j l ↦ by
      have h2 := (boundary_surface V i j l).2.1
      dsimp only [boundary] at h2
      dsimp only [R, Plaquettes.add, Pi.add_apply]
      linear_combination hy i j l + h2
  have h1 : ∀ i j l, l ≠ B.c → R.xy i j l = 0 := fun i j l hl ↦ by
    by_contra h
    have h1 := onR.xy i j l h
    refine h ?_
    change S.xy i j l + (V i j l + V i j (l - 1)) = 0
    have e3 : V i j l = above (S.xy i j) B.c' l := ite_eq_left (by omega)
    have e4 : V i j (l - 1) = above (S.xy i j) B.c' (l - 1) := ite_eq_left (by omega)
    rw [e3, e4]
    linear_combination two_eq_zero' (S.xy i j l) + above_add_above (f := S.xy i j) (n := B.c')
      (l := l) fun t ht ↦ by
        by_contra h
        have := hS.xy i j t h
        omega
  have h2 : ∀ i j l, R.xz i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := R.xz i j) (n₀ := B.c) (n := B.c') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) l (onR.xz i j l h).2.2.1)
    · by_contra h
      have := onR.xz i j t h
      omega
    · have h2 := hRx i j t
      rwa [h1 _ _ t ht.ne', h1 _ _ t ht.ne', add_zero, zero_add] at h2
  have h3 : ∀ i j l, R.yz i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := R.yz i j) (n₀ := B.c) (n := B.c') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) l (onR.yz i j l h).2.2.1)
    · by_contra h
      have := onR.yz i j t h
      omega
    · have h2 := hRy i j t
      rwa [h1 _ _ t ht.ne', h1 _ _ t ht.ne', add_zero, zero_add] at h2
  have h4 : ∀ i j l, R.xy i j l = 0 := fun i j l ↦ by
    by_contra h
    refine h (eq_zero_of_steps (f := fun j ↦ R.xy i j l) (n₀ := B.b) (n := B.b') (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) j (onR.xy i j l h).2.1.1)
    · by_contra h
      have := onR.xy i t l h
      omega
    · have h5 := hRx i t l
      rwa [h2, h2, add_zero, add_zero] at h5
  have key : ∀ {u v : 𝔽}, u + v = 0 → v = u := fun {u v} ↦ by revert u v; decide
  refine Plaquettes.ext ?_ ?_ ?_ <;> funext i j l
  exacts [key (h3 i j l), key (h2 i j l), key (h4 i j l)]

/-- The sum of the values above `n` up to `l`. -/
def upTo (f : ℤ → 𝔽) (n l : ℤ) : 𝔽 := ∑ t ∈ Ioc n l, f t

theorem upTo_self (f : ℤ → 𝔽) (n : ℤ) : upTo f n n = 0 := by rw [upTo, Ioc_self, sum_empty]

theorem upTo_add_upTo {f : ℤ → 𝔽} {n l : ℤ} (h : n < l) :
    upTo f n l + upTo f n (l - 1) = f l := by
  have h1 : Ioc n l = insert l (Ioc n (l - 1)) := by
    ext t
    simp only [mem_Ioc, mem_insert]
    omega
  rw [upTo, upTo, h1, sum_insert (by simp), add_assoc, two_eq_zero', add_zero]

/-- A function that is constant from step to step and vanishes in the beginning is zero. -/
theorem eq_zero_of_steps_up {f : ℤ → 𝔽} {n m : ℤ} (h0 : f n = 0)
    (h : ∀ t, n < t → t ≤ m → f t + f (t - 1) = 0) (t : ℤ) (ht : n ≤ t) : t ≤ m → f t = 0 := by
  obtain ⟨r, rfl⟩ := Int.le.dest ht
  induction r with
  | zero => exact fun _ ↦ by simpa using h0
  | succ r ih =>
    intro h1
    have h2 := h (n + (r + 1 : ℕ)) (by omega) h1
    rwa [show n + ((r + 1 : ℕ) : ℤ) - 1 = n + r by omega, ih (by omega) (by omega), add_zero] at h2

/-- **A surface with its boundary in the surface of the box** can be changed by a volume such that
it is in the surface of the box. -/
theorem exists_volume_interior {S : Plaquettes}
    (hx : ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c < l ∧ l < B.c' →
      (boundary S).x i j l = 0)
    (hy : ∀ i j l, B.a < i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c < l ∧ l < B.c' →
      (boundary S).y i j l = 0)
    (hz : ∀ i j l, B.a < i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
      (boundary S).z i j l = 0) :
    ∃ V : ℤ → ℤ → ℤ → 𝔽, CubesOn B V ∧
      (∀ i j l, B.a < i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
        S.yz i j l = (surface V).yz i j l) ∧
      (∀ i j l, B.a ≤ i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
        S.xz i j l = (surface V).xz i j l) ∧
      ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c < l ∧ l < B.c' →
        S.xy i j l = (surface V).xy i j l := by
  let V₀ : ℤ → ℤ → ℤ → 𝔽 := fun i j l ↦ upTo (S.xy i j) B.c l +
    (upTo (fun j ↦ S.xz i j B.c) B.b j + upTo (fun i ↦ S.yz i B.b B.c) B.a i)
  let V : ℤ → ℤ → ℤ → 𝔽 := fun i j l ↦
    if (B.a ≤ i ∧ i < B.a') ∧ (B.b ≤ j ∧ j < B.b') ∧ B.c ≤ l ∧ l < B.c' then V₀ i j l else 0
  have hV : ∀ {i j l}, B.a ≤ i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
      V i j l = V₀ i j l := fun h1 h2 h3 ↦ ite_eq_left ⟨h1, h2, h3⟩
  have key : ∀ {u v : 𝔽}, u + v = 0 → u = v := fun {u v} ↦ by revert u v; decide
  have h2z : ∀ u : 𝔽, u + u = 0 := two_eq_zero'
  have hxy : ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c < l ∧ l < B.c' →
      S.xy i j l + (surface V).xy i j l = 0 := fun i j l h1 h2 h3 ↦ by
    change _ + (V i j l + V i j (l - 1)) = 0
    rw [hV h1 h2 (by omega), hV h1 h2 (by omega)]
    dsimp only [V₀]
    linear_combination upTo_add_upTo (f := S.xy i j) h3.1 + h2z (S.xy i j l) +
      h2z (upTo (fun j ↦ S.xz i j B.c) B.b j + upTo (fun i ↦ S.yz i B.b B.c) B.a i)
  have hxz : ∀ i j l, B.a ≤ i ∧ i < B.a' → B.b < j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
      S.xz i j l + (surface V).xz i j l = 0 := fun i j l h1 h2 h3 ↦ by
    refine eq_zero_of_steps_up (f := fun l ↦ S.xz i j l + (surface V).xz i j l) (n := B.c)
      (m := B.c' - 1) ?_ (fun t ht ht' ↦ ?_) l h3.1 (by omega)
    · change _ + (V i j B.c + V i (j - 1) B.c) = 0
      rw [hV h1 (by omega) (by omega), hV h1 (by omega) (by omega)]
      dsimp only [V₀]
      rw [upTo_self, upTo_self]
      linear_combination upTo_add_upTo (f := fun j ↦ S.xz i j B.c) h2.1 + h2z (S.xz i j B.c) +
        h2z (upTo (fun i ↦ S.yz i B.b B.c) B.a i)
    · have e1 := hx i j t h1 h2 (by omega)
      have e2 := (boundary_surface V i j t).1
      have e3 := hxy i j t h1 (by omega) (by omega)
      have e4 := hxy i (j - 1) t h1 (by omega) (by omega)
      dsimp only [boundary] at e1 e2
      linear_combination e1 + e2 - e3 - e4
  have hyz : ∀ i j l, B.a < i ∧ i < B.a' → B.b ≤ j ∧ j < B.b' → B.c ≤ l ∧ l < B.c' →
      S.yz i j l + (surface V).yz i j l = 0 := fun i j l h1 h2 h3 ↦ by
    refine eq_zero_of_steps_up (f := fun l ↦ S.yz i j l + (surface V).yz i j l) (n := B.c)
      (m := B.c' - 1) ?_ (fun t ht ht' ↦ ?_) l h3.1 (by omega)
    · refine eq_zero_of_steps_up (f := fun j ↦ S.yz i j B.c + (surface V).yz i j B.c) (n := B.b)
        (m := B.b' - 1) ?_ (fun t ht ht' ↦ ?_) j h2.1 (by omega)
      · change _ + (V i B.b B.c + V (i - 1) B.b B.c) = 0
        rw [hV (by omega) (by omega) (by omega), hV (by omega) (by omega) (by omega)]
        dsimp only [V₀]
        rw [upTo_self, upTo_self, upTo_self, upTo_self]
        linear_combination upTo_add_upTo (f := fun i ↦ S.yz i B.b B.c) h1.1 +
          h2z (S.yz i B.b B.c)
      · have e1 := hz i t B.c h1 (by omega) (by omega)
        have e2 := (boundary_surface V i t B.c).2.2
        have e3 := hxz i t B.c (by omega) (by omega) (by omega)
        have e4 := hxz (i - 1) t B.c (by omega) (by omega) (by omega)
        dsimp only [boundary] at e1 e2
        linear_combination e1 + e2 - e3 - e4
    · have e1 := hy i j t h1 h2 (by omega)
      have e2 := (boundary_surface V i j t).2.1
      have e3 := hxy i j t (by omega) h2 (by omega)
      have e4 := hxy (i - 1) j t (by omega) h2 (by omega)
      dsimp only [boundary] at e1 e2
      linear_combination e1 + e2 - e3 - e4
  exact ⟨V, fun i j l h ↦ not_not.1 fun g ↦ h (ite_eq_right g), fun i j l h1 h2 h3 ↦
    key (hyz i j l h1 h2 h3), fun i j l h1 h2 h3 ↦ key (hxz i j l h1 h2 h3),
    fun i j l h1 h2 h3 ↦ key (hxy i j l h1 h2 h3)⟩

end Box

end LGT
