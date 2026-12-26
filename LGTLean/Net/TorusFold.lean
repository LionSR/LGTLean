/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupFold
import LGTLean.Net.KernelTorusOrder

/-!
# The sum over the squares of the torus splits

For a unitary representation `D` of a finite group and `b ≥ 0`, the function
`b Σ_p (tr D(U_p) + tr D(U_p)‾)` of the configurations on the links of the torus `(ℤ/L)^d`, `L`
even, splits for every reflection through the centres of links
(`LGT.GroupFold.splits_squareSum`), as `LGT.GroupFold.IsFold.exists_sum_eq` requires.

*Proof.* A square in one half depends on one of the two configurations. For a square that crosses
the plane, `U = a a'⁻¹` on the two links that cross, and the trace is
`tr D(m(a) m(a')⁻¹) = Σ_{αβ} D(m(a))_{αβ} D(m(a'))_{αβ}‾` with a product `m` of three links.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function

noncomputable section

namespace LGT

namespace GroupFold

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {d L : ℕ}

instance (i : Fin d) (c : ZMod L) : DecidablePred (· ∈ halfTorus i c) := fun x ↦
  inferInstanceAs (Decidable ((x i - (c + 1)).val < L / 2))

/-- The torus with a reflection through the centres of links. -/
theorem isFold_torus [NeZero L] (hL : Even L) (i : Fin d) (c : ZMod L) :
    IsFold (torusSrc (L := L)) torusDst (reflectPerm i c) (involutive_reflectLink i c).toPerm
      (· ∈ halfTorus i c) (fun e ↦ e.2 = i) where
  involutive := (isLinkReflection_torus hL i c).involutive
  exchange := (isLinkReflection_torus hL i c).exchange
  cross := (isLinkReflection_torus hL i c).cross
  link_involutive := involutive_reflectLink i c
  link e he := by
    obtain ⟨x, j⟩ := e
    change ¬ j = i at he
    change (reflectLink i c (x, j)).1 = reflectVertex i c x ∧
      (reflectLink i c (x, j)).1 + Pi.single (reflectLink i c (x, j)).2 1 =
        reflectVertex i c (x + Pi.single j 1)
    simp only [reflectLink, he, ite_false, reflectVertex_add_single_of_ne he, and_self]
  link_flip e he := by
    obtain ⟨x, j⟩ := e
    change j = i at he
    subst he
    change (reflectLink j c (x, j)).1 = reflectVertex j c (x + Pi.single j 1) ∧
      (reflectLink j c (x, j)).1 + Pi.single (reflectLink j c (x, j)).2 1 = reflectVertex j c x
    simp only [reflectLink, ite_true, reflectVertex_add_single_self, and_self]

/-- The real part of the trace of a square. -/
def square (D : G →* Matrix n n ℂ) (U : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L)
    (j k : Fin d) : ℝ :=
  (D (U (x, j) * U (x + Pi.single j 1, k) * (U (x + Pi.single k 1, j))⁻¹ * (U (x, k))⁻¹)).trace.re

section Trace

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

include hU

theorem map_inv_eq_conjTranspose (g : G) : D g⁻¹ = (D g)ᴴ := by
  have h1 := Matrix.mem_unitaryGroup_iff'.1 (hU g)
  have h2 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc D g⁻¹ = star (D g) * D g * D g⁻¹ := by rw [h1, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one, star_eq_conjTranspose]

/-- The trace of an inverse. -/
theorem re_trace_inv (g : G) : (D g⁻¹).trace.re = (D g).trace.re := by
  rw [map_inv_eq_conjTranspose hU, trace_conjTranspose, Complex.star_def, Complex.conj_re]

omit hU in
/-- The trace is a class function. -/
theorem trace_mul_comm_map (g h : G) : (D (g * h)).trace = (D (h * g)).trace := by
  rw [map_mul, map_mul, trace_mul_comm]

theorem trace_mul_inv (g h : G) :
    (D (g * h⁻¹)).trace = ∑ α, ∑ β, D g α β * star (D h α β) := by
  rw [map_mul, map_inv_eq_conjTranspose hU]
  rfl

theorem square_comm (U : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) (j k : Fin d) :
    square D U x j k = square D U x k j := by
  rw [square, square, ← re_trace_inv hU]
  refine congrArg (fun g ↦ (D g).trace.re) ?_
  group

variable [NeZero L] (i : Fin d) (c : ZMod L)

/-- The configuration of a pair, on the torus. -/
abbrev torusLift (a a' : (Fin d → ZMod L) × Fin d → G) : (Fin d → ZMod L) × Fin d → G :=
  lift torusSrc torusDst (involutive_reflectLink i c).toPerm (· ∈ halfTorus i c) (fun e ↦ e.2 = i)
    a a'

omit hU in
theorem mem_halfTorus_add {j : Fin d} (hj : j ≠ i) (x : Fin d → ZMod L) :
    x + Pi.single j 1 ∈ halfTorus i c ↔ x ∈ halfTorus i c := by
  change ((x + Pi.single j 1 : Fin d → ZMod L) i - (c + 1)).val < L / 2 ↔ _
  rw [Pi.add_apply, Pi.single_eq_of_ne hj.symm, add_zero]
  rfl

omit hU in
/-- A link in a direction parallel to the plane. -/
theorem torusLift_parallel {j : Fin d} (hj : j ≠ i) (a a' : (Fin d → ZMod L) × Fin d → G)
    (x : Fin d → ZMod L) : torusLift i c a a' (x, j) =
      if x ∈ halfTorus i c then a (x, j) else a' (reflectVertex i c x, j) := by
  have h1 : torusDst (x, j) = x + Pi.single j 1 := rfl
  have h2 : Involutive.toPerm (reflectLink i c) (involutive_reflectLink i c) (x, j) =
      (reflectVertex i c x, j) := by
    change reflectLink i c (x, j) = _
    simp [reflectLink, hj]
  unfold torusLift lift
  rw [h1, h2]
  by_cases hx : x ∈ halfTorus i c
  · simp [torusSrc, hx, mem_halfTorus_add i c hj]
  · simp [torusSrc, hx, mem_halfTorus_add i c hj, hj]

omit hU in
/-- A link in the direction of the reflection. -/
theorem torusLift_self (a a' : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) :
    torusLift i c a a' (x, i) =
      if x ∈ halfTorus i c then
        (if x + Pi.single i 1 ∈ halfTorus i c then a (x, i) else a (x, i) * (a' (x, i))⁻¹)
      else if x + Pi.single i 1 ∈ halfTorus i c then a' (x, i) * (a (x, i))⁻¹
        else (a' (reflectVertex i c (x + Pi.single i 1), i))⁻¹ := by
  have h2 : Involutive.toPerm (reflectLink i c) (involutive_reflectLink i c) (x, i) =
      (reflectVertex i c (x + Pi.single i 1), i) := by
    change reflectLink i c (x, i) = _
    simp [reflectLink]
  unfold torusLift lift
  rw [h2]
  simp [torusSrc, torusDst]

/-- The product of three links of a square that crosses the plane. -/
def crossing (a : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) (k : Fin d) : G :=
  if x ∈ halfTorus i c then (a (x + Pi.single k 1, i))⁻¹ * (a (x, k))⁻¹ * a (x, i)
  else (a (x, i))⁻¹ * a (x + Pi.single i 1, k) * a (x + Pi.single k 1, i)

omit hU in
/-- A square parallel to the plane. -/
theorem square_lift_parallel {j k : Fin d} (hj : j ≠ i) (hk : k ≠ i)
    (a a' : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) :
    square D (torusLift i c a a') x j k =
      if x ∈ halfTorus i c then square D a x j k
        else square D a' (reflectVertex i c x) j k := by
  simp only [square, torusLift_parallel i c hj, torusLift_parallel i c hk,
    mem_halfTorus_add i c hj, mem_halfTorus_add i c hk, reflectVertex_add_single_of_ne hj,
    reflectVertex_add_single_of_ne hk]
  split_ifs <;> rfl

/-- **A square orthogonal to the plane.** -/
theorem square_lift_self (hL : Even L) {k : Fin d} (hk : k ≠ i)
    (a a' : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) :
    square D (torusLift i c a a') x i k =
      (if x ∈ halfTorus i c ∧ x + Pi.single i 1 ∈ halfTorus i c then square D a x i k else 0) +
      (if x ∉ halfTorus i c ∧ x + Pi.single i 1 ∉ halfTorus i c then
        square D a' (reflectVertex i c (x + Pi.single i 1)) i k else 0) +
      if x ∈ halfTorus i c ↔ x + Pi.single i 1 ∈ halfTorus i c then 0 else
        (∑ α, ∑ β, D (crossing i c a x k) α β * star (D (crossing i c a' x k) α β)).re := by
  have hF := isFold_torus hL i c
  have hcomm : x + Pi.single k 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single k 1 :=
    add_right_comm _ _ _
  have hmem : x + Pi.single k 1 + Pi.single i 1 ∈ halfTorus i c ↔
      x + Pi.single i 1 ∈ halfTorus i c := by rw [hcomm, mem_halfTorus_add i c hk]
  have hcross : ¬ (x ∈ halfTorus i c ↔ x + Pi.single i 1 ∈ halfTorus i c) →
      x + Pi.single i 1 = reflectVertex i c x := fun h ↦ hF.cross (x, i) h
  rw [square]
  simp only [torusLift_self, torusLift_parallel i c hk, mem_halfTorus_add i c hk, hmem]
  by_cases h1 : x ∈ halfTorus i c <;> by_cases h2 : x + Pi.single i 1 ∈ halfTorus i c
  · simp [h1, h2, square]
  · have h3 := hcross (by simp [h1, h2])
    have h4 : reflectVertex i c (x + Pi.single i 1) = x := by rw [h3, reflectVertex_reflectVertex]
    simp only [h1, h2, h4, ite_true, ite_false, not_true_eq_false, not_false_eq_true, and_false,
      and_true, false_and, true_and, iff_false, zero_add]
    rw [← trace_mul_inv hU, crossing, crossing, ite_eq_left h1, ite_eq_left h1]
    rw [show a (x, i) * (a' (x, i))⁻¹ * a' (x, k) * (a (x + Pi.single k 1, i) *
        (a' (x + Pi.single k 1, i))⁻¹)⁻¹ * (a (x, k))⁻¹ =
      (a (x, i) * (a' (x, i))⁻¹ * a' (x, k) * a' (x + Pi.single k 1, i)) *
        ((a (x + Pi.single k 1, i))⁻¹ * (a (x, k))⁻¹) by group, trace_mul_comm_map]
    refine congrArg (fun g ↦ (D g).trace.re) ?_
    group
  · have h3 := hcross (by simp [h1, h2])
    simp only [h1, h2, ← h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true, and_false,
      and_true, false_and, true_and, false_iff, zero_add]
    rw [← trace_mul_inv hU, crossing, crossing, ite_eq_right h1, ite_eq_right h1]
    rw [show a' (x, i) * (a (x, i))⁻¹ * a (x + Pi.single i 1, k) * (a' (x + Pi.single k 1, i) *
        (a (x + Pi.single k 1, i))⁻¹)⁻¹ * (a' (x + Pi.single i 1, k))⁻¹ =
      a' (x, i) * ((a (x, i))⁻¹ * a (x + Pi.single i 1, k) * a (x + Pi.single k 1, i) *
        (a' (x + Pi.single k 1, i))⁻¹ * (a' (x + Pi.single i 1, k))⁻¹) by group,
      trace_mul_comm_map]
    refine congrArg (fun g ↦ (D g).trace.re) ?_
    group
  · simp only [h1, h2, ite_false, not_false_eq_true, and_self, false_and, ite_true, zero_add,
      add_zero]
    have h3 : reflectVertex i c x = reflectVertex i c (x + Pi.single i 1) + Pi.single i 1 :=
      (reflectVertex_add_single_self i c x).symm
    have h4 : reflectVertex i c (x + Pi.single k 1 + Pi.single i 1) =
        reflectVertex i c (x + Pi.single i 1) + Pi.single k 1 := by
      rw [hcomm, reflectVertex_add_single_of_ne hk]
    rw [h3, h4, square, ← re_trace_inv hU]
    set y := reflectVertex i c (x + Pi.single i 1)
    rw [show ((a' (y, i))⁻¹ * a' (y, k) * (a' (y + Pi.single k 1, i))⁻¹⁻¹ *
        (a' (y + Pi.single i 1, k))⁻¹)⁻¹ = a' (y + Pi.single i 1, k) *
          (a' (y + Pi.single k 1, i))⁻¹ * (a' (y, k))⁻¹ * a' (y, i) by group, trace_mul_comm_map]
    refine congrArg (fun g ↦ (D g).trace.re) ?_
    group

end Trace

/-- **The sum over the squares** `Σ_p (tr D(U_p) + tr D(U_p)‾)`, written with ordered pairs of
directions. -/
def squareSum (D : G →* Matrix n n ℂ) [NeZero L] (U : (Fin d → ZMod L) × Fin d → G) : ℝ :=
  ∑ x, ∑ j, ∑ k, if j = k then 0 else square D U x j k

/-- The sum over the squares, with one direction distinguished. -/
theorem squareSum_eq [NeZero L] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (i : Fin d)
    (U : (Fin d → ZMod L) × Fin d → G) : squareSum D U =
      (∑ j, ∑ k, ∑ x, if j = i ∨ k = i ∨ j = k then 0 else square D U x j k) +
        2 * ∑ k, ∑ x, if k = i then 0 else square D U x i k := by
  have h1 : ∀ x j k, (if j = k then 0 else square D U x j k) =
      (if j = i ∨ k = i ∨ j = k then 0 else square D U x j k) +
        ((if j = i then (if k = i then 0 else square D U x i k) else 0) +
          if k = i then (if j = i then 0 else square D U x i j) else 0) := fun x j k ↦ by
    by_cases hj : j = i <;> by_cases hk : k = i
    · simp [hj, hk]
    · subst hj
      simp [hk, Ne.symm hk]
    · subst hk
      simp [hj, square_comm hU U x j k]
    · by_cases hjk : j = k <;> simp [hj, hk, hjk]
  simp only [squareSum, h1, sum_add_distrib]
  have h2 : ∀ F : (Fin d → ZMod L) → Fin d → ℝ,
      ∑ x, ∑ j, ∑ k, (if j = i then F x k else 0) = ∑ k, ∑ x, F x k := fun F ↦ by
    rw [sum_comm (s := (univ : Finset (Fin d)))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    simp
  have h3 : ∀ F : (Fin d → ZMod L) → Fin d → ℝ,
      ∑ x, ∑ j, ∑ k, (if k = i then F x j else 0) = ∑ k, ∑ x, F x k := fun F ↦ by
    rw [sum_comm (s := (univ : Finset (Fin d)))]
    refine sum_congr rfl fun x _ ↦ ?_
    simp
  rw [h2, h3, two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_comm

/-- **The sum over the squares splits**, for `b ≥ 0`. -/
theorem splits_squareSum [NeZero L] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hL : Even L) (i : Fin d) (c : ZMod L) {b : ℝ} (hb : 0 ≤ b) :
    Splits (G := G) torusSrc torusDst (involutive_reflectLink i c).toPerm (· ∈ halfTorus i c)
      (fun e ↦ e.2 = i) fun U ↦ b * squareSum D U := by
  have hF := isFold_torus hL i c
  -- the energy of a half
  set vL : ((Fin d → ZMod L) × Fin d → G) → ℝ := fun a ↦
    b * ((∑ j, ∑ k, ∑ x, if j = i ∨ k = i ∨ j = k then 0 else
        if x ∈ halfTorus i c then square D a x j k else 0) +
      2 * ∑ k, ∑ x, if k = i then 0 else
        if x ∈ halfTorus i c ∧ x + Pi.single i 1 ∈ halfTorus i c then square D a x i k else 0)
    with hvL
  -- the coupling
  set good : Fin d → (Fin d → ZMod L) → Prop := fun k x ↦
    k = i ∨ (x ∈ halfTorus i c ↔ x + Pi.single i 1 ∈ halfTorus i c) with hgood
  set M : (Bool × Fin d × (Fin d → ZMod L) × n × n) → ((Fin d → ZMod L) × Fin d → G) → ℂ :=
    fun q a ↦ if good q.2.1 q.2.2.1 then 0 else (√b : ℂ) *
      (if q.1 then D (crossing i c a q.2.2.1 q.2.1) q.2.2.2.1 q.2.2.2.2
        else star (D (crossing i c a q.2.2.1 q.2.1) q.2.2.2.1 q.2.2.2.2)) with hM
  refine Splits.of_fintype _ _ _ _ _ vL M fun a a' ↦ ?_
  -- the squares parallel to the plane
  have h1 : ∀ j k, ∑ x, (if j = i ∨ k = i ∨ j = k then 0 else
      square D (torusLift i c a a') x j k) =
        (∑ x, if j = i ∨ k = i ∨ j = k then 0 else
          if x ∈ halfTorus i c then square D a x j k else 0) +
        ∑ x, if j = i ∨ k = i ∨ j = k then 0 else
          if x ∈ halfTorus i c then square D a' x j k else 0 := fun j k ↦ by
    by_cases h : j = i ∨ k = i ∨ j = k
    · simp [h]
    · simp only [h, ite_false]
      push Not at h
      have h2 : ∑ x, (if x ∈ halfTorus i c then square D a' x j k else 0) =
          ∑ x, if x ∈ halfTorus i c then 0 else square D a' (reflectVertex i c x) j k := by
        refine Fintype.sum_equiv (reflectPerm i c) _ _ fun x ↦ ?_
        have h3 := hF.exchange x
        rw [show reflectVertex i c (reflectPerm i c x) = x from hF.involutive x]
        by_cases hx : x ∈ halfTorus i c
        · have h4 : reflectPerm i c x ∉ halfTorus i c := fun h5 ↦ h3.1 h5 hx
          simp [hx, h4]
        · simp [hx, h3.2 hx]
      rw [h2, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [square_lift_parallel i c h.1 h.2.1]
      split_ifs <;> simp
  -- the other squares
  have h2 : ∀ k, ∑ x, (if k = i then 0 else square D (torusLift i c a a') x i k) =
      (∑ x, if k = i then 0 else if x ∈ halfTorus i c ∧ x + Pi.single i 1 ∈ halfTorus i c then
        square D a x i k else 0) +
      (∑ x, if k = i then 0 else if x ∈ halfTorus i c ∧ x + Pi.single i 1 ∈ halfTorus i c then
        square D a' x i k else 0) +
      ∑ x, if good k x then 0 else (∑ α, ∑ β, D (crossing i c a x k) α β *
        star (D (crossing i c a' x k) α β)).re := fun k ↦ by
    by_cases h : k = i
    · simp [h, hgood]
    · simp only [h, ite_false, hgood, false_or]
      have hinv : Involutive fun x : Fin d → ZMod L ↦ reflectVertex i c (x + Pi.single i 1) :=
        fun x ↦ by simp only [reflectVertex_add_single_self, reflectVertex_reflectVertex]
      have h3 : ∑ x, (if x ∈ halfTorus i c ∧ x + Pi.single i 1 ∈ halfTorus i c then
          square D a' x i k else 0) = ∑ x, if x ∉ halfTorus i c ∧
            x + Pi.single i 1 ∉ halfTorus i c then
              square D a' (reflectVertex i c (x + Pi.single i 1)) i k else 0 := by
        refine Fintype.sum_equiv hinv.toPerm _ _ fun x ↦ ?_
        have h4 : Involutive.toPerm _ hinv x = reflectVertex i c (x + Pi.single i 1) := rfl
        have h5 := hF.exchange x
        have h6 := hF.exchange (x + Pi.single i 1)
        change reflectVertex i c x ∈ halfTorus i c ↔ _ at h5
        change reflectVertex i c (x + Pi.single i 1) ∈ halfTorus i c ↔ _ at h6
        rw [h4, reflectVertex_add_single_self, reflectVertex_reflectVertex]
        exact if_congr (by rw [h5, h6, not_not, not_not, and_comm]) rfl rfl
      rw [h3, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ square_lift_self hU i c hL h a a' x
  have h3 : ∑ q, M q a * star (M q a') = ((2 * b * ∑ k, ∑ x, if good k x then 0 else
      (∑ α, ∑ β, D (crossing i c a x k) α β * star (D (crossing i c a' x k) α β)).re : ℝ) : ℂ) := by
    have h4 : (√b : ℂ) * (√b : ℂ) = b := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
    have hsq : star (√b : ℂ) = √b := Complex.conj_ofReal _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fintype.sum_prod_type]
    rw [← sum_add_distrib, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_add_distrib, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h5 : good k x
    · simp [hM, h5]
    · simp only [hM, h5, ite_false, ite_true, Bool.false_eq_true]
      set S := ∑ α, ∑ β, D (crossing i c a x k) α β * star (D (crossing i c a' x k) α β) with hS
      have h6 : ∑ α, ∑ β, (√b : ℂ) * D (crossing i c a x k) α β *
          star ((√b : ℂ) * D (crossing i c a' x k) α β) = b * S := by
        rw [hS, mul_sum]
        refine sum_congr rfl fun α _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun β _ ↦ ?_
        rw [star_mul', hsq, ← h4]
        ring
      have h7 : ∑ α, ∑ β, (√b : ℂ) * star (D (crossing i c a x k) α β) *
          star ((√b : ℂ) * star (D (crossing i c a' x k) α β)) = b * star S := by
        rw [hS, star_sum, mul_sum]
        refine sum_congr rfl fun α _ ↦ ?_
        rw [star_sum, mul_sum]
        refine sum_congr rfl fun β _ ↦ ?_
        rw [star_mul', star_mul', hsq, ← h4]
        ring
      rw [h6, h7, ← mul_add, Complex.star_def, Complex.add_conj]
      push_cast
      ring
  rw [h3, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_inj]
  change b * squareSum D (torusLift i c a a') = _
  rw [squareSum_eq hU i]
  simp only [h1, h2, sum_add_distrib, hvL]
  ring

end GroupFold

end LGT

end
