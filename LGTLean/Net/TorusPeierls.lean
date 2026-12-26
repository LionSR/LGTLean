/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaneContours
import LGTLean.Net.TorusReflection

/-!
# Staggered order from reflection positivity and a bound on the number of bad links

Let `n_x ∈ {0, …, N}`, `N ≥ 1`, be numbers at the vertices of the torus `(ℤ/L)^D`, `4 ∣ L`,
`D ≥ 2`. A link `(x, y)` is **bad** if `(n_x, n_y) ≠ (0, N), (N, 0)`. Let `ρ` be a probability
distribution of the numbers that is reflection positive (`LGT.IsTorusReflectionPositive`), and let

`P(at least (L/2)^D bad links) ≤ r^{2^{D+1} (L/2)^D}`, `16 e r ≤ 1`.

Then, for all `L` and for all vertices `x` and `y`,

`⟨s_x s_y⟩ ≥ 1 - (256 e D + 4) r`, `s_x = ± (2 n_x / N - 1)`,

with the sign of the sublattice of `x` (`LGT.IsTorusReflectionPositive.staggered_order`).

*Proof.* The cubes `2 b + τ + {0, 1}^D` with a fixed `τ` are disjoint. If all of them have a bad
link, then there are `(L/2)^D` bad links. The chessboard estimate
(`LGT.IsTorusReflectionPositive.sum_cubes_pow_le`) gives a probability of at most `r^{2 |T|}` for a
bad link in every cube `x + {0, 1}^D`, `x ∈ T`, and any set `T`. Hence all links of a set `Q` of
links of a coordinate plane are bad with a probability of at most `r^{|Q|}`. Let `A` be the set of
the vertices at which `n_x` agrees with one of the two staggered configurations. Every wall of `A`
is a bad link, so the bound of Peierls in a coordinate plane (`LGT.sum_separated_le`) applies to
two vertices that differ in one coordinate, and `x` and `y` are connected by `D` such steps.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function ReflectionMaximum

namespace LGT

variable {D L N : ℕ}

/-- The numbers at the two ends of a **bad** link: not `0` and `N`. -/
def IsBadPair (a b : Fin (N + 1)) : Prop := ¬ ((a = 0 ∧ b = Fin.last N) ∨ (a = Fin.last N ∧ b = 0))

theorem isBadPair_comm (a b : Fin (N + 1)) : IsBadPair a b ↔ IsBadPair b a := by
  unfold IsBadPair
  tauto

theorem isBadPair_rev (a b : Fin (N + 1)) : IsBadPair a.rev b.rev ↔ IsBadPair a b := by
  have h0 : ∀ a : Fin (N + 1), a.rev = 0 ↔ a = Fin.last N := fun a ↦ by
    rw [← Fin.rev_last, Fin.rev_inj]
  have h1 : ∀ a : Fin (N + 1), a.rev = Fin.last N ↔ a = 0 := fun a ↦ by
    rw [← Fin.rev_zero, Fin.rev_inj]
  unfold IsBadPair
  rw [h0, h0, h1, h1]
  tauto

open scoped Classical in
/-- The bad links of a configuration of the torus. -/
noncomputable def torusBadLinks [NeZero L] (n : (Fin D → ZMod L) → Fin (N + 1)) :
    Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ IsBadPair (n e.1) (n (e.1 + Pi.single e.2 1))

theorem mem_torusBadLinks [NeZero L] {n : (Fin D → ZMod L) → Fin (N + 1)}
    {e : (Fin D → ZMod L) × Fin D} :
    e ∈ torusBadLinks n ↔ IsBadPair (n e.1) (n (e.1 + Pi.single e.2 1)) := by
  simp [torusBadLinks]

/-- The cube `x + {0, 1}^D` has a bad link. -/
def IsBadCube (n : (Fin D → ZMod L) → Fin (N + 1)) (x : Fin D → ZMod L) : Prop :=
  ∃ (e : Fin D → Bool) (i : Fin D),
    IsBadPair (n (x + corner L e)) (n (x + corner L (flipAt i e)))

theorem corner_flipAt_of_false {e : Fin D → Bool} {i : Fin D} (h : e i = false) :
    corner L (flipAt i e) = corner L e + Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [corner, flipAt, h]
  · simp [corner, flipAt, hj]

theorem flipAt_flipAt (i : Fin D) (e : Fin D → Bool) : flipAt i (flipAt i e) = e := by
  simp [flipAt]

theorem flipAt_comm (i j : Fin D) (e : Fin D → Bool) :
    flipAt i (flipAt j e) = flipAt j (flipAt i e) := by
  by_cases h : i = j
  · rw [h]
  · funext k
    by_cases h1 : k = i
    · subst h1
      simp [flipAt, h]
    · by_cases h2 : k = j
      · subst h2
        simp [flipAt, h1]
      · simp [flipAt, h1, h2]

/-- A bad cube contains a bad link. -/
theorem IsBadCube.exists_mem [NeZero L] {n : (Fin D → ZMod L) → Fin (N + 1)} {x : Fin D → ZMod L}
    (h : IsBadCube n x) :
    ∃ (e : Fin D → Bool) (i : Fin D), (x + corner L e, i) ∈ torusBadLinks n := by
  obtain ⟨e, i, h⟩ := h
  cases hi : e i
  · refine ⟨e, i, mem_torusBadLinks.2 ?_⟩
    rwa [corner_flipAt_of_false hi, ← add_assoc] at h
  · refine ⟨flipAt i e, i, mem_torusBadLinks.2 ?_⟩
    have h1 : flipAt i e i = false := by simp [flipAt, hi]
    have h2 := corner_flipAt_of_false (L := L) h1
    rw [flipAt_flipAt] at h2
    rwa [isBadPair_comm, h2, ← add_assoc] at h

/-- The cube at the first end of a bad link is bad. -/
theorem isBadCube_of_mem [NeZero L] {n : (Fin D → ZMod L) → Fin (N + 1)}
    {e : (Fin D → ZMod L) × Fin D} (h : e ∈ torusBadLinks n) : IsBadCube n e.1 := by
  have h0 : corner L (fun _ : Fin D ↦ false) = 0 := by
    funext i
    simp [corner]
  refine ⟨fun _ ↦ false, e.2, ?_⟩
  rw [corner_flipAt_of_false rfl, h0, zero_add, add_zero]
  exact mem_torusBadLinks.1 h

theorem reflectVertex_add_corner (i : Fin D) (c : ZMod L) (x : Fin D → ZMod L)
    (e : Fin D → Bool) :
    reflectVertex i c (x + corner L e) = update x i (2 * c - x i) + corner L (flipAt i e) := by
  funext j
  by_cases hj : j = i
  · subst hj
    cases h : e j <;> simp [reflectVertex, corner, flipAt, h]
    ring
  · simp [reflectVertex, corner, flipAt, hj]

/-- To have a bad link is a condition on the cubes that is compatible with the reflections. -/
theorem isCubeCondition_isBadCube : IsCubeCondition (IsBadCube (D := D) (L := L) (N := N)) where
  local_ n n' x h := by simp only [IsBadCube, h]
  reflect i c n x := by
    simp only [IsBadCube, reflectOccupation, isBadPair_rev, reflectVertex_add_corner]
    constructor
    · rintro ⟨e, j, h⟩
      exact ⟨flipAt i e, j, by rwa [flipAt_comm]⟩
    · rintro ⟨e, j, h⟩
      exact ⟨flipAt i e, j, by rwa [flipAt_comm i j, flipAt_flipAt]⟩

/-- If all cubes of one class are bad, there are at least as many bad links as cubes. -/
theorem card_le_card_torusBadLinks {ℓ : ℕ} [NeZero ℓ] (τ : Fin D → Bool)
    {n : (Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)} (h : ∀ b, IsBadCube n (cubeBase τ b)) :
    Fintype.card (Fin D → ZMod (2 * ℓ)) ≤ (torusBadLinks n).card := by
  choose e i he using fun b ↦ (h b).exists_mem
  exact card_le_card_of_injOn (fun b ↦ (cubeBase τ b + corner _ (e b), i b)) (fun b _ ↦ he b)
    fun b _ b' _ hb ↦ cubeBase_add_corner_injective (Prod.mk.inj hb).1

/-! ### The staggered configurations -/

/-- The vertices at which the numbers agree with the staggered configuration that has the number `N`
on the sublattice `c x = true` and `0` on the other one. -/
def AgreesWith (c : (Fin D → ZMod L) → Bool) (n : (Fin D → ZMod L) → Fin (N + 1))
    (x : Fin D → ZMod L) : Prop := n x = if c x then Fin.last N else 0

/-- **The staggered density**, a number between `-1` and `1`. -/
noncomputable def staggeredDensity (c : (Fin D → ZMod L) → Bool) (x : Fin D → ZMod L)
    (n : (Fin D → ZMod L) → Fin (N + 1)) : ℝ :=
  (if c x then 1 else -1) * (2 * ((n x : ℕ) : ℝ) / N - 1)

theorem abs_staggeredDensity_le (hN : 1 ≤ N) (c : (Fin D → ZMod L) → Bool) (x : Fin D → ZMod L)
    (n : (Fin D → ZMod L) → Fin (N + 1)) : |staggeredDensity c x n| ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((n x : ℕ) : ℝ) ≤ N := by exact_mod_cast Fin.is_le _
  have h2 : (0 : ℝ) ≤ ((n x : ℕ) : ℝ) / N := by positivity
  have h3 : ((n x : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN').2 h1
  have h4 : |2 * ((n x : ℕ) : ℝ) / N - 1| ≤ 1 := by
    rw [mul_div_assoc, abs_le]
    constructor <;> linarith
  rw [staggeredDensity, abs_mul]
  split_ifs <;> simpa using h4

/-- A link between a vertex of agreement and a vertex of disagreement is bad. -/
theorem isBadPair_of_not_iff (hN : 1 ≤ N) {c : (Fin D → ZMod L) → Bool}
    {n : (Fin D → ZMod L) → Fin (N + 1)} {x y : Fin D → ZMod L} (hc : c y = !c x)
    (h : ¬ (AgreesWith c n x ↔ AgreesWith c n y)) : IsBadPair (n x) (n y) := by
  have h0 : (0 : Fin (N + 1)) ≠ Fin.last N := by
    simp [Fin.ext_iff]
    omega
  intro h'
  refine h ?_
  unfold AgreesWith
  rw [hc]
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases c x <;> simp [h1, h2, h0, h0.symm]

/-- The staggered density at the end of a link that is not bad. -/
theorem staggeredDensity_eq (hN : 1 ≤ N) {c : (Fin D → ZMod L) → Bool}
    {n : (Fin D → ZMod L) → Fin (N + 1)} {x : Fin D → ZMod L} {b : Fin (N + 1)}
    (h : ¬ IsBadPair (n x) b) :
    (AgreesWith c n x → staggeredDensity c x n = 1) ∧
      (¬ AgreesWith c n x → staggeredDensity c x n = -1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : n x = 0 ∨ n x = Fin.last N := by
    unfold IsBadPair at h
    tauto
  have h0 : (0 : Fin (N + 1)) ≠ Fin.last N := by
    simp [Fin.ext_iff]
    omega
  unfold AgreesWith staggeredDensity
  rcases h1 with h1 | h1 <;> cases c x <;>
    simp [h1, h0, h0.symm, hN'] <;> norm_num

/-! ### Sets of bad links -/

section Peierls

variable {ℓ : ℕ} [NeZero ℓ] {ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → ℝ} {r : ℝ}

/-- **The probability that the cubes at the vertices of `T` are bad** is at most `r^{2 |T|}`. -/
theorem IsTorusReflectionPositive.badCubes_le (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : eventWeight ρ {n | (2 * ℓ) ^ D ≤ (torusBadLinks n).card} ≤
      r ^ (2 ^ (D + 1) * (2 * ℓ) ^ D))
    (T : Finset (Fin D → ZMod (2 * (2 * ℓ)))) :
    eventWeight ρ {n | ∀ x ∈ T, IsBadCube n x} ≤ r ^ (2 * T.card) := by
  have hcard : Fintype.card (Fin D → ZMod (2 * ℓ)) = (2 * ℓ) ^ D := by simp [ZMod.card]
  refine le_of_pow_le_pow_left₀ (n := 2 ^ D) (by positivity) (pow_nonneg hr0 _) ?_
  refine (hρ.sum_cubes_pow_le hρ0 hρ1 isCubeCondition_isBadCube
    (pow_nonneg hr0 (2 ^ (D + 1))) (pow_le_one₀ hr0 hr1) (fun τ ↦ ?_) T).trans_eq ?_
  · rw [← pow_mul, hcard]
    refine le_trans (eventWeight_mono hρ0 fun n hn ↦ ?_) hr
    have h := card_le_card_torusBadLinks τ fun b ↦ hn b trivial
    rwa [hcard] at h
  · rw [← pow_mul, ← pow_mul, pow_succ]
    ring_nf

/-- The point of a coordinate plane. -/
def planePoint {L : ℕ} (y : Fin D → ZMod L) (i j : Fin D) (p : ZMod L × ZMod L) : Fin D → ZMod L :=
  update (update y i p.1) j p.2

theorem planePoint_injective {L : ℕ} (y : Fin D → ZMod L) {i j : Fin D} (hij : i ≠ j) :
    Injective (planePoint y i j) := fun p p' h ↦ by
  have h1 := congrFun h i
  have h2 := congrFun h j
  simp only [planePoint, update_self, update_of_ne hij] at h1 h2
  exact Prod.ext h1 h2

theorem planePoint_planeDst {L : ℕ} (y : Fin D → ZMod L) {i j : Fin D} (hij : i ≠ j)
    (l : PlaneLink L) : planePoint y i j (planeDst l) =
      planePoint y i j l.1 + Pi.single (if l.2 then j else i) 1 := by
  obtain ⟨⟨a, b⟩, c⟩ := l
  funext k
  by_cases h1 : k = j
  · subst h1
    cases c <;> simp [planePoint, planeDst, hij.symm]
  · by_cases h2 : k = i
    · subst h2
      cases c <;> simp [planePoint, planeDst, h1]
    · cases c <;> simp [planePoint, planeDst, h1, h2]

/-- **The bound of Peierls for two vertices that differ in one coordinate.** -/
theorem IsTorusReflectionPositive.separated_le_of_update (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hN : 1 ≤ N) (hr0 : 0 ≤ r)
    (hr1 : 16 * Real.exp 1 * r ≤ 1)
    (hr : eventWeight ρ {n | (2 * ℓ) ^ D ≤ (torusBadLinks n).card} ≤
      r ^ (2 ^ (D + 1) * (2 * ℓ) ^ D))
    {c : (Fin D → ZMod (2 * (2 * ℓ))) → Bool} (hc : ∀ x i, c (x + Pi.single i 1) = !c x)
    {i j : Fin D} (hij : i ≠ j) (x : Fin D → ZMod (2 * (2 * ℓ))) (a : ZMod (2 * (2 * ℓ))) :
    eventWeight ρ {n | ¬ (AgreesWith c n x ↔ AgreesWith c n (update x i a))} ≤
      128 * Real.exp 1 * r := by
  classical
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hr1' : r ≤ 1 := by nlinarith
  set A : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) →
      ZMod (2 * (2 * ℓ)) × ZMod (2 * (2 * ℓ)) → Prop :=
    fun n p ↦ AgreesWith c n (planePoint x i j p) with hA
  have hP : ∀ Q : Finset (PlaneLink (2 * (2 * ℓ))),
      ∑ n with Q ⊆ planeWalls (A n), ρ n ≤ r ^ Q.card := fun Q ↦ by
    set T := Q.image fun l ↦ planePoint x i j l.1 with hT
    have hcard : Q.card ≤ 2 * T.card := by
      refine card_le_mul_card_image Q 2 fun y _ ↦ ?_
      by_cases hy : ∃ p, planePoint x i j p = y
      · obtain ⟨p, rfl⟩ := hy
        refine (card_le_card (t := {(p, false), (p, true)}) fun l hl ↦ ?_).trans card_le_two
        have h := planePoint_injective x hij (mem_filter.1 hl).2
        obtain ⟨p', b⟩ := l
        subst h
        cases b <;> simp
      · rw [filter_eq_empty_iff.2 fun l _ h ↦ hy ⟨_, h⟩]
        simp
    refine le_trans ?_ (pow_le_pow_of_le_one hr0 hr1' hcard)
    refine le_trans ?_ (hρ.badCubes_le hρ0 hρ1 hr0 hr1' hr T)
    have h1 := eventWeight_eq_sum_filter ρ {n | Q ⊆ planeWalls (A n)}
    simp only [Set.mem_ofPred_eq] at h1
    rw [← h1]
    refine eventWeight_mono hρ0 fun n hn y hy ↦ ?_
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    have h2 := mem_planeWalls.1 (hn hl)
    refine isBadCube_of_mem (e := (planePoint x i j l.1, if l.2 then j else i))
      (mem_torusBadLinks.2 ?_)
    simp only [hA, planePoint_planeDst x hij] at h2
    exact isBadPair_of_not_iff hN (hc _ _) h2
  have h := sum_separated_le hρ0 hr0 hr1 hP (x i) (x j) (m := (a - x i).val) (ZMod.val_lt _).le
  have h1 := eventWeight_eq_sum_filter ρ
    {n | ¬ (A n (x i, x j) ↔ A n (x i + ((a - x i).val : ℕ), x j))}
  simp only [Set.mem_ofPred_eq] at h1
  rw [← h1] at h
  refine (eventWeight_mono hρ0 fun n hn ↦ ?_).trans h
  have h2 : planePoint x i j (x i, x j) = x := by simp [planePoint]
  have h3 : planePoint x i j (x i + ((a - x i).val : ℕ), x j) = update x i a := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
    funext k
    by_cases h1 : k = j
    · subst h1
      simp [planePoint, hij.symm]
    · simp [planePoint, h1]
  simpa only [hA, Set.mem_ofPred_eq, h2, h3] using hn

/-- **The bound of Peierls for any two vertices.** -/
theorem IsTorusReflectionPositive.separated_le (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hN : 1 ≤ N) (hD : 2 ≤ D) (hr0 : 0 ≤ r)
    (hr1 : 16 * Real.exp 1 * r ≤ 1)
    (hr : eventWeight ρ {n | (2 * ℓ) ^ D ≤ (torusBadLinks n).card} ≤
      r ^ (2 ^ (D + 1) * (2 * ℓ) ^ D))
    {c : (Fin D → ZMod (2 * (2 * ℓ))) → Bool} (hc : ∀ x i, c (x + Pi.single i 1) = !c x)
    (x y : Fin D → ZMod (2 * (2 * ℓ))) :
    eventWeight ρ {n | ¬ (AgreesWith c n x ↔ AgreesWith c n y)} ≤ D * (128 * Real.exp 1 * r) := by
  have key : ∀ J : Finset (Fin D),
      eventWeight ρ {n | ¬ (AgreesWith c n x ↔ AgreesWith c n (J.piecewise y x))} ≤
        J.card * (128 * Real.exp 1 * r) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => simp [eventWeight]
    | insert i J hi ih =>
      have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
      obtain ⟨j, hj⟩ := exists_ne i
      have h1 := hρ.separated_le_of_update hρ0 hρ1 hN hr0 hr1 hr hc hj.symm (J.piecewise y x) (y i)
      rw [← piecewise_insert] at h1
      rw [card_insert_of_notMem hi]
      push_cast
      rw [add_mul, one_mul]
      refine le_trans ((eventWeight_mono hρ0 fun n hn ↦ ?_).trans (eventWeight_union_le hρ0 _ _))
        (add_le_add ih h1)
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hn ⊢
      tauto
  have h := key univ
  rwa [piecewise_univ, card_univ, Fintype.card_fin] at h

/-- **Staggered order** on the torus with `L = 4 ℓ`. -/
theorem IsTorusReflectionPositive.staggered_order_aux (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hN : 1 ≤ N) (hD : 2 ≤ D) (hr0 : 0 ≤ r)
    (hr1 : 16 * Real.exp 1 * r ≤ 1)
    (hr : eventWeight ρ {n | (2 * ℓ) ^ D ≤ (torusBadLinks n).card} ≤
      r ^ (2 ^ (D + 1) * (2 * ℓ) ^ D))
    {c : (Fin D → ZMod (2 * (2 * ℓ))) → Bool} (hc : ∀ x i, c (x + Pi.single i 1) = !c x)
    (x y : Fin D → ZMod (2 * (2 * ℓ))) :
    1 - (256 * Real.exp 1 * D + 4) * r ≤
      ∑ n, ρ n * (staggeredDensity c x n * staggeredDensity c y n) := by
  classical
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hr1' : r ≤ 1 := by nlinarith
  set S : Set ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) :=
    {n | ¬ (AgreesWith c n x ↔ AgreesWith c n y)} with hS
  set E : (Fin D → ZMod (2 * (2 * ℓ))) → Set ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) :=
    fun x ↦ {n | IsBadCube n x} with hE
  have h1 := hρ.separated_le hρ0 hρ1 hN hD hr0 hr1 hr hc x y
  have h2 : ∀ x, eventWeight ρ (E x) ≤ r := fun x ↦ by
    have h := hρ.badCubes_le hρ0 hρ1 hr0 hr1' hr {x}
    simp only [mem_singleton, forall_eq, card_singleton] at h
    exact h.trans (by rw [mul_one]; nlinarith)
  have hpoint : ∀ n, ρ n - 2 * S.indicator ρ n - 2 * (E x).indicator ρ n -
      2 * (E y).indicator ρ n ≤ ρ n * (staggeredDensity c x n * staggeredDensity c y n) :=
    fun n ↦ by
    have h3 := hρ0 n
    have hle : -ρ n ≤ ρ n * (staggeredDensity c x n * staggeredDensity c y n) := by
      have h4 : |staggeredDensity c x n * staggeredDensity c y n| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_staggeredDensity_le hN c x n) (abs_staggeredDensity_le hN c y n)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      nlinarith [(abs_le.1 h4).1]
    have hi : ∀ S : Set ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)), 0 ≤ S.indicator ρ n :=
      fun S ↦ Set.indicator_nonneg (fun n _ ↦ hρ0 n) n
    by_cases hS' : n ∈ S
    · have := hi (E x)
      have := hi (E y)
      rw [Set.indicator_of_mem hS']
      linarith
    by_cases hx : n ∈ E x
    · have := hi S
      have := hi (E y)
      rw [Set.indicator_of_mem hx]
      linarith
    by_cases hy : n ∈ E y
    · have := hi S
      have := hi (E x)
      rw [Set.indicator_of_mem hy]
      linarith
    have hgood : ∀ x, n ∉ E x → ¬ IsBadPair (n x) (n (x + Pi.single ⟨0, by omega⟩ 1)) :=
      fun x hx h ↦ hx (isBadCube_of_mem (e := (x, ⟨0, by omega⟩)) (mem_torusBadLinks.2 h))
    have hsx := staggeredDensity_eq (c := c) hN (hgood x hx)
    have hsy := staggeredDensity_eq (c := c) hN (hgood y hy)
    have hS'' : AgreesWith c n x ↔ AgreesWith c n y := not_not.1 hS'
    rw [Set.indicator_of_notMem hS', Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
    by_cases h : AgreesWith c n x
    · rw [hsx.1 h, hsy.1 (hS''.1 h)]
      linarith
    · rw [hsx.2 h, hsy.2 fun h' ↦ h (hS''.2 h')]
      linarith
  refine le_trans ?_ (sum_le_sum fun n _ ↦ hpoint n)
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hρ1]
  change _ ≤ 1 - 2 * eventWeight ρ S - 2 * eventWeight ρ (E x) - 2 * eventWeight ρ (E y)
  linarith [h2 x, h2 y]

end Peierls

/-- **Staggered order from reflection positivity.** Let `4 ∣ L`, `D ≥ 2`, `N ≥ 1`, and let `ρ` be a
probability distribution on the configurations `n : (ℤ/L)^D → {0, …, N}` that is reflection
positive. If at least `(L/2)^D` links are bad with a probability of at most `r^{2^{D+1} (L/2)^D}`,
`16 e r ≤ 1`, then `⟨s_x s_y⟩ ≥ 1 - (256 e D + 4) r` for all vertices `x` and `y`. -/
theorem IsTorusReflectionPositive.staggered_order [NeZero L]
    {ρ : ((Fin D → ZMod L) → Fin (N + 1)) → ℝ} (hρ : IsTorusReflectionPositive ρ)
    (hL : 4 ∣ L) (hN : 1 ≤ N) (hD : 2 ≤ D) (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : 16 * Real.exp 1 * r ≤ 1)
    (hr : eventWeight ρ {n | (L / 2) ^ D ≤ (torusBadLinks n).card} ≤
      r ^ (2 ^ (D + 1) * (L / 2) ^ D))
    {c : (Fin D → ZMod L) → Bool} (hc : ∀ x i, c (x + Pi.single i 1) = !c x)
    (x y : Fin D → ZMod L) :
    1 - (256 * Real.exp 1 * D + 4) * r ≤
      ∑ n, ρ n * (staggeredDensity c x n * staggeredDensity c y n) := by
  obtain ⟨ℓ, hℓ⟩ := hL
  have hL' : L = 2 * (2 * ℓ) := by omega
  have : NeZero ℓ := ⟨fun h ↦ NeZero.ne L (by rw [hℓ, h, mul_zero])⟩
  subst hL'
  rw [Nat.mul_div_cancel_left _ two_pos] at hr
  exact hρ.staggered_order_aux hρ0 hρ1 hN hD hr0 hr1 hr hc x y

end LGT
