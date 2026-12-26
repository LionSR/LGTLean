/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChessboardTorus
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Rev

/-!
# Reflection positivity on a torus and the chessboard estimate for cubes

Let `ρ` be a weight on the configurations `n : (ℤ/L)^D → {0, …, N}`. The reflection of the torus
through the centres of the links from `x_i = c` to `x_i = c + 1` is combined with `n ↦ N - n`. The
weight is **reflection positive** (`LGT.IsTorusReflectionPositive`) if
`∑_n ρ(n) f(n) conj(f(ϑ n)) ≥ 0` for every direction `i`, every `c` and every function `f` of the
numbers `n_x` in the half `c + 1 ≤ x_i ≤ c + L/2` of the torus.

Let `4 ∣ L`, and let `B n x` be a condition on the numbers `n` in the cube `x + {0, 1}^D` that is
compatible with the reflections. The cubes with `x ∈ 2 b + τ` for a fixed `τ ∈ {0, 1}^D` cover the
torus and are disjoint, and the chessboard estimate holds for them. If all cubes of one such class
satisfy the condition with a probability of at most `q^{(L/2)^D}`, `q ≤ 1`, then for *every* set `T`
of vertices the probability `P` that `B n x` holds for all `x ∈ T` satisfies `P^{2^D} ≤ q^{|T|}`
(`LGT.IsTorusReflectionPositive.sum_cubes_pow_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function ReflectionMaximum

namespace LGT

variable {D L N : ℕ}

/-- The reflection through the centres of the links from `x_i = c` to `x_i = c + 1`. -/
def reflectVertex (i : Fin D) (c : ZMod L) (x : Fin D → ZMod L) : Fin D → ZMod L :=
  update x i (2 * c + 1 - x i)

/-- The reflection of the configurations, combined with `n ↦ N - n`. -/
def reflectOccupation (i : Fin D) (c : ZMod L) (n : (Fin D → ZMod L) → Fin (N + 1)) :
    (Fin D → ZMod L) → Fin (N + 1) := fun x ↦ Fin.rev (n (reflectVertex i c x))

/-- The half `c + 1 ≤ x_i ≤ c + L/2` of the torus. -/
def halfTorus (i : Fin D) (c : ZMod L) : Set (Fin D → ZMod L) := {x | (x i - (c + 1)).val < L / 2}

/-- **Reflection positivity** of a weight on the configurations `n : (ℤ/L)^D → {0, …, N}` for the
reflections through the centres of links in all directions, combined with `n ↦ N - n`. -/
def IsTorusReflectionPositive [NeZero L] (ρ : ((Fin D → ZMod L) → Fin (N + 1)) → ℝ) : Prop :=
  ∀ (i : Fin D) (c : ZMod L) (f : ((Fin D → ZMod L) → Fin (N + 1)) → ℂ),
    (∀ n n', (∀ x ∈ halfTorus i c, n x = n' x) → f n = f n') →
      0 ≤ (∑ n, (ρ n : ℂ) * (f n * star (f (reflectOccupation i c n)))).re ∧
        (∑ n, (ρ n : ℂ) * (f n * star (f (reflectOccupation i c n)))).im = 0

theorem reflectVertex_reflectVertex (i : Fin D) (c : ZMod L) (x : Fin D → ZMod L) :
    reflectVertex i c (reflectVertex i c x) = x := by
  simp [reflectVertex]

/-- **The Schwarz inequality of a reflection positive weight.** -/
theorem IsTorusReflectionPositive.sq_le [NeZero L] {ρ : ((Fin D → ZMod L) → Fin (N + 1)) → ℝ}
    (hρ : IsTorusReflectionPositive ρ) (i : Fin D) (c : ZMod L)
    {f g : ((Fin D → ZMod L) → Fin (N + 1)) → ℝ}
    (hf : ∀ n n', (∀ x ∈ halfTorus i c, n x = n' x) → f n = f n')
    (hg : ∀ n n', (∀ x ∈ halfTorus i c, n x = n' x) → g n = g n') :
    (∑ n, ρ n * (f n * g (reflectOccupation i c n))) ^ 2 ≤
      (∑ n, ρ n * (f n * f (reflectOccupation i c n))) *
        ∑ n, ρ n * (g n * g (reflectOccupation i c n)) := by
  set Q : (((Fin D → ZMod L) → Fin (N + 1)) → ℝ) → (((Fin D → ZMod L) → Fin (N + 1)) → ℝ) → ℝ :=
    fun f g ↦ ∑ n, ρ n * (f n * g (reflectOccupation i c n)) with hQ
  -- The form is symmetric.
  have hsymm : Q g f = Q f g := by
    have h := (hρ i c (fun n ↦ f n + g n * Complex.I) fun n n' h ↦ by
      rw [hf n n' h, hg n n' h]).2
    rw [Complex.im_sum] at h
    rw [← sub_eq_zero, hQ, ← sum_sub_distrib, ← h]
    refine sum_congr rfl fun n _ ↦ ?_
    simp
    ring
  have hpos : ∀ t : ℝ, 0 ≤ Q g g * (t * t) + 2 * Q f g * t + Q f f := fun t ↦ by
    have h := (hρ i c (fun n ↦ ((f n + t * g n : ℝ) : ℂ)) fun n n' h ↦ by
      rw [hf n n' h, hg n n' h]).1
    rw [Complex.re_sum] at h
    refine h.trans_eq ?_
    rw [two_mul, add_mul]
    nth_rewrite 2 [← hsymm]
    simp only [hQ, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp
    ring
  have h := discrim_le_zero hpos
  rw [discrim] at h
  change Q f g ^ 2 ≤ Q f f * Q g g
  nlinarith

/-! ### Cubes -/

/-- The vector with the components `0` and `1` that belongs to a corner of the cube. -/
def corner (L : ℕ) (e : Fin D → Bool) : Fin D → ZMod L := fun i ↦ if e i then 1 else 0

/-- The opposite end of the edge of a cube in the direction `i`. -/
def flipAt (i : Fin D) (e : Fin D → Bool) : Fin D → Bool := update e i (!e i)

/-- **A condition on the numbers in the cubes** `x + {0, 1}^D` that is compatible with the
reflections. -/
structure IsCubeCondition (B : ((Fin D → ZMod L) → Fin (N + 1)) → (Fin D → ZMod L) → Prop) :
    Prop where
  local_ : ∀ n n' x, (∀ e, n (x + corner L e) = n' (x + corner L e)) → (B n x ↔ B n' x)
  reflect : ∀ i c n x, B (reflectOccupation i c n) x ↔ B n (update x i (2 * c - x i))

variable {ℓ : ℕ} [NeZero ℓ]

/-- Multiplication by two, from `ℤ/2ℓ` to `ℤ/4ℓ`. -/
def double (ℓ : ℕ) [NeZero ℓ] : ZMod (2 * ℓ) →+ ZMod (2 * (2 * ℓ)) :=
  AddMonoidHom.mk' (fun u ↦ ((2 * u.val : ℕ) : ZMod (2 * (2 * ℓ)))) fun u v ↦ by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, ← mul_add,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

theorem double_apply (u : ZMod (2 * ℓ)) :
    double ℓ u = ((2 * u.val : ℕ) : ZMod (2 * (2 * ℓ))) := rfl

theorem double_one : double ℓ 1 = 2 := by
  have h1 : (1 : ZMod (2 * ℓ)).val = 1 := by
    have := NeZero.pos ℓ
    have : Fact (1 < 2 * ℓ) := ⟨by omega⟩
    exact ZMod.val_one _
  rw [double_apply, h1]
  norm_num

theorem val_double_add (u : ZMod (2 * ℓ)) (e : Bool) :
    (double ℓ u + if e then 1 else 0).val = 2 * u.val + if e then 1 else 0 := by
  have hu := val_lt u
  have h : (double ℓ u + if e then 1 else 0) =
      ((2 * u.val + if e then 1 else 0 : ℕ) : ZMod (2 * (2 * ℓ))) := by
    rw [double_apply]
    cases e <;> simp
  rw [h, ZMod.val_natCast_of_lt]
  cases e <;> simp <;> omega

/-- The vertex `2 b + τ`. -/
def cubeBase (τ : Fin D → Bool) (b : Fin D → ZMod (2 * ℓ)) : Fin D → ZMod (2 * (2 * ℓ)) :=
  fun i ↦ double ℓ (b i) + corner _ τ i

/-- Every vertex is `2 b + τ` for some `b` and `τ`. -/
theorem exists_cubeBase_eq (x : Fin D → ZMod (2 * (2 * ℓ))) :
    ∃ (τ : Fin D → Bool) (b : Fin D → ZMod (2 * ℓ)), cubeBase τ b = x := by
  refine ⟨fun i ↦ decide ((x i).val % 2 = 1), fun i ↦ ((x i).val / 2 : ℕ), funext fun i ↦ ?_⟩
  have hx := ZMod.val_lt (x i)
  refine ZMod.val_injective _ ?_
  rw [cubeBase, corner, val_double_add, ZMod.val_natCast_of_lt (by omega)]
  split_ifs with h
  · have := of_decide_eq_true h
    omega
  · have : ¬ (x i).val % 2 = 1 := by simpa using h
    omega

/-- The cubes `2 b + τ + {0, 1}^D` are disjoint. -/
theorem cubeBase_add_corner_injective {τ : Fin D → Bool} {b b' : Fin D → ZMod (2 * ℓ)}
    {e e' : Fin D → Bool}
    (h : cubeBase τ b + corner _ e = cubeBase τ b' + corner _ e') : b = b' := by
  funext i
  have h1 := congrFun h i
  simp only [cubeBase, Pi.add_apply, corner] at h1
  rw [add_right_comm, add_right_comm (double ℓ (b' i)), add_left_inj] at h1
  have h2 := congrArg ZMod.val h1
  rw [val_double_add, val_double_add] at h2
  refine ZMod.val_injective _ ?_
  split_ifs at h2 <;> omega

/-- The bond of the torus that belongs to a bond of the torus of the cubes. -/
def cubeBond (τ : Fin D → Bool) (i : Fin D) (c : ZMod (2 * ℓ)) : ZMod (2 * (2 * ℓ)) :=
  double ℓ c + corner _ τ i + 1

theorem cubeBase_reflectAt (τ : Fin D → Bool) (i : Fin D) (c : ZMod (2 * ℓ))
    (b : Fin D → ZMod (2 * ℓ)) :
    cubeBase τ (reflectAt i c b) =
      update (cubeBase τ b) i (2 * cubeBond τ i c - cubeBase τ b i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [cubeBase, reflectAt, update_self, reflect, cubeBond, map_sub, map_add, two_mul,
      double_one]
    ring
  · simp [cubeBase, reflectAt, hj]

theorem cubeBase_add_corner_mem {τ : Fin D → Bool} {i : Fin D} {c : ZMod (2 * ℓ)}
    {b : Fin D → ZMod (2 * ℓ)} (h : IsRight c (b i)) (e : Fin D → Bool) :
    cubeBase τ b + corner _ e ∈ halfTorus i (cubeBond τ i c) := by
  have h1 : (cubeBase τ b + corner (2 * (2 * ℓ)) e) i - (cubeBond τ i c + 1) =
      double ℓ (b i - c - 1) + if e i then 1 else 0 := by
    simp only [Pi.add_apply, cubeBase, cubeBond, map_sub, double_one, corner]
    ring
  rw [halfTorus, Set.mem_ofPred_eq, h1, val_double_add]
  rw [IsRight] at h
  split_ifs <;> omega

/-! ### The chessboard estimate -/

/-- The total weight of a set of configurations. -/
noncomputable def eventWeight {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (S : Set Ω) : ℝ :=
  ∑ ω, S.indicator ρ ω

theorem eventWeight_eq_sum_filter {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (S : Set Ω)
    [DecidablePred (· ∈ S)] : eventWeight ρ S = ∑ ω with ω ∈ S, ρ ω := by
  classical
  rw [eventWeight, sum_filter]
  exact sum_congr rfl fun ω _ ↦ by simp [Set.indicator_apply]

theorem eventWeight_nonneg {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (S : Set Ω) :
    0 ≤ eventWeight ρ S := sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun ω _ ↦ hρ ω) _

theorem eventWeight_mono {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {S T : Set Ω}
    (h : S ⊆ T) : eventWeight ρ S ≤ eventWeight ρ T :=
  sum_le_sum fun _ _ ↦ Set.indicator_le_indicator_of_subset h hρ _

theorem eventWeight_union_le {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    (S T : Set Ω) : eventWeight ρ (S ∪ T) ≤ eventWeight ρ S + eventWeight ρ T := by
  classical
  rw [eventWeight, eventWeight, eventWeight, ← sum_add_distrib]
  refine sum_le_sum fun ω _ ↦ ?_
  have := hρ ω
  by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ T <;> simp [h1, h2, this]

section Chessboard

variable {ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → ℝ}
  {B : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → (Fin D → ZMod (2 * (2 * ℓ))) → Prop}

/-- The weight of the configurations with the condition in the cubes of a set `f`. -/
noncomputable def cubeWeight
    (ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → ℝ)
    (B : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → (Fin D → ZMod (2 * (2 * ℓ))) → Prop)
    (τ : Fin D → Bool) (f : (Fin D → ZMod (2 * ℓ)) → Prop) : ℝ :=
  eventWeight ρ {n | ∀ b, f b → B n (cubeBase τ b)}

/-- The indicator function of the condition in the cubes of `f` in one half. -/
noncomputable def halfIndicator
    (B : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → (Fin D → ZMod (2 * (2 * ℓ))) → Prop)
    (τ : Fin D → Bool) (i : Fin D) (c : ZMod (2 * ℓ)) (f : (Fin D → ZMod (2 * ℓ)) → Prop)
    (n : (Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) : ℝ :=
  {n | ∀ b, IsRight c (b i) → f b → B n (cubeBase τ b)}.indicator 1 n

theorem halfIndicator_congr (B) (τ : Fin D → Bool) (i : Fin D) {c : ZMod (2 * ℓ)}
    {f g : (Fin D → ZMod (2 * ℓ)) → Prop} (h : ∀ b, IsRight c (b i) → (f b ↔ g b)) :
    halfIndicator (N := N) B τ i c f = halfIndicator B τ i c g := by
  funext n
  unfold halfIndicator
  congr 1
  ext n
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [h b hb]

theorem halfIndicator_local (hB : IsCubeCondition B) (τ : Fin D → Bool) (i : Fin D)
    (c : ZMod (2 * ℓ)) (f : (Fin D → ZMod (2 * ℓ)) → Prop) (n n')
    (h : ∀ x ∈ halfTorus i (cubeBond τ i c), n x = n' x) :
    halfIndicator B τ i c f n = halfIndicator B τ i c f n' := by
  classical
  have h1 : n ∈ {n | ∀ b, IsRight c (b i) → f b → B n (cubeBase τ b)} ↔
      n' ∈ {n | ∀ b, IsRight c (b i) → f b → B n (cubeBase τ b)} :=
    forall_congr' fun b ↦ forall_congr' fun hb ↦ forall_congr' fun _ ↦
      hB.local_ n n' _ fun e ↦ h _ (cubeBase_add_corner_mem hb e)
  simp only [halfIndicator, Set.indicator_apply, h1, Pi.one_apply]

omit [NeZero ℓ] in
theorem reflectAt_reflectAt (i : Fin D) (c : ZMod (2 * ℓ)) (b : Fin D → ZMod (2 * ℓ)) :
    reflectAt i c (reflectAt i c b) = b := by
  simp [reflectAt, reflect_reflect]

theorem isRight_reflectAt (i : Fin D) (c : ZMod (2 * ℓ)) (b : Fin D → ZMod (2 * ℓ)) :
    IsRight c (reflectAt i c b i) ↔ ¬ IsRight c (b i) := by
  rw [reflectAt, update_self, isRight_reflect]

/-- The weight as the form of two functions of one half. -/
theorem cubeWeight_eq (hB : IsCubeCondition B) (τ : Fin D → Bool) (i : Fin D) (c : ZMod (2 * ℓ))
    (f : (Fin D → ZMod (2 * ℓ)) → Prop) :
    cubeWeight ρ B τ f = ∑ n, ρ n * (halfIndicator B τ i c f n *
      halfIndicator B τ i c (f ∘ reflectAt i c)
        (reflectOccupation i (cubeBond τ i c) n)) := by
  classical
  rw [cubeWeight, eventWeight]
  refine sum_congr rfl fun n _ ↦ ?_
  have h1 : (∀ b, IsRight c (b i) → (f ∘ reflectAt i c) b →
      B (reflectOccupation i (cubeBond τ i c) n) (cubeBase τ b)) ↔
      ∀ b, ¬ IsRight c (b i) → f b → B n (cubeBase τ b) := by
    simp only [hB.reflect, ← cubeBase_reflectAt, comp_apply]
    constructor
    · intro h b hb hf
      have := h (reflectAt i c b) ((isRight_reflectAt i c b).2 hb)
      rw [reflectAt_reflectAt] at this
      exact this hf
    · intro h b hb hf
      exact h (reflectAt i c b) (fun h' ↦ (isRight_reflectAt i c b).1 h' hb) hf
  have h2 : (∀ b, f b → B n (cubeBase τ b)) ↔
      (∀ b, IsRight c (b i) → f b → B n (cubeBase τ b)) ∧
        ∀ b, ¬ IsRight c (b i) → f b → B n (cubeBase τ b) :=
    ⟨fun h ↦ ⟨fun b _ ↦ h b, fun b _ ↦ h b⟩, fun h b ↦
      (em (IsRight c (b i))).elim (h.1 b) (h.2 b)⟩
  simp only [halfIndicator, Set.indicator_apply, Set.mem_ofPred_eq, h1, h2]
  have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (r : ℝ), (if P ∧ Q then r else 0) =
      r * ((if P then 1 else 0) * if Q then 1 else 0) := fun P Q _ _ r ↦ by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  convert key _ _ (ρ n)

/-- The reflection inequality for the weights of the sets of cubes. -/
theorem IsTorusReflectionPositive.cubeWeight_sq_le (hρ : IsTorusReflectionPositive ρ)
    (hB : IsCubeCondition B) (τ : Fin D → Bool) (i : Fin D) (c : ZMod (2 * ℓ))
    (f : (Fin D → ZMod (2 * ℓ)) → Prop) :
    cubeWeight ρ B τ f ^ 2 ≤ cubeWeight ρ B τ (foldAt i c f) *
      cubeWeight ρ B τ (foldAt i c (f ∘ reflectAt i c)) := by
  have key : ∀ f : (Fin D → ZMod (2 * ℓ)) → Prop, cubeWeight ρ B τ (foldAt i c f) =
      ∑ n, ρ n * (halfIndicator B τ i c f n *
        halfIndicator B τ i c f (reflectOccupation i (cubeBond τ i c) n)) := fun f ↦ by
    rw [cubeWeight_eq hB τ i c, halfIndicator_congr B τ i (g := f),
      halfIndicator_congr B τ i (f := foldAt i c f ∘ reflectAt i c) (g := f)]
    · intro b hb
      have h1 : ¬ IsRight c (reflectAt i c b i) := fun h ↦ (isRight_reflectAt i c b).1 h hb
      simp [foldAt, h1, reflectAt_reflectAt]
    · intro b hb
      simp [foldAt, hb]
  rw [key, key, cubeWeight_eq hB τ i c]
  exact hρ.sq_le i _ (halfIndicator_local hB τ i c f) (halfIndicator_local hB τ i c _)

/-- **The chessboard estimate for the cubes of one class.** -/
theorem IsTorusReflectionPositive.cubeWeight_le (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hB : IsCubeCondition B) (τ : Fin D → Bool) {q : ℝ}
    (hq0 : 0 ≤ q)
    (hq : cubeWeight ρ B τ (fun _ ↦ True) ≤ q ^ Fintype.card (Fin D → ZMod (2 * ℓ)))
    (S : Finset (Fin D → ZMod (2 * ℓ))) : cubeWeight ρ B τ (· ∈ S) ≤ q ^ S.card := by
  classical
  have h0 : ∀ f, 0 ≤ cubeWeight ρ B τ f := fun f ↦ eventWeight_nonneg hρ0 _
  have h1 : cubeWeight ρ B τ (fun _ ↦ False) = 1 := by
    simp [cubeWeight, eventWeight, hρ1]
  have h := chessboard_torus (cubeWeight ρ B τ) h0 (hρ.cubeWeight_sq_le hB τ) (· ∈ S)
  refine le_of_pow_le_pow_left₀ (n := Fintype.card (Fin D → ZMod (2 * ℓ))) Fintype.card_ne_zero
    (pow_nonneg hq0 _) (h.trans ?_)
  calc _ ≤ ∏ b, if b ∈ S then q ^ Fintype.card (Fin D → ZMod (2 * ℓ)) else 1 := by
        refine prod_le_prod₀ (fun b _ ↦ h0 _) fun b _ ↦ ?_
        by_cases hb : b ∈ S
        · simpa [hb] using hq
        · simp [hb, h1]
    _ = _ := by
        rw [prod_ite_mem, univ_inter, prod_const, ← pow_mul, ← pow_mul, mul_comm]

/-- **The chessboard estimate for any set of cubes.** The cubes at the vertices of `T` may overlap;
they belong to `2^D` classes of disjoint cubes, and one of the classes has at least `|T| / 2^D`
of them. -/
theorem IsTorusReflectionPositive.sum_cubes_pow_le (hρ : IsTorusReflectionPositive ρ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∑ n, ρ n = 1) (hB : IsCubeCondition B) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ τ, cubeWeight ρ B τ (fun _ ↦ True) ≤ q ^ Fintype.card (Fin D → ZMod (2 * ℓ)))
    (T : Finset (Fin D → ZMod (2 * (2 * ℓ)))) :
    eventWeight ρ {n | ∀ x ∈ T, B n x} ^ 2 ^ D ≤ q ^ T.card := by
  classical
  set S : (Fin D → Bool) → Finset (Fin D → ZMod (2 * ℓ)) := fun τ ↦
    univ.filter fun b ↦ cubeBase τ b ∈ T with hS
  have h1 : ∀ τ, eventWeight ρ {n | ∀ x ∈ T, B n x} ≤ q ^ (S τ).card := fun τ ↦ by
    refine le_trans ?_ (hρ.cubeWeight_le hρ0 hρ1 hB τ hq0 (hq τ) (S τ))
    exact eventWeight_mono hρ0 fun n hn b hb ↦ hn _ (mem_filter.1 hb).2
  have h2 : T.card ≤ ∑ τ, (S τ).card := by
    refine (card_le_card (t := univ.biUnion fun τ ↦ (S τ).image (cubeBase τ)) fun x hx ↦ ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun τ _ ↦ card_image_le))
    obtain ⟨τ, b, rfl⟩ := exists_cubeBase_eq x
    exact mem_biUnion.2 ⟨τ, mem_univ _, mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩⟩
  calc _ = ∏ _τ : Fin D → Bool, eventWeight ρ {n | ∀ x ∈ T, B n x} := by simp
    _ ≤ ∏ τ, q ^ (S τ).card :=
        prod_le_prod₀ (fun τ _ ↦ eventWeight_nonneg hρ0 _) fun τ _ ↦ h1 τ
    _ = q ^ ∑ τ, (S τ).card := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_of_le_one hq0 hq1 h2

end Chessboard

end LGT
