/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectedProducts
import LGTLean.Net.SlabTimes

/-!
# The chessboard estimate for closed histories on a torus of any dimension

`V` is a finite set of variables with values in a finite set `X`. A closed history gives to each of
them a value at each of the times `ℤ/(2 ℓ_t r)`. The *cells* are the points `b` of a torus
`∏_{j ∈ J} ℤ/2ℓ_j`, with a length for each direction, where one direction `t ∈ J` is the time:
`b` is a cell in space, for example a cube, in
the slab `b t` of `r` steps. It sees the variables in `side b` at the times `0, …, r` of its slab.
Some variables may live on the steps and not on the times, such as marks of the updates
(`slot`). These are seen at the steps `0, …, r - 1`, and belong to one slab.

`LGT.SlabChessboard.Geometry` is this geometry, with a reflection of the variables and their values
for each reflection of the torus in space. A reflection fixes the variables, with their values, that
belong to cells on both sides of its planes. A function `Φ b s` of the history `s` in the cell `b`,
with values of any kind, is *invariant* (`LGT.SlabChessboard.Geometry.IsInvariant`) if it depends on
what the cell sees only and does not change under the reflections in space and the reversal of the
time. Weights and properties of cells are treated alike: a function of invariant functions is
invariant (`LGT.SlabChessboard.Geometry.IsInvariant.comp₂`).

* `LGT.SlabChessboard.Geometry.sq_total_le`: for factors `F b v s ≥ 0` that are invariant for every
  symbol `v`, the sum over the histories of `∏_b F b (f b)` is **reflection positive** in all
  directions, in the form of a Schwarz inequality.
* `LGT.SlabChessboard.Geometry.total_pow_le`: **the chessboard estimate**
  `(total f) ^ N ≤ ∏_b total (constant pattern f b)`, `N` the number of the cells.
* `LGT.SlabChessboard.Geometry.sum_property_le`: **for a weight `∏_b w b` and any property `B` of
  cells, both invariant: if the histories for which all cells have the property have at most the
  part `v ^ N` of the total weight `Z`, then those for which all cells of a set `A` have it have at
  most the weight `Z v ^ #A`.**
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.SlabChessboard

open HistoryCells

variable {J V X : Type*} [DecidableEq J] {ℓ : J → ℕ} [∀ i, NeZero (ℓ i)]

/-- **The geometry of the cells**, with the reflections in space. -/
structure Geometry {J : Type*} [DecidableEq J] (ℓ : J → ℕ) [∀ i, NeZero (ℓ i)] (V X : Type*) where
  /-- The direction of time. -/
  t : J
  /-- The variables that a cell sees. -/
  side : ((i : J) → ZMod (2 * ℓ i)) → Finset V
  /-- The variables that live on the steps and not on the times. -/
  slot : V → Bool
  /-- The reflection of the variables. -/
  move : (i : J) → ZMod (2 * ℓ i) → V → V
  /-- The reflection of the values. -/
  value : (i : J) → ZMod (2 * ℓ i) → V → X → X
  side_time : ∀ c b, side (reflectAt t c b) = side b
  move_move : ∀ i c e, i ≠ t → move i c (move i c e) = e
  value_value : ∀ i c e y, i ≠ t → value i c e (value i c (move i c e) y) = y
  slot_move : ∀ i c e, i ≠ t → slot (move i c e) = slot e
  side_move : ∀ i c b e, i ≠ t → e ∈ side b → move i c e ∈ side (reflectAt i c b)
  plane : ∀ i c b b' e, i ≠ t → e ∈ side b → e ∈ side b' → IsRight c (b i) → ¬ IsRight c (b' i) →
    move i c e = e ∧ ∀ y, value i c e y = y

namespace Geometry

variable (Γ : Geometry ℓ V X)

/-- The reversal of the time in a slab of `r` steps. -/
def reverse (r : ℕ) (s : ℕ → V → X) (j : ℕ) (e : V) : X :=
  if Γ.slot e then s (r - 1 - j) e else s (r - j) e

/-- The last place in a slab at which a variable is seen. -/
def last (r : ℕ) (e : V) : ℕ := if Γ.slot e then r - 1 else r

/-- **Functions of the history in a cell** that depend on what the cell sees only, and do not change
under the reflections. -/
structure IsInvariant (r : ℕ) {α : Type*} (Φ : ((i : J) → ZMod (2 * ℓ i)) → (ℕ → V → X) → α) :
    Prop where
  congr : ∀ b s s', (∀ e ∈ Γ.side b, ∀ j ≤ Γ.last r e, s j e = s' j e) → Φ b s = Φ b s'
  time : ∀ c b s, Φ (reflectAt Γ.t c b) (Γ.reverse r s) = Φ b s
  space : ∀ i c b s, i ≠ Γ.t →
    Φ (reflectAt i c b) (fun j e ↦ Γ.value i c e (s j (Γ.move i c e))) = Φ b s

theorem IsInvariant.comp₂ {Γ : Geometry ℓ V X} {r : ℕ} {α β γ : Type*}
    {Φ : ((i : J) → ZMod (2 * ℓ i)) → (ℕ → V → X) → α}
    {Ψ : ((i : J) → ZMod (2 * ℓ i)) → (ℕ → V → X) → β}
    (hΦ : Γ.IsInvariant r Φ) (hΨ : Γ.IsInvariant r Ψ) (f : α → β → γ) :
    Γ.IsInvariant r fun b s ↦ f (Φ b s) (Ψ b s) where
  congr b s s' h := by rw [hΦ.congr b s s' h, hΨ.congr b s s' h]
  time c b s := by rw [hΦ.time, hΨ.time]
  space i c b s hi := by rw [hΦ.space i c b s hi, hΨ.space i c b s hi]

/-! ### The sum over the histories -/

variable {r : ℕ} [NeZero r] {W : Type*}

/-- What a history does in the slab `n`. -/
def slab (g : V × ZMod (2 * ℓ Γ.t * r) → X) (n : ZMod (2 * ℓ Γ.t)) (j : ℕ) (e : V) : X :=
  g (e, slabStart (ℓ Γ.t) r n + j)

/-- The factor of a cell. -/
def factor (r : ℕ) [NeZero r] (F : ((i : J) → ZMod (2 * ℓ i)) → W → (ℕ → V → X) → ℝ)
    (b : (i : J) → ZMod (2 * ℓ i)) (v : W) (g : V × ZMod (2 * ℓ Γ.t * r) → X) : ℝ :=
  F b v (Γ.slab g (b Γ.t))

/-- The closed cell. -/
def closed (r : ℕ) [NeZero r] (b : (i : J) → ZMod (2 * ℓ i)) : Set (V × ZMod (2 * ℓ Γ.t * r)) :=
  {k | k.1 ∈ Γ.side b ∧ ∃ j ≤ Γ.last r k.1, k.2 = slabStart (ℓ Γ.t) r (b Γ.t) + (j : ℕ)}

theorem last_le (r : ℕ) (e : V) : Γ.last r e ≤ r := by
  unfold last
  split_ifs <;> omega

variable [Fintype J] [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- **The sum over the closed histories** for a pattern `f` of symbols. -/
def total (r : ℕ) [NeZero r] (F : ((i : J) → ZMod (2 * ℓ i)) → W → (ℕ → V → X) → ℝ)
    (f : ((i : J) → ZMod (2 * ℓ i)) → W) : ℝ :=
  ∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, ∏ b, F b (f b) (Γ.slab g (b Γ.t))

variable {Γ} {F : ((i : J) → ZMod (2 * ℓ i)) → W → (ℕ → V → X) → ℝ}

theorem total_nonneg (h0 : ∀ b v s, 0 ≤ F b v s) (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    0 ≤ Γ.total r F f := sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ h0 _ _ _

theorem factor_congr (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) (b : (i : J) → ZMod (2 * ℓ i)) (v : W)
    {g g' : V × ZMod (2 * ℓ Γ.t * r) → X} (h : ∀ k ∈ Γ.closed r b, g k = g' k) :
    Γ.factor r F b v g = Γ.factor r F b v g' :=
  (H v).congr _ _ _ fun e he j hj ↦ h (e, slabStart (ℓ Γ.t) r (b Γ.t) + (j : ℕ)) ⟨he, j, hj, rfl⟩

/-- The common part of the reflections. -/
theorem sq_total_le_of (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) (i : J) (c : ZMod (2 * ℓ i))
    (θ : V × ZMod (2 * ℓ Γ.t * r) → V × ZMod (2 * ℓ Γ.t * r)) (τ : V × ZMod (2 * ℓ Γ.t * r) → X → X)
    (hθ : ∀ k, θ (θ k) = k) (hτ : ∀ k y, τ k (τ (θ k) y) = y)
    (hinv : ∀ b v g, Γ.factor r F (reflectAt i c b) v (fun k ↦ τ k (g (θ k))) =
      Γ.factor r F b v g)
    (hsupp : ∀ b k, k ∈ Γ.closed r b → θ k ∈ Γ.closed r (reflectAt i c b))
    (hplane : ∀ k b b', k ∈ Γ.closed r b → k ∈ Γ.closed r b' →
      IsRight c (b i) → ¬ IsRight c (b' i) → θ k = k ∧ ∀ y, τ k y = y)
    (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    Γ.total r F f ^ 2 ≤ Γ.total r F (foldAt i c f) *
      Γ.total r F (foldAt i c (f ∘ reflectAt i c)) := by
  have hinvol : ∀ b : (i : J) → ZMod (2 * ℓ i), reflectAt i c (reflectAt i c b) = b := fun b ↦ by
    simp [reflectAt, reflect_reflect]
  refine (ReflectedProduct.sq_le (Γ.factor r F) (fun b ↦ IsRight c (b i)) (Γ.closed r)
    (Involutive.toPerm _ hinvol) θ τ (fun b v g g' ↦ factor_congr H b v) (fun b ↦ ?_) hinvol hθ hτ
      hinv hsupp hplane f).trans_eq ?_
  · change IsRight c (reflectAt i c b i) ↔ _
    rw [reflectAt, update_self]
    exact isRight_reflect c (b i)
  · refine congrArg₂ (· * ·) rfl (congrArg (Γ.total r F) (funext fun b ↦ ?_))
    simp only [foldAt, comp_apply, hinvol]
    rfl

/-- The reflection of the place `j` of a variable in a slab. -/
theorem reflect_place (c n : ZMod (2 * ℓ Γ.t)) (e : V) {j : ℕ} (hj : j ≤ Γ.last r e) :
    slabStart (ℓ Γ.t) r (2 * (c + 1)) - (if Γ.slot e then 1 else 0) - (slabStart (ℓ Γ.t) r n + j) =
      slabStart (ℓ Γ.t) r (reflect c n) + ((Γ.last r e - j : ℕ) : ZMod (2 * ℓ Γ.t * r)) := by
  have hr : 1 ≤ r := NeZero.pos r
  have h1 : (2 * (c + 1) : ZMod (2 * ℓ Γ.t)) = reflect c n + n + 1 := by unfold reflect; ring
  rw [h1, map_add, map_add, slabStart_one, Nat.cast_sub hj]
  unfold last
  split_ifs
  · rw [Nat.cast_sub hr, Nat.cast_one]
    ring
  · ring

/-- **The reflections of the time.** -/
theorem sq_total_le_time (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) (c : ZMod (2 * ℓ Γ.t))
    (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    Γ.total r F f ^ 2 ≤ Γ.total r F (foldAt Γ.t c f) *
      Γ.total r F (foldAt Γ.t c (f ∘ reflectAt Γ.t c)) := by
  set u : V → ZMod (2 * ℓ Γ.t * r) := fun e ↦
    slabStart (ℓ Γ.t) r (2 * (c + 1)) - (if Γ.slot e then 1 else 0) with hu
  refine sq_total_le_of H Γ.t c (fun k ↦ (k.1, u k.1 - k.2)) (fun _ y ↦ y)
    (fun k ↦ by simp) (fun _ _ ↦ rfl) (fun b v g ↦ ?_) (fun b k hk ↦ ?_)
      (fun k b b' hk hk' hb hb' ↦ ⟨?_, fun _ ↦ rfl⟩) f
  · rw [factor, factor, ← (H v).time c b (Γ.slab g (b Γ.t))]
    refine (H v).congr _ _ _ fun e _ j hj ↦ ?_
    have h1 := reflect_place (Γ := Γ) c (reflect c (b Γ.t)) e hj
    rw [reflect_reflect] at h1
    simp only [slab, reflectAt, update_self, reverse]
    rw [hu, h1]
    unfold last at hj ⊢
    split_ifs <;> rfl
  · obtain ⟨h1, j, hj, h2⟩ := hk
    refine ⟨Γ.side_time c b ▸ h1, Γ.last r k.1 - j, Nat.sub_le _ _, ?_⟩
    dsimp only
    rw [h2, hu, reflect_place c _ _ hj, reflectAt, update_self]
  · obtain ⟨-, j, hj, h2⟩ := hk
    obtain ⟨-, j', hj', h2'⟩ := hk'
    have hne : b Γ.t ≠ b' Γ.t := fun h ↦ hb' (h ▸ hb)
    have h5 := eq_of_mem_slabs (hj.trans (Γ.last_le r _)) (hj'.trans (Γ.last_le r _))
      (h2.symm.trans h2') hne
    have hr : 1 ≤ r := NeZero.pos r
    have key : ∀ m j, k.2 = slabStart (ℓ Γ.t) r m → k.2 = slabStart (ℓ Γ.t) r (m - 1) + (j : ℕ) →
        j ≤ Γ.last r k.1 → ¬ (IsRight c m ↔ IsRight c (m - 1)) → (k.1, u k.1 - k.2) = k :=
      fun m j hm hm' hj h ↦ by
        refine Prod.ext rfl ?_
        dsimp only
        unfold last at hj
        rw [hu]
        dsimp only
        split_ifs at hj ⊢ with hs
        · exact absurd (hm.symm.trans hm') (slabStart_ne_of_lt m (by omega))
        · rw [sub_zero, hm, ← map_sub, two_mul_eq_of_straddle h]
    rcases h5 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine key (b Γ.t) j' (h2.trans h4) (h3 ▸ h2') hj' fun h ↦ hb' ?_
      rw [h3]
      exact h.1 hb
    · refine key (b' Γ.t) j (h2.trans h4) (h3 ▸ h2) hj fun h ↦ hb' (h.2 ?_)
      rw [← h3]
      exact hb

/-- The reflections in space. -/
theorem sq_total_le_space (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) {i : J} (hi : i ≠ Γ.t)
    (c : ZMod (2 * ℓ i)) (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    Γ.total r F f ^ 2 ≤ Γ.total r F (foldAt i c f) *
      Γ.total r F (foldAt i c (f ∘ reflectAt i c)) := by
  have h2 : ∀ b : (i : J) → ZMod (2 * ℓ i), reflectAt i c b Γ.t = b Γ.t := fun b ↦ by
    rw [reflectAt, update_of_ne hi.symm]
  refine sq_total_le_of H i c (fun k ↦ (Γ.move i c k.1, k.2)) (fun k ↦ Γ.value i c k.1)
    (fun k ↦ by simp [Γ.move_move i c _ hi]) (fun k y ↦ Γ.value_value i c _ y hi)
      (fun b v g ↦ ?_) (fun b k hk ↦ ?_) (fun k b b' hk hk' hb hb' ↦ ?_) f
  · rw [factor, factor, h2]
    exact (H v).space i c b (Γ.slab g (b Γ.t)) hi
  · obtain ⟨h1, j, hj, h3⟩ := hk
    refine ⟨Γ.side_move i c b _ hi h1, j, ?_, by rw [h2]; exact h3⟩
    simpa only [last, Γ.slot_move i c _ hi] using hj
  · obtain ⟨h3, h4⟩ := Γ.plane i c b b' k.1 hi hk.1 hk'.1 hb hb'
    exact ⟨Prod.ext h3 rfl, h4⟩

/-- **Reflection positivity in all directions.** -/
theorem sq_total_le (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) (i : J) (c : ZMod (2 * ℓ i))
    (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    Γ.total r F f ^ 2 ≤ Γ.total r F (foldAt i c f) *
      Γ.total r F (foldAt i c (f ∘ reflectAt i c)) := by
  by_cases hi : i = Γ.t
  · subst hi
    exact sq_total_le_time H c f
  · exact sq_total_le_space H hi c f

/-- **The chessboard estimate.** -/
theorem total_pow_le [Finite W] (h0 : ∀ b v s, 0 ≤ F b v s)
    (H : ∀ v, Γ.IsInvariant r fun b ↦ F b v) (f : ((i : J) → ZMod (2 * ℓ i)) → W) :
    Γ.total r F f ^ Fintype.card ((i : J) → ZMod (2 * ℓ i)) ≤ ∏ y, Γ.total r F fun _ ↦ f y :=
  chessboard_torus (Γ.total r F) (total_nonneg h0) (sq_total_le H) f

open scoped Classical in
/-- **Many cells with a property are improbable**, if the histories for which all cells have it have
at most the part `v ^ N` of the total weight. -/
theorem sum_property_le {w : ((i : J) → ZMod (2 * ℓ i)) → (ℕ → V → X) → ℝ}
    {B : ((i : J) → ZMod (2 * ℓ i)) → (ℕ → V → X) → Prop} (h0 : ∀ b s, 0 ≤ w b s)
    (hw : Γ.IsInvariant r w) (hB : Γ.IsInvariant r B) {v : ℝ} (hv : 0 ≤ v)
    (h : ∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, (if ∀ b, B b (Γ.slab g (b Γ.t)) then
        ∏ b, w b (Γ.slab g (b Γ.t)) else 0) ≤
      (∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, ∏ b, w b (Γ.slab g (b Γ.t))) *
        v ^ Fintype.card ((i : J) → ZMod (2 * ℓ i))) (A : Finset ((i : J) → ZMod (2 * ℓ i))) :
    ∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, (if ∀ b ∈ A, B b (Γ.slab g (b Γ.t)) then
        ∏ b, w b (Γ.slab g (b Γ.t)) else 0) ≤
      (∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, ∏ b, w b (Γ.slab g (b Γ.t))) * v ^ #A := by
  set F : ((i : J) → ZMod (2 * ℓ i)) → Bool → (ℕ → V → X) → ℝ := fun b u s ↦
    if u = true → B b s then w b s else 0 with hF
  have hF0 : ∀ b u s, 0 ≤ F b u s := fun b u s ↦ by
    simp only [hF]
    split_ifs
    exacts [h0 b s, le_rfl]
  have H : ∀ u, Γ.IsInvariant r fun b ↦ F b u := fun u ↦
    hw.comp₂ hB fun x p ↦ if u = true → p then x else 0
  have key : ∀ A : Finset ((i : J) → ZMod (2 * ℓ i)), Γ.total r F (fun b ↦ decide (b ∈ A)) =
      ∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, (if ∀ b ∈ A, B b (Γ.slab g (b Γ.t)) then
        ∏ b, w b (Γ.slab g (b Γ.t)) else 0) := fun A ↦ sum_congr rfl fun g _ ↦ by
    simp only [hF, decide_eq_true_eq]
    by_cases h : ∀ b ∈ A, B b (Γ.slab g (b Γ.t))
    · rw [ite_eq_left h]
      exact prod_congr rfl fun b _ ↦ ite_eq_left (h b)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨b, hb, h⟩ := h
      exact prod_eq_zero (mem_univ b) (ite_eq_right fun h' ↦ h (h' hb))
  set z := ∑ g : V × ZMod (2 * ℓ Γ.t * r) → X, ∏ b, w b (Γ.slab g (b Γ.t)) with hz
  set n := Fintype.card ((i : J) → ZMod (2 * ℓ i)) with hn
  have hz0 : 0 ≤ z := sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ h0 _ _
  have h1 : Γ.total r F (fun _ ↦ true) ≤ z * v ^ n := by
    have := key univ
    simp only [mem_univ, decide_true, forall_true_left] at this
    rw [this]
    exact h
  have h2 : Γ.total r F (fun _ ↦ false) = z := by
    have := key ∅
    simpa using this
  have h3 := total_pow_le hF0 H fun b ↦ decide (b ∈ A)
  rw [← key A]
  refine le_of_pow_le_pow_left₀ (n := n) Fintype.card_ne_zero (by positivity) (h3.trans ?_)
  rw [← prod_mul_prod_compl A]
  have h4 : ∏ y ∈ A, Γ.total r F (fun _ ↦ decide (y ∈ A)) ≤ (z * v ^ n) ^ #A :=
    (prod_le_prod₀ (fun _ _ ↦ total_nonneg hF0 _) fun y hy ↦ by
      rw [decide_eq_true hy]; exact h1).trans_eq (prod_const _)
  have h5 : ∏ y ∈ Aᶜ, Γ.total r F (fun _ ↦ decide (y ∈ A)) = z ^ #Aᶜ :=
    (prod_congr rfl fun y hy ↦ by rw [decide_eq_false (mem_compl.1 hy), h2]).trans (prod_const _)
  rw [h5]
  calc _ ≤ (z * v ^ n) ^ #A * z ^ #Aᶜ := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = z ^ (#A + #Aᶜ) * (v ^ #A) ^ n := by
        rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, mul_comm n]
        ring
    _ = _ := by rw [card_add_card_compl, mul_pow]

end Geometry

end LGT.SlabChessboard

end
