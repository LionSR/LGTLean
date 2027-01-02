/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CellChessboard

/-!
# The chessboard estimate for closed histories of any length

`LGTLean/Examples/CellChessboard.lean` treats closed histories on the `L × L` torus with `L` slabs
in time, `L = 2 ℓ`. Here the number of the slabs is any even number `2 m`. The factors of the cells
are the same, and so is the condition `LGT.CellChessboard.IsReflective` on them, which does not
mention the number of the slabs.

* `LGT.CellChessboard.longTotal`: the sum over the closed histories for a pattern of symbols, one
  for each plaquette and slab.
* `LGT.CellChessboard.longTotal_pow_le`: **the chessboard estimate.**
* `LGT.CellChessboard.longTotal_le_pow_mul`: **so if the symbol `true` everywhere has at most the
  part `v ^ (number of the cells)` of the total weight, then `true` in a set `A` of cells has at
  most the part `v ^ #A`.**

The length is needed for spectral gaps: there the time goes to infinity for a fixed `L`.
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.CellChessboard

open HistoryCells

variable {ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r] {V X : Type*} [Fintype V] [DecidableEq V]
  [Fintype X] [DecidableEq X]

/-- The cells: a plaquette and one of `2 m` slabs. -/
abbrev LongCell (ℓ m : ℕ) : Type := Plaq ℓ × ZMod (2 * m)

/-- The factor of a cell. -/
def longFactor (r : ℕ) [NeZero r] (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ) (b : LongCell ℓ m)
    (v : Bool) (g : V × ZMod (2 * m * r) → X) : ℝ := F b.1 v (slab g b.2)

/-- The closed cell. -/
def longClosed (r : ℕ) [NeZero r] (side : Plaq ℓ → Finset V) (b : LongCell ℓ m) :
    Set (V × ZMod (2 * m * r)) :=
  {i | i.1 ∈ side b.1 ∧ ∃ j ≤ r, i.2 = slabStart m r b.2 + (j : ℕ)}

/-- **The sum over the closed histories** with `2 m` slabs for a pattern of symbols. -/
def longTotal (r : ℕ) [NeZero r] (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ)
    (f : LongCell ℓ m → Bool) : ℝ :=
  ReflectedProduct.total (I := V × ZMod (2 * m * r)) (Y := X) (longFactor r F) f

variable {side : Plaq ℓ → Finset V} {F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ}

theorem longTotal_eq (f : LongCell ℓ m → Bool) :
    longTotal r F f = ∑ g : V × ZMod (2 * m * r) → X, ∏ b, F b.1 (f b) (slab g b.2) := rfl

theorem longTotal_nonneg (H : IsReflective r side F) (f : LongCell ℓ m → Bool) :
    0 ≤ longTotal r F f := sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ H.nonneg _ _ _

theorem longFactor_congr (H : IsReflective r side F) (b : LongCell ℓ m) (v : Bool)
    {g g' : V × ZMod (2 * m * r) → X} (h : ∀ i ∈ longClosed r side b, g i = g' i) :
    longFactor r F b v g = longFactor r F b v g' :=
  H.congr _ _ _ _ fun j hj e he ↦ h (e, slabStart m r b.2 + (j : ℕ)) ⟨he, j, hj, rfl⟩

open scoped Classical in
/-- **The reflections of the time.** -/
theorem sq_longTotal_le_time (H : IsReflective r side F) (c : ZMod (2 * m))
    (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ 2 ≤
      longTotal r F (fun b ↦ if IsRight c b.2 then f b else f (b.1, reflect c b.2)) *
        longTotal r F fun b ↦ if IsRight c b.2 then f (b.1, reflect c b.2) else f b := by
  set u : ZMod (2 * m * r) := slabStart m r (2 * (c + 1)) with hu
  have hrefl : ∀ (n : ZMod (2 * m)) (j : ℕ), j ≤ r →
      u - (slabStart m r n + j) = slabStart m r (reflect c n) + ((r - j : ℕ) : ZMod (2 * m * r)) :=
    fun n j hj ↦ by
      have h1 : (2 * (c + 1) : ZMod (2 * m)) = reflect c n + n + 1 := by unfold reflect; ring
      rw [hu, h1, map_add, map_add, slabStart_one, Nat.cast_sub hj]
      ring
  refine ReflectedProduct.sq_le (longFactor r F) (fun b ↦ IsRight c b.2) (longClosed r side)
    (Involutive.toPerm (fun b : LongCell ℓ m ↦ (b.1, reflect c b.2))
      fun b ↦ Prod.ext rfl (reflect_reflect c b.2)) (fun k ↦ (k.1, u - k.2)) (fun _ y ↦ y)
    (fun b v g g' ↦ longFactor_congr H b v) (fun b ↦ isRight_reflect c b.2)
      (fun b ↦ Prod.ext rfl (reflect_reflect c b.2)) (fun k ↦ by simp) (fun _ _ ↦ rfl)
        (fun b v g ↦ ?_)
        (fun b k hk ↦ ?_) (fun k b b' hk hk' hb hb' ↦ ⟨?_, fun _ ↦ rfl⟩) f
  · have h2 : ∀ j ≤ r, slab (fun k : V × ZMod (2 * m * r) ↦ g (k.1, u - k.2))
        (reflect c b.2) j = slab g b.2 (r - j) := fun j hj ↦ funext fun e ↦ by
      simp only [slab]
      rw [hrefl _ j hj, reflect_reflect]
    change F b.1 v (slab _ (reflect c b.2)) = F b.1 v (slab g b.2)
    rw [← H.reverse _ v (slab g b.2)]
    exact H.congr _ _ _ _ fun j hj e _ ↦ congrFun (h2 j hj) e
  · obtain ⟨h1, j, hj, h2⟩ := hk
    refine ⟨h1, r - j, Nat.sub_le _ _, ?_⟩
    change u - k.2 = slabStart m r (reflect c b.2) + _
    rw [h2, hrefl _ j hj]
  · obtain ⟨-, j, hj, h2⟩ := hk
    obtain ⟨-, j', hj', h2'⟩ := hk'
    have hne : b.2 ≠ b'.2 := fun h ↦ hb' (h ▸ hb)
    have key : ∀ n, k.2 = slabStart m r n → ¬ (IsRight c n ↔ IsRight c (n - 1)) →
        (k.1, u - k.2) = k := fun n hn h ↦ by
      refine Prod.ext rfl ?_
      dsimp only
      rw [hn, hu, ← map_sub, two_mul_eq_of_straddle h]
    rcases eq_of_mem_slabs hj hj' (h2.symm.trans h2') hne with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine key b.2 (h2.trans h4) fun h ↦ hb' ?_
      rw [h3]
      exact h.1 hb
    · refine key b'.2 (h2.trans h4) fun h ↦ hb' (h.2 ?_)
      rw [← h3]
      exact hb

open scoped Classical in
/-- **The reflections in space.** -/
theorem sq_longTotal_le_space {ρ : Plaq ℓ → Plaq ℓ} {S : Plaq ℓ → Prop} {θ : V → V}
    {τ : V → X → X} (H : IsReflective r side F) (h : IsReflection side F ρ S θ τ)
    (hρ : ∀ p, ρ (ρ p) = p) (hS : ∀ p, S (ρ p) ↔ ¬ S p) (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ 2 ≤ longTotal r F (fun b ↦ if S b.1 then f b else f (ρ b.1, b.2)) *
      longTotal r F fun b ↦ if S b.1 then f (ρ b.1, b.2) else f b := by
  refine ReflectedProduct.sq_le (longFactor r F) (fun b ↦ S b.1) (longClosed r side)
    (Involutive.toPerm (fun b : LongCell ℓ m ↦ (ρ b.1, b.2)) fun b ↦ Prod.ext (hρ b.1) rfl)
      (fun k ↦ (θ k.1, k.2)) (fun k ↦ τ k.1) (fun b v g g' ↦ longFactor_congr H b v)
        (fun b ↦ hS b.1) (fun b ↦ Prod.ext (hρ b.1) rfl) (fun k ↦ by simp [h.invol])
          (fun k y ↦ h.value _ _) (fun b v g ↦ h.factor b.1 v (slab g b.2)) (fun b k hk ↦ ?_)
            (fun k b b' hk hk' hb hb' ↦ ?_) f
  · obtain ⟨h1, j, hj, h3⟩ := hk
    exact ⟨h.side_mem _ _ h1, j, hj, h3⟩
  · obtain ⟨h3, h4⟩ := h.plane k.1 _ _ hk.1 hk'.1 hb hb'
    exact ⟨Prod.ext h3 rfl, h4⟩

/-! ### The estimate -/

/-- One direction after the other: the time. -/
theorem longTotal_pow_time (H : IsReflective r side F) (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ (2 * m) ≤ ∏ n, longTotal r F fun b : LongCell ℓ m ↦ f (b.1, n) := by
  classical
  refine chessboard (ℓ := m) (fun h : ZMod (2 * m) → Plaq ℓ → Bool ↦
    longTotal r F fun b : LongCell ℓ m ↦ h b.2 b.1) (fun h ↦ longTotal_nonneg H _)
      (fun c h ↦ (sq_longTotal_le_time H c _).trans_eq ?_) fun n p ↦ f (p, n)
  refine congrArg₂ (fun u v ↦ longTotal r F u * longTotal r F v) ?_ ?_ <;> funext b <;>
    simp only [ReflectionMaximum.fold, comp_apply, reflect_reflect] <;> split_ifs <;> rfl

/-- The first direction of space. -/
theorem longTotal_pow_first (H : IsReflective r side F) (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ (2 * ℓ) ≤
      ∏ a, longTotal r F fun b : LongCell ℓ m ↦ f ((a, b.1.2), b.2) := by
  classical
  refine chessboard (ℓ := ℓ) (fun h : ZMod (2 * ℓ) → ZMod (2 * ℓ) × ZMod (2 * m) → Bool ↦
    longTotal r F fun b : LongCell ℓ m ↦ h b.1.1 (b.1.2, b.2)) (fun h ↦ longTotal_nonneg H _)
      (fun c h ↦ ?_) fun a y ↦ f ((a, y.1), y.2)
  obtain ⟨θ, τ, h1⟩ := H.first c
  refine (sq_longTotal_le_space H h1 (fun p ↦ by simp)
    (fun p ↦ isRight_reflect c p.1) _).trans_eq ?_
  refine congrArg₂ (fun u v ↦ longTotal r F u * longTotal r F v) ?_ ?_ <;> funext b <;>
    simp only [ReflectionMaximum.fold, comp_apply, reflect_reflect] <;> split_ifs <;> rfl

/-- The second direction of space. -/
theorem longTotal_pow_second (H : IsReflective r side F) (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ (2 * ℓ) ≤
      ∏ a, longTotal r F fun b : LongCell ℓ m ↦ f ((b.1.1, a), b.2) := by
  classical
  refine chessboard (ℓ := ℓ) (fun h : ZMod (2 * ℓ) → ZMod (2 * ℓ) × ZMod (2 * m) → Bool ↦
    longTotal r F fun b : LongCell ℓ m ↦ h b.1.2 (b.1.1, b.2)) (fun h ↦ longTotal_nonneg H _)
      (fun c h ↦ ?_) fun a y ↦ f ((y.1, a), y.2)
  obtain ⟨θ, τ, h1⟩ := H.second c
  refine (sq_longTotal_le_space H h1 (fun p ↦ by simp)
    (fun p ↦ isRight_reflect c p.2) _).trans_eq ?_
  refine congrArg₂ (fun u v ↦ longTotal r F u * longTotal r F v) ?_ ?_ <;> funext b <;>
    simp only [ReflectionMaximum.fold, comp_apply, reflect_reflect] <;> split_ifs <;> rfl

/-- **The chessboard estimate.** -/
theorem longTotal_pow_le (H : IsReflective r side F) (f : LongCell ℓ m → Bool) :
    longTotal r F f ^ Fintype.card (LongCell ℓ m) ≤
      ∏ b : LongCell ℓ m, longTotal r F fun _ : LongCell ℓ m ↦ f b := by
  have hc : Fintype.card (LongCell ℓ m) = 2 * m * (2 * ℓ) * (2 * ℓ) := by
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have h0 := longTotal_nonneg (m := m) (r := r) H
  calc _ = ((longTotal r F f ^ (2 * m)) ^ (2 * ℓ)) ^ (2 * ℓ) := by 
        rw [hc, pow_mul _ (2 * m * (2 * ℓ)) (2 * ℓ), pow_mul _ (2 * m) (2 * ℓ)]
    _ ≤ ((∏ n, longTotal r F fun b : LongCell ℓ m ↦ f (b.1, n)) ^ (2 * ℓ)) ^ (2 * ℓ) := by
        have := h0 f
        gcongr
        exact longTotal_pow_time H f
    _ ≤ (∏ n, ∏ a, longTotal r F fun b : LongCell ℓ m ↦ f ((a, b.1.2), n)) ^ (2 * ℓ) := by
        refine pow_le_pow_left₀ (pow_nonneg (prod_nonneg fun _ _ ↦ h0 _) _) ?_ _
        rw [← prod_pow]
        exact prod_le_prod₀ (fun _ _ ↦ pow_nonneg (h0 _) _) fun n _ ↦
          longTotal_pow_first H fun b ↦ f (b.1, n)
    _ ≤ ∏ n, ∏ a, ∏ a', longTotal r F fun _ : LongCell ℓ m ↦ f ((a, a'), n) := by
        rw [← prod_pow]
        refine prod_le_prod₀ (fun _ _ ↦ pow_nonneg (prod_nonneg fun _ _ ↦ h0 _) _) fun n _ ↦ ?_
        rw [← prod_pow]
        exact prod_le_prod₀ (fun _ _ ↦ pow_nonneg (h0 _) _) fun a _ ↦
          longTotal_pow_second H fun b ↦ f ((a, b.1.2), n)
    _ = _ := by
        rw [Fintype.prod_prod_type, prod_comm' (t' := univ) (s' := fun _ ↦ univ) (by simp)]
        rw [Fintype.prod_prod_type]
        exact prod_congr rfl fun a _ ↦ prod_comm

/-- **Many cells with the symbol `true` are improbable**, if this symbol everywhere has at most the
part `v ^ (number of the cells)` of the total weight. -/
theorem longTotal_le_pow_mul (H : IsReflective r side F) {v : ℝ} (hv : 0 ≤ v)
    (h : longTotal r F (fun _ : LongCell ℓ m ↦ true) ≤
      longTotal r F (fun _ : LongCell ℓ m ↦ false) * v ^ Fintype.card (LongCell ℓ m))
    (A : Finset (LongCell ℓ m)) :
    longTotal r F (fun b ↦ decide (b ∈ A)) ≤
      longTotal r F (fun _ : LongCell ℓ m ↦ false) * v ^ #A := by
  set z := longTotal r F (fun _ : LongCell ℓ m ↦ false) with hz
  set n := Fintype.card (LongCell ℓ m) with hn
  have hz0 : 0 ≤ z := longTotal_nonneg H _
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have h1 : longTotal r F (fun b ↦ decide (b ∈ A)) ^ n ≤
      longTotal r F (fun _ : LongCell ℓ m ↦ true) ^ #A * z ^ #Aᶜ := by
    refine (longTotal_pow_le H _).trans_eq ?_
    rw [← prod_mul_prod_compl A]
    congr 1
    · exact (prod_congr rfl fun y hy ↦ congrArg (longTotal r F)
        (funext fun _ : LongCell ℓ m ↦ decide_eq_true hy)).trans (prod_const _)
    · exact (prod_congr rfl fun y hy ↦ congrArg (longTotal r F)
        (funext fun _ : LongCell ℓ m ↦ decide_eq_false (mem_compl.1 hy))).trans (prod_const _)
  refine le_of_pow_le_pow_left₀ hn0 (by positivity) (h1.trans ?_)
  calc _ ≤ (z * v ^ n) ^ #A * z ^ #Aᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (longTotal_nonneg H _) h _) (by positivity)
    _ = z ^ (#A + #Aᶜ) * (v ^ #A) ^ n := by
        rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, mul_comm n]
        ring
    _ = _ := by rw [card_add_card_compl, mul_pow]

end LGT.CellChessboard

end
