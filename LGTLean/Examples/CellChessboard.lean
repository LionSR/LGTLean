/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryBadCells

/-!
# The chessboard estimate for closed histories of any variables on a torus

`V` is a finite set of variables with values in `X`, for example the links of the `L × L` torus,
`L = 2 ℓ`, or its links and vertices. A closed history gives to each of them a value at each of the
times `ℤ/(L r)`. For every plaquette `p` there is a set `side p` of variables. A *cell* is a
plaquette in a slab of `r` steps, as in `LGTLean/Examples/HistoryChessboard.lean`, and has a factor
`F p v s ≥ 0` that depends on the values `s 0, …, s r` of the variables in `side p` during the slab,
and on a symbol `v`.

`LGT.CellChessboard.IsReflective`: the factors are invariant under the reversal of the time and
under the reflections of the torus in the two directions of space, where a reflection fixes the
variables, with their values, that belong to cells on both sides of its planes.

* `LGT.CellChessboard.sq_total_le`: then the sum over the histories of the products of the factors
  is **reflection positive** in all three directions, in the form of a Schwarz inequality.
* `LGT.CellChessboard.total_pow_le`: **the chessboard estimate**: with `a` the sum with the symbol
  `true` for the cells in `A` and `false` for the others, `b` that with `true` everywhere and `z`
  that with `false` everywhere, `a ^ L³ ≤ b ^ #A · z ^ (L³ - #A)`.
* `LGT.CellChessboard.total_le_pow_mul`: so if `b ≤ z v ^ L³`, then `a ≤ z v ^ #A`.

For links alone this is `LGT.HistoryCells.closedSum_pow_le`, which is older; the statements on the
times are taken from there.
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.CellChessboard

open HistoryCells

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X]

/-- The plaquettes. -/
abbrev Plaq (ℓ : ℕ) : Type := ZMod (2 * ℓ) × ZMod (2 * ℓ)

/-- The configurations in the slab `n` of a closed history. -/
def slab (g : V × ZMod (2 * ℓ * r) → X) (n : ZMod (2 * ℓ)) (j : ℕ) (e : V) : X :=
  g (e, slabStart ℓ r n + j)

/-- **A reflection in space**: `θ` on the variables, `ρ` on the plaquettes, `τ` on the values. `S p`
says that `p` is on one side of the planes. -/
structure IsReflection (side : Plaq ℓ → Finset V) (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ)
    (ρ : Plaq ℓ → Plaq ℓ) (S : Plaq ℓ → Prop) (θ : V → V) (τ : V → X → X) : Prop where
  invol : ∀ e, θ (θ e) = e
  value : ∀ e y, τ e (τ (θ e) y) = y
  side_mem : ∀ p e, e ∈ side p → θ e ∈ side (ρ p)
  factor : ∀ p v s, F (ρ p) v (fun j e ↦ τ e (s j (θ e))) = F p v s
  plane : ∀ e p p', e ∈ side p → e ∈ side p' → S p → ¬ S p' → θ e = e ∧ ∀ y, τ e y = y

/-- **Factors of cells that are reflection positive.** -/
structure IsReflective (r : ℕ) (side : Plaq ℓ → Finset V)
    (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ) : Prop where
  nonneg : ∀ p v s, 0 ≤ F p v s
  congr : ∀ p v s s', (∀ j ≤ r, ∀ e ∈ side p, s j e = s' j e) → F p v s = F p v s'
  reverse : ∀ p v s, F p v (fun j ↦ s (r - j)) = F p v s
  first : ∀ c : ZMod (2 * ℓ), ∃ θ τ,
    IsReflection side F (fun p ↦ (2 * c + 1 - p.1, p.2)) (fun p ↦ IsRight c p.1) θ τ
  second : ∀ c : ZMod (2 * ℓ), ∃ θ τ,
    IsReflection side F (fun p ↦ (p.1, 2 * c + 1 - p.2)) (fun p ↦ IsRight c p.2) θ τ

/-- The factor of the cell `b`: the plaquette `(b 0, b 1)` in the slab `b 2`. -/
def factor (r : ℕ) [NeZero r] (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ) (b : Fin 3 → ZMod (2 * ℓ))
    (v : Bool) (g : V × ZMod (2 * ℓ * r) → X) : ℝ := F (b 0, b 1) v (slab g (b 2))

/-- The closed cell. -/
def closed (r : ℕ) [NeZero r] (side : Plaq ℓ → Finset V) (b : Fin 3 → ZMod (2 * ℓ)) :
    Set (V × ZMod (2 * ℓ * r)) :=
  {i | i.1 ∈ side (b 0, b 1) ∧ ∃ j ≤ r, i.2 = slabStart ℓ r (b 2) + (j : ℕ)}

/-- **The sum over the closed histories** for a pattern of symbols. -/
def total (r : ℕ) [NeZero r] (F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) : ℝ :=
  ReflectedProduct.total (I := V × ZMod (2 * ℓ * r)) (Y := X) (factor r F) f

variable {side : Plaq ℓ → Finset V} {F : Plaq ℓ → Bool → (ℕ → V → X) → ℝ}

theorem total_eq (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r F f = ∑ g : V × ZMod (2 * ℓ * r) → X, ∏ b, F (b 0, b 1) (f b) (slab g (b 2)) := rfl

theorem total_nonneg (H : IsReflective r side F) (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    0 ≤ total r F f := sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ H.nonneg _ _ _

theorem factor_congr (H : IsReflective r side F) (b : Fin 3 → ZMod (2 * ℓ)) (v : Bool)
    {g g' : V × ZMod (2 * ℓ * r) → X} (h : ∀ i ∈ closed r side b, g i = g' i) :
    factor r F b v g = factor r F b v g' :=
  H.congr _ _ _ _ fun j hj e he ↦ h (e, slabStart ℓ r (b 2) + (j : ℕ)) ⟨he, j, hj, rfl⟩

/-- The common part of the three reflections. -/
theorem sq_total_le_of (H : IsReflective r side F) (i : Fin 3) (c : ZMod (2 * ℓ))
    (θ : V × ZMod (2 * ℓ * r) → V × ZMod (2 * ℓ * r))
    (τ : V × ZMod (2 * ℓ * r) → X → X) (hθ : ∀ i, θ (θ i) = i)
    (hτ : ∀ i y, τ i (τ (θ i) y) = y)
    (hinv : ∀ b v g, factor r F (reflectAt i c b) v (fun i ↦ τ i (g (θ i))) = factor r F b v g)
    (hsupp : ∀ b k, k ∈ closed r side b → θ k ∈ closed r side (reflectAt i c b))
    (hplane : ∀ k b b', k ∈ closed r side b → k ∈ closed r side b' →
      IsRight c (b i) → ¬ IsRight c (b' i) → θ k = k ∧ ∀ y, τ k y = y)
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r F f ^ 2 ≤ total r F (foldAt i c f) * total r F (foldAt i c (f ∘ reflectAt i c)) := by
  refine (ReflectedProduct.sq_le (factor r F) (fun b ↦ IsRight c (b i)) (closed r side)
    (Involutive.toPerm _ (reflectAt_reflectAt i c)) θ τ (fun b v g g' ↦ factor_congr H b v)
      (fun b ↦ ?_) (reflectAt_reflectAt i c) hθ hτ hinv hsupp hplane f).trans_eq ?_
  · change IsRight c (reflectAt i c b i) ↔ _
    rw [reflectAt, update_self]
    exact isRight_reflect c (b i)
  · refine congrArg₂ (· * ·) rfl (congrArg (total r F) (funext fun b ↦ ?_))
    simp only [foldAt, comp_apply, reflectAt_reflectAt]
    rfl

/-- **The reflections of the time.** -/
theorem sq_total_le_time (H : IsReflective r side F) (c : ZMod (2 * ℓ))
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r F f ^ 2 ≤ total r F (foldAt 2 c f) * total r F (foldAt 2 c (f ∘ reflectAt 2 c)) := by
  set u : ZMod (2 * ℓ * r) := slabStart ℓ r (2 * (c + 1)) with hu
  have hrefl : ∀ (n : ZMod (2 * ℓ)) (j : ℕ), j ≤ r →
      u - (slabStart ℓ r n + j) = slabStart ℓ r (reflect c n) + ((r - j : ℕ) : ZMod (2 * ℓ * r)) :=
    fun n j hj ↦ by
      have h1 : (2 * (c + 1) : ZMod (2 * ℓ)) = reflect c n + n + 1 := by unfold reflect; ring
      rw [hu, h1, map_add, map_add, slabStart_one, Nat.cast_sub hj]
      ring
  refine sq_total_le_of H 2 c (fun k ↦ (k.1, u - k.2)) (fun _ y ↦ y)
    (fun k ↦ by simp) (fun _ _ ↦ rfl) (fun b v g ↦ ?_) (fun b k hk ↦ ?_)
      (fun k b b' hk hk' hb hb' ↦ ⟨?_, fun _ ↦ rfl⟩) f
  · have h2 : ∀ j ≤ r, slab (fun k : V × ZMod (2 * ℓ * r) ↦ g (k.1, u - k.2))
        (reflectAt 2 c b 2) j = slab g (b 2) (r - j) := fun j hj ↦ funext fun e ↦ by
      simp only [slab]
      rw [hrefl _ j hj, reflectAt, update_self, reflect_reflect]
    have h0 : (reflectAt 2 c b 0, reflectAt 2 c b 1) = (b 0, b 1) := by simp [reflectAt]
    rw [factor, factor, h0, ← H.reverse _ v (slab g (b 2))]
    exact H.congr _ _ _ _ fun j hj e _ ↦ congrFun (h2 j hj) e
  · obtain ⟨h1, j, hj, h2⟩ := hk
    refine ⟨by simpa [reflectAt] using h1, r - j, Nat.sub_le _ _, ?_⟩
    dsimp only
    rw [h2, hrefl _ j hj, reflectAt, update_self]
  · obtain ⟨-, j, hj, h2⟩ := hk
    obtain ⟨-, j', hj', h2'⟩ := hk'
    have hne : b 2 ≠ b' 2 := fun h ↦ hb' (h ▸ hb)
    have key : ∀ m, k.2 = slabStart ℓ r m → ¬ (IsRight c m ↔ IsRight c (m - 1)) →
        (k.1, u - k.2) = k := fun m hm h ↦ by
      refine Prod.ext rfl ?_
      dsimp only
      rw [hm, hu, ← map_sub, two_mul_eq_of_straddle h]
    rcases eq_of_mem_slabs hj hj' (h2.symm.trans h2') hne with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine key (b 2) (h2.trans h4) fun h ↦ hb' ?_
      rw [h3]
      exact h.1 hb
    · refine key (b' 2) (h2.trans h4) fun h ↦ hb' (h.2 ?_)
      rw [← h3]
      exact hb

/-- The reflections in space, for the direction `i`. -/
theorem sq_total_le_space (H : IsReflective r side F) (i : Fin 3) (hi : i ≠ 2) (c : ZMod (2 * ℓ))
    {ρ : Plaq ℓ → Plaq ℓ} {S : Plaq ℓ → Prop} {θ : V → V} {τ : V → X → X}
    (h : IsReflection side F ρ S θ τ)
    (hρ : ∀ b : Fin 3 → ZMod (2 * ℓ), ρ (b 0, b 1) = (reflectAt i c b 0, reflectAt i c b 1))
    (hS : ∀ b : Fin 3 → ZMod (2 * ℓ), S (b 0, b 1) ↔ IsRight c (b i))
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r F f ^ 2 ≤ total r F (foldAt i c f) * total r F (foldAt i c (f ∘ reflectAt i c)) := by
  have h2 : ∀ b : Fin 3 → ZMod (2 * ℓ), reflectAt i c b 2 = b 2 := fun b ↦ by
    rw [reflectAt, update_of_ne hi.symm]
  refine sq_total_le_of H i c (fun k ↦ (θ k.1, k.2)) (fun k ↦ τ k.1)
    (fun k ↦ by simp [h.invol]) (fun k y ↦ h.value _ _) (fun b v g ↦ ?_)
      (fun b k hk ↦ ?_) (fun k b b' hk hk' hb hb' ↦ ?_) f
  · have h1 := h.factor (b 0, b 1) v (slab g (b 2))
    rw [hρ] at h1
    rw [factor, h2]
    exact h1
  · obtain ⟨h1, j, hj, h3⟩ := hk
    exact ⟨hρ b ▸ h.side_mem _ _ h1, j, hj, by rw [h2]; exact h3⟩
  · obtain ⟨h3, h4⟩ := h.plane k.1 _ _ hk.1 hk'.1 ((hS b).2 hb) fun h' ↦ hb' ((hS b').1 h')
    exact ⟨Prod.ext h3 rfl, h4⟩

/-- **Reflection positivity in all three directions.** -/
theorem sq_total_le (H : IsReflective r side F) (i : Fin 3) (c : ZMod (2 * ℓ))
    (f : (Fin 3 → ZMod (2 * ℓ)) → Bool) :
    total r F f ^ 2 ≤ total r F (foldAt i c f) * total r F (foldAt i c (f ∘ reflectAt i c)) := by
  fin_cases i
  · obtain ⟨θ, τ, h⟩ := H.first c
    exact sq_total_le_space H 0 (by decide) c h (fun b ↦ by simp [reflectAt, reflect])
      (fun _ ↦ Iff.rfl) f
  · obtain ⟨θ, τ, h⟩ := H.second c
    exact sq_total_le_space H 1 (by decide) c h (fun b ↦ by simp [reflectAt, reflect])
      (fun _ ↦ Iff.rfl) f
  · exact sq_total_le_time H c f

/-- **The chessboard estimate.** -/
theorem total_pow_le (H : IsReflective r side F) (A : Finset (Fin 3 → ZMod (2 * ℓ))) :
    total r F (fun b ↦ decide (b ∈ A)) ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)) ≤
      total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ^ #A *
        total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) ^ #Aᶜ := by
  refine (chessboard_torus (total r F) (total_nonneg H) (sq_total_le H)
    fun b ↦ decide (b ∈ A)).trans_eq ?_
  rw [← prod_mul_prod_compl A]
  congr 1
  · exact (prod_congr rfl fun y hy ↦ congrArg (total r F)
      (funext fun _ : Fin 3 → ZMod (2 * ℓ) ↦ decide_eq_true hy)).trans (prod_const _)
  · exact (prod_congr rfl fun y hy ↦ congrArg (total r F)
      (funext fun _ : Fin 3 → ZMod (2 * ℓ) ↦ decide_eq_false (mem_compl.1 hy))).trans
        (prod_const _)

/-- **Many cells with the symbol `true` are improbable**, if this symbol everywhere has at most the
part `v ^ L³` of the total weight. -/
theorem total_le_pow_mul (H : IsReflective r side F) {v : ℝ} (hv : 0 ≤ v)
    (h : total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) * v ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)))
    (A : Finset (Fin 3 → ZMod (2 * ℓ))) :
    total r F (fun b ↦ decide (b ∈ A)) ≤
      total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) * v ^ #A := by
  set z := total r F (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) with hz
  set n := Fintype.card (Fin 3 → ZMod (2 * ℓ)) with hn
  have hz0 : 0 ≤ z := total_nonneg H _
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  refine le_of_pow_le_pow_left₀ hn0 (by positivity) ((total_pow_le H A).trans ?_)
  calc _ ≤ (z * v ^ n) ^ #A * z ^ #Aᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (total_nonneg H _) h _) (by positivity)
    _ = z ^ (#A + #Aᶜ) * (v ^ #A) ^ n := by
        rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, mul_comm n]
        ring
    _ = _ := by rw [card_add_card_compl, mul_pow]

end LGT.CellChessboard

end
