/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.GroundSpace

/-!
# Comparison of plaquette terms controlled by distant links

`bond l μ ν r ψ` is the sum of `|ψ(σ) - ψ(σ - a ∂p)|²` over the configurations `σ` which are not
zero at the link `l` and over `a`, for the plaquette `p` at `r` in the directions `μ`, `ν`. The
energy of `ψ` is, up to the factor `1/(2N)`, the sum of the bonds with `l` orthogonal to `p` and
meeting it. This file bounds the bond of a link and a plaquette at a bounded distance, summed over
the lattice translations, by a multiple of the energy which does not depend on `N` or on the
extents. The estimate `bond_trans` is the quantitative form of `Add.trans`.
-/

open Finset

namespace LGT.WegnerDual

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

/-- The variation of `ψ` under multiples of the boundary of a plaquette, on the configurations
which are not zero at the link `l`. -/
noncomputable def bond (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (ψ : Wave L N) :
    ℝ :=
  ∑ a : ZMod N, ∑ σ, if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd μ ν r a)‖ ^ 2

lemma bond_nonneg (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (ψ : Wave L N) :
    0 ≤ bond l μ ν r ψ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

lemma bond_swap (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (ψ : Wave L N) :
    bond l ν μ r ψ = bond l μ ν r ψ :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun a ↦ by simp only [bd_swap μ ν, Equiv.neg_apply]

variable (L N) in
/-- The sum of the bonds of the Hamiltonian. -/
noncomputable def bonds (ψ : Wave L N) : ℝ :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
    if Perp l (d + 1) (d + 2) r then bond l (d + 1) (d + 2) r ψ else 0

lemma energy_eq_bonds (ψ : Wave L N) :
    (∑ σ, star (ψ σ) * hamiltonian L N ψ σ).re = (2 * N : ℝ)⁻¹ * bonds L N ψ := by
  classical
  rw [energy_eq, bonds]
  simp only [mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun r _ ↦ ?_
  split_ifs with h
  · rw [re_term h, bond, sum_comm]
  · simp

lemma sq_three (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := x) (b := y) (c := z)) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

/-- **The catalyst, with constants.** -/
lemma bond_trans (hN : 2 ≤ N) {l l' : Link L} {μ ν μ' ν' : Fin 3} {r r' : CubicCells.TorusVertex L}
    (hl' : ∀ a : ZMod N, a ≠ 0 → bd μ' ν' r' a l' ≠ 0) (h1 : ∀ a : ZMod N, bd μ ν r a l = 0)
    (ψ : Wave L N) :
    bond l μ ν r ψ ≤ 12 * bond l μ' ν' r' ψ + 6 * bond l' μ ν r ψ := by
  classical
  set B := bd μ' ν' r' (A := ZMod N) with hB
  set P := bd μ ν r (A := ZMod N) with hP
  -- at most one multiple of the catalyst fails
  have hone (σ : Link L → ZMod N) : (N : ℝ) / 2 ≤ #{b | (σ - B b) l' ≠ 0} := by
    have hle : #{b | ¬ (σ - B b) l' ≠ 0} ≤ 1 := by
      refine card_le_one.2 fun b hb c hc ↦ ?_
      simp only [mem_filter, mem_univ, true_and, not_not, Pi.sub_apply, sub_eq_zero] at hb hc
      by_contra hne
      refine hl' (b - c) (sub_ne_zero.2 hne) ?_
      have e : B (b - c) = B b + -B c := by rw [hB, sub_eq_add_neg, bd_add, bd_neg]
      rw [e, Pi.add_apply, Pi.neg_apply]
      rw [← hb, ← hc, add_neg_cancel]
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod N)))
      (fun b ↦ (σ - B b) l' ≠ 0)
    rw [card_univ, ZMod.card] at this
    have h3 : (N : ℝ) ≤ #{b | (σ - B b) l' ≠ 0} + 1 := by
      exact_mod_cast this.symm.le.trans (Nat.add_le_add_left hle _)
    have h4 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set X : ZMod N → (Link L → ZMod N) → ℝ := fun b σ ↦
    if σ l = 0 then 0 else ‖ψ σ - ψ (σ - B b)‖ ^ 2 with hX
  set Y : ZMod N → (Link L → ZMod N) → ℝ := fun a σ ↦
    if σ l' = 0 then 0 else ‖ψ σ - ψ (σ - P a)‖ ^ 2 with hY
  have hXnn (b σ) : 0 ≤ X b σ := by simp only [hX]; split_ifs <;> positivity
  have hYnn (b σ) : 0 ≤ Y b σ := by simp only [hY]; split_ifs <;> positivity
  have key (a : ZMod N) (σ : Link L → ZMod N) :
      N / 2 * (if σ l = 0 then 0 else ‖ψ σ - ψ (σ - P a)‖ ^ 2) ≤
        ∑ b, 3 * (X b σ + Y a (σ - B b) + X b (σ - P a)) := by
    split_ifs with h0
    · rw [mul_zero]
      exact sum_nonneg fun b _ ↦ by linarith [hXnn b σ, hYnn a (σ - B b), hXnn b (σ - P a)]
    · calc _ ≤ ∑ b with (σ - B b) l' ≠ 0, ‖ψ σ - ψ (σ - P a)‖ ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hone σ) (by positivity)
        _ ≤ ∑ b with (σ - B b) l' ≠ 0, 3 * (X b σ + Y a (σ - B b) + X b (σ - P a)) := by
            refine sum_le_sum fun b hb ↦ ?_
            have hb' := (mem_filter.1 hb).2
            have h0' : (σ - P a) l ≠ 0 := by rw [Pi.sub_apply, h1, sub_zero]; exact h0
            simp only [hX, hY, ite_eq_right h0, ite_eq_right hb', ite_eq_right h0']
            have e : ψ σ - ψ (σ - P a) = (ψ σ - ψ (σ - B b)) +
                (ψ (σ - B b) - ψ (σ - B b - P a)) + -(ψ (σ - P a) - ψ (σ - P a - B b)) := by
              rw [sub_right_comm σ (P a)]; ring
            rw [e]
            simpa only [norm_neg] using sq_three (ψ σ - ψ (σ - B b))
              (ψ (σ - B b) - ψ (σ - B b - P a)) (-(ψ (σ - P a) - ψ (σ - P a - B b)))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ ↦ by
            linarith [hXnn b σ, hYnn a (σ - B b), hXnn b (σ - P a)]
  have hshift (F : (Link L → ZMod N) → ℝ) (c : Link L → ZMod N) :
      ∑ σ, F (σ - c) = ∑ σ, F σ := Fintype.sum_equiv (Equiv.subRight c) _ _ fun σ ↦ rfl
  have hsum : N / 2 * bond l μ ν r ψ ≤
      3 * (N * bond l μ' ν' r' ψ + N * bond l' μ ν r ψ + N * bond l μ' ν' r' ψ) := by
    calc _ = ∑ a, ∑ σ, N / 2 * (if σ l = 0 then 0 else ‖ψ σ - ψ (σ - P a)‖ ^ 2) := by
          rw [bond, mul_sum]; simp only [mul_sum]; rfl
      _ ≤ ∑ a, ∑ σ, ∑ b, 3 * (X b σ + Y a (σ - B b) + X b (σ - P a)) :=
          sum_le_sum fun a _ ↦ sum_le_sum fun σ _ ↦ key a σ
      _ = ∑ a : ZMod N, ∑ b, ∑ σ, 3 * (X b σ + Y a (σ - B b) + X b (σ - P a)) :=
          sum_congr rfl fun a _ ↦ sum_comm
      _ = ∑ a : ZMod N, ∑ b, 3 * (∑ σ, X b σ + ∑ σ, Y a σ + ∑ σ, X b σ) := by
          refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, hshift (Y a), hshift (X b)]
      _ = _ := by
          simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
          rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine le_of_mul_le_mul_left (hsum.trans (le_of_eq ?_)) (half_pos hN0)
  ring

/-! ### Sums over the translations -/

/-- The bond of a link and a plaquette, summed over the translations, is at most `18ⁿ` times the
sum of the bonds of the Hamiltonian, and the plaquette does not contain the link. -/
def Cost (N : ℕ) [NeZero N] (n : ℕ) (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) :
    Prop :=
  (∀ a : ZMod N, bd μ ν r a l = 0) ∧
    ∀ ψ : Wave L N, ∑ x, bond (l.1 + x, l.2) μ ν (r + x) ψ ≤ 18 ^ n * bonds L N ψ

lemma bonds_nonneg (ψ : Wave L N) : 0 ≤ bonds L N ψ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs
    exacts [bond_nonneg _ _ _ _ _, le_rfl]

omit [∀ i, NeZero (L i)] in
lemma IsCorner.add {μ ν : Fin 3} {r c : CubicCells.TorusVertex L} (h : IsCorner μ ν r c)
    (x : CubicCells.TorusVertex L) :
    IsCorner μ ν (r + x) (c + x) := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl (by abel)), Or.inr (Or.inr (Or.inl (by abel))),
    Or.inr (Or.inr (Or.inr (by abel)))]

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma bd_translate (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a : ZMod N) (l : Link L)
    (x : CubicCells.TorusVertex L) :
    bd μ ν (r + x) a (l.1 + x, l.2) = bd μ ν r a l := by
  have h (i : Fin 3) (y : CubicCells.TorusVertex L) : (l.1 + x, l.2) = (y + x, i) ↔ l = (y, i) := by
    rw [Prod.ext_iff, Prod.ext_iff]; simp
  rw [bd_apply, bd_apply, add_right_comm r x, add_right_comm r x]
  simp only [h]

lemma Cost.swap {n : ℕ} {l : Link L} {μ ν : Fin 3} {r : CubicCells.TorusVertex L}
    (h : Cost N n l μ ν r) :
    Cost N n l ν μ r :=
  ⟨fun a ↦ by rw [bd_swap]; exact h.1 _, fun ψ ↦ by simp only [bond_swap _ μ ν]; exact h.2 ψ⟩

lemma Cost.mono {n m : ℕ} (hnm : n ≤ m) {l : Link L} {μ ν : Fin 3} {r : CubicCells.TorusVertex L}
    (h : Cost N n l μ ν r) : Cost N m l μ ν r :=
  ⟨h.1, fun ψ ↦ (h.2 ψ).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hnm) (bonds_nonneg ψ))⟩

lemma Cost.of_perp {l : Link L} {μ ν : Fin 3} {r : CubicCells.TorusVertex L} (hμν : μ ≠ ν)
    (h : Perp l μ ν r) :
    Cost N 0 l μ ν r := by
  classical
  have hdir : ∀ μ ν k : Fin 3, μ ≠ ν → k ≠ μ → k ≠ ν →
      (μ = k + 1 ∧ ν = k + 2) ∨ (ν = k + 1 ∧ μ = k + 2) := by decide
  have main {μ ν : Fin 3} (h : Perp l μ ν r) (h1 : μ = l.2 + 1) (h2 : ν = l.2 + 2) :
      Cost N 0 l μ ν r := by
    refine ⟨fun a ↦ bd_third h.1 h.2.1 r l.1 a, fun ψ ↦ ?_⟩
    have hp (x : CubicCells.TorusVertex L) : Perp (l.1 + x, l.2) (l.2 + 1) (l.2 + 2) (r + x) := by
      subst h1 h2
      refine ⟨h.1, h.2.1, h.2.2.imp (fun h ↦ h.add x) fun h ↦ ?_⟩
      have := h.add x
      rwa [add_right_comm] at this
    set F : Link L → ℝ := fun m ↦ ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
      if Perp m (d + 1) (d + 2) r then bond m (d + 1) (d + 2) r ψ else 0 with hF
    have hterm (m : Link L) (d : Fin 3) (r : CubicCells.TorusVertex L) :
        0 ≤ if Perp m (d + 1) (d + 2) r then bond m (d + 1) (d + 2) r ψ else 0 := by
      split_ifs
      exacts [bond_nonneg _ _ _ _ _, le_rfl]
    have hFnn (m : Link L) : 0 ≤ F m := sum_nonneg fun d _ ↦ sum_nonneg fun r _ ↦ hterm m d r
    have hx (x : CubicCells.TorusVertex L) : bond (l.1 + x, l.2) μ ν (r + x) ψ ≤
        F (l.1 + x, l.2) := by
      refine le_trans ?_ (single_le_sum (fun d _ ↦ sum_nonneg fun r _ ↦ hterm _ d r)
        (mem_univ l.2))
      refine le_trans ?_ (single_le_sum (fun r _ ↦ hterm _ _ r) (mem_univ (r + x)))
      rw [ite_eq_left (hp x), h1, h2]
    calc _ ≤ ∑ x, F (l.1 + x, l.2) := sum_le_sum fun x _ ↦ hx x
      _ = ∑ x, F (x, l.2) := Fintype.sum_equiv (Equiv.addLeft l.1) _ _ fun x ↦ rfl
      _ ≤ ∑ d, ∑ x, F (x, d) := single_le_sum (f := fun d ↦ ∑ x, F (x, d))
          (fun d _ ↦ sum_nonneg fun x _ ↦ hFnn _) (mem_univ l.2)
      _ = bonds L N ψ := by rw [sum_comm, ← Fintype.sum_prod_type']; rfl
      _ = _ := by simp
  rcases hdir μ ν l.2 hμν h.1 h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main h h1 h2
  · exact (main ⟨h.2.1, h.1, h.2.2.imp IsCorner.swap IsCorner.swap⟩ h1 h2).swap

/-- The quantitative form of `Add.hop`. -/
lemma Cost.hop (hN : 2 ≤ N) {n : ℕ} {l₀ : Link L} {μ ν l : Fin 3}
    {r r' c : CubicCells.TorusVertex L}
    (hμν : μ ≠ ν) (hμl : μ ≠ l) (hνl : ν ≠ l) (hL : 2 ≤ L ν) (h : Cost N n l₀ μ ν r')
    (hc' : IsCorner μ ν r' c) (hc : IsCorner ν l r c) (hl : ∀ a : ZMod N, bd ν l r a l₀ = 0) :
    Cost N (n + 1) l₀ ν l r := by
  obtain ⟨b, hb, hbc⟩ : ∃ b, (b = r' ∨ b = r' + u ν) ∧ (c = b ∨ c = b + u μ) := by
    rcases hc' with h | h | h | h
    exacts [⟨r', Or.inl rfl, Or.inl h⟩, ⟨r', Or.inl rfl, Or.inr h⟩, ⟨_, Or.inr rfl, Or.inl h⟩,
      ⟨_, Or.inr rfl, Or.inr (by rw [h]; abel)⟩]
  have hp : Cost N 0 (b, μ) ν l r := Cost.of_perp hνl ⟨hμν, hμl, by
    rcases hbc with rfl | rfl
    exacts [Or.inl hc, Or.inr hc]⟩
  have hne (a : ZMod N) (ha : a ≠ 0) : bd μ ν r' a (b, μ) ≠ 0 := by
    rw [bd_left hμν]
    rcases hb with rfl | rfl
    · simpa [(add_u_ne hL b).symm] using ha
    · simpa [add_u_ne hL r'] using ha
  refine ⟨hl, fun ψ ↦ ?_⟩
  have h0 := bonds_nonneg ψ
  have h1 := h.2 ψ
  have h2 := hp.2 ψ
  have h3 (x : CubicCells.TorusVertex L) := bond_trans (l := (l₀.1 + x, l₀.2)) (l' :=
      (b + x, μ)) (μ := ν) (ν := l)
    (r := r + x) (μ' := μ) (ν' := ν) (r' := r' + x) hN
    (fun a ha ↦ by rw [bd_translate μ ν r' a (b, μ) x]; exact hne a ha)
    (fun a ↦ by rw [bd_translate]; exact hl a) ψ
  have h4 := sum_le_sum fun x (_ : x ∈ univ) ↦ h3 x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h4
  have h5 : (1 : ℝ) ≤ 18 ^ n := one_le_pow₀ (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 h0
  rw [pow_succ]
  simp only [pow_zero, one_mul] at h2 h6
  linarith

end LGT.WegnerDual
