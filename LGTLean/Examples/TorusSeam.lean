/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeBounded
import LGTLean.Examples.TwistedIsingTrace

/-!
# Seams of reversed signs that close around the torus

The Ising model on `(ℤ/l)² × ℤ/N` with couplings that depend on the direction. For a set of the two
directions in space let the signs of all links be reversed that cross the hyperplane at the origin
in one of these directions (`LGT.Ising.torusSign`): antiperiodic boundary conditions. If the
correlations decay exponentially, the logarithm of the ratio of the partition functions with and
without the signs is at least `-4 l N X κ^{d-1}`, `2 (d + 1) ≤ l`: exponentially small in `l` for
each step in time (`LGT.Ising.exp_mul_le_torusSeam`).

*Proof.* `LGT.Ising.prod_mul_sum_weight_le_signed`, with the square of the side `2 d + 1` around a
link of the seam, at all times. In it the signs are trivial, since the square does not close around
the torus. See section 3 of `docs/conjectures/toric_code_critical_point.md`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

/-! ### Windows on a cycle -/

section Window

variable {K : ℕ} [NeZero K]

/-- The offset from the first point of the window of the points at a distance of at most `d`. -/
def offset (d : ℕ) (a z : ZMod K) : ℕ := (z - a + (d : ZMod K)).val

/-- The function whose differences are the signs at the cut between `-1` and `0`. -/
def windowSide (d : ℕ) (a z : ZMod K) : ℤˣ := if offset d a z < offset d a 0 then 1 else -1

theorem offset_add_one {d : ℕ} {a z : ZMod K} (h : offset d a z + 1 < K) :
    offset d a (z + 1) = offset d a z + 1 := by
  rw [offset, show z + 1 - a + (d : ZMod K) = (z - a + d) + 1 by ring, val_add_one h, offset]

theorem windowSide_mul {d : ℕ} (hd : 2 * (d + 1) ≤ K) {a z : ZMod K}
    (h : offset d a z < 2 * d + 1) :
    (if z + 1 = 0 then (-1 : ℤˣ) else 1) = windowSide d a z * windowSide d a (z + 1) := by
  have h1 := offset_add_one (d := d) (a := a) (z := z) (by omega)
  have h2 : z + 1 = 0 ↔ offset d a z + 1 = offset d a 0 := by
    rw [← h1]
    constructor
    · intro h3
      rw [h3]
    · intro h3
      have h4 := ZMod.val_injective K h3
      have h5 : z + 1 - a = 0 - a := add_right_cancel h4
      exact sub_left_injective h5
  rw [windowSide, windowSide, h1]
  by_cases h3 : offset d a z + 1 = offset d a 0
  · rw [ite_eq_left (h2.2 h3), ite_eq_left (by omega), ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right (mt h2.1 h3)]
    by_cases h4 : offset d a z < offset d a 0
    · rw [ite_eq_left h4, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h4, ite_eq_right (by omega)]
      rfl

theorem offset_self {d : ℕ} (hd : 2 * (d + 1) ≤ K) (a : ZMod K) : offset d a a = d := by
  rw [offset, sub_self, zero_add, ZMod.val_natCast_of_lt (by omega)]

/-- One step out of the window: the point is at the distance `d`. -/
theorem torusDist_of_exit {d : ℕ} (hd : 2 * (d + 1) ≤ K) {a z z' : ZMod K}
    (h : offset d a z < 2 * d + 1) (h' : ¬ offset d a z' < 2 * d + 1)
    (hz : z' = z + 1 ∨ z = z' + 1) : torusDist a z = d := by
  have hz0 : z = a - d + (offset d a z : ZMod K) := by
    rw [offset, ZMod.natCast_zmod_val]
    ring
  refine torusDist_ge_of_add (by omega) ?_
  rcases hz with rfl | hz
  · left
    rw [offset_add_one (by omega)] at h'
    have h1 : offset d a z = 2 * d := by omega
    rw [hz0, h1]
    push_cast
    ring
  · right
    have h1 : offset d a z = 0 := by
      by_cases h2 : offset d a z' + 1 < K
      · rw [hz, offset_add_one h2] at h
        omega
      · have h3 : offset d a z' = K - 1 := by
          have h4 : offset d a z' < K := ZMod.val_lt _
          omega
        have h4 : z' - a + (d : ZMod K) = -1 := by
          have h5 := ZMod.natCast_zmod_val (z' - a + (d : ZMod K))
          change ((offset d a z' : ℕ) : ZMod K) = _ at h5
          rw [h3, Nat.cast_sub NeZero.one_le, ZMod.natCast_self] at h5
          rw [← h5]
          push_cast
          ring
        rw [offset, hz, show z' + 1 - a + (d : ZMod K) = (z' - a + d) + 1 by ring, h4,
          neg_add_cancel, ZMod.val_zero]
    rw [hz0, h1]
    push_cast
    ring

end Window

/-! ### The seam -/

variable {l N : ℕ} [NeZero l] [NeZero N]

/-- Antiperiodic boundary conditions in the directions `μ` with `s_μ = -1`. -/
def torusSign (s : Fin 2 → ℤˣ) (e : (Fin 2 → ZMod l) × Fin 2) : ℤˣ :=
  if s e.2 = -1 ∧ e.1 e.2 + 1 = 0 then -1 else 1

theorem torusSign_one : torusSign (l := l) 1 = fun _ ↦ 1 := by
  funext e
  have h : ¬ (1 : ℤˣ) = -1 := by decide
  simp [torusSign, h]

/-- The square around a vertex, at all times. -/
def squareBox (d : ℕ) (v : Box (sides l N)) : Finset (Box (sides l N)) :=
  univ.filter fun w ↦ ∀ μ : Fin 2, offset (K := l) d (v (some μ)) (w (some μ)) < 2 * d + 1

/-- The function whose differences are the signs in the square. -/
def squareSide (s : Fin 2 → ℤˣ) (d : ℕ) (v w : Box (sides l N)) : ℤˣ :=
  ∏ μ : Fin 2, if s μ = -1 then windowSide (K := l) d (v (some μ)) (w (some μ)) else 1

variable {d : ℕ}

theorem squareBox_ends (hd1 : 1 ≤ d) (hd : 2 * (d + 1) ≤ l) (v : Box (sides l N)) (ν : Fin 2) :
    v ∈ squareBox d v ∧ v + Pi.single (some ν) 1 ∈ squareBox d v := by
  have h1 : ∀ μ, offset (K := l) d (v (some μ)) (v (some μ)) = d := fun μ ↦ offset_self hd _
  refine ⟨mem_filter.2 ⟨mem_univ _, fun μ ↦ by rw [h1]; omega⟩,
    mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩⟩
  rw [Pi.add_apply]
  by_cases h : μ = ν
  · subst h
    rw [Pi.single_eq_same]
    have h2 := offset_add_one (K := l) (d := d) (a := v (some μ)) (z := v (some μ))
      (by rw [h1]; omega)
    rw [h1] at h2
    exact lt_of_eq_of_lt h2 (by omega)
  · rw [Pi.single_eq_of_ne fun h' ↦ h (Option.some_injective _ h'), add_zero, h1]
    omega

/-- In the square the signs are trivial. -/
theorem torusSign_eq_mul (hd : 2 * (d + 1) ≤ l) (s : Fin 2 → ℤˣ) (v : Box (sides l N))
    {e : Box (sides l N) × Option (Fin 2)} (h : bsrc _ e ∈ squareBox d v) :
    spaceSign N (torusSign s) e = squareSide s d v (bsrc _ e) * squareSide s d v (bdst _ e) := by
  obtain ⟨w, i⟩ := e
  have h1 := (mem_filter.1 h).2
  change ∀ μ, offset (K := l) d (v (some μ)) (w (some μ)) < _ at h1
  change _ = squareSide s d v w * squareSide s d v (w + Pi.single i 1)
  rw [squareSide, squareSide, ← prod_mul_distrib]
  rcases i with - | ν
  · symm
    refine prod_eq_one fun μ _ ↦ ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ), add_zero, Int.units_mul_self]
  · rw [prod_eq_single ν]
    · rw [Pi.add_apply, Pi.single_eq_same]
      change (if s ν = -1 ∧ (w (some ν) : ZMod l) + 1 = 0 then (-1 : ℤˣ) else 1) = _
      by_cases hs : s ν = -1
      · simp only [hs, true_and, ite_true]
        exact windowSide_mul hd (h1 ν)
      · simp only [hs, false_and, ite_false, mul_one]
    · intro μ _ hμ
      rw [Pi.add_apply, Pi.single_eq_of_ne fun h' ↦ hμ (Option.some_injective _ h'), add_zero,
        Int.units_mul_self]
    · exact fun h ↦ (h (mem_univ _)).elim

/-- One step out of the square: a link in space, and the vertex is at the boundary. -/
theorem squareBox_boundary (hd : 2 * (d + 1) ≤ l) {v q q' : Box (sides l N)}
    (hq : q ∈ squareBox d v) (hq' : q' ∉ squareBox d v) {i : Option (Fin 2)}
    (h : q' = q + Pi.single i 1 ∨ q = q' + Pi.single i 1) (ν : Fin 2) :
    ∃ μ : Fin 2, i = some μ ∧ ∀ u : Box (sides l N), u = v ∨ u = v + Pi.single (some ν) 1 →
      d - 1 ≤ torusDist (u (some μ)) (q (some μ)) := by
  have h1 := (mem_filter.1 hq).2
  have h2 : ∃ μ : Fin 2, ¬ offset (K := l) d (v (some μ)) (q' (some μ)) < 2 * d + 1 := by
    by_contra! h3
    exact hq' (mem_filter.2 ⟨mem_univ _, h3⟩)
  obtain ⟨μ, hμ⟩ := h2
  have hi : i = some μ := by
    by_contra hi
    have h3 : q' (some μ) = q (some μ) := by
      rcases h with h | h <;> rw [h, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi), add_zero]
    rw [h3] at hμ
    exact hμ (h1 μ)
  refine ⟨μ, hi, fun u hu ↦ ?_⟩
  subst hi
  have h3 : torusDist (L := l) (v (some μ)) (q (some μ)) = d := by
    refine torusDist_of_exit hd (h1 μ) hμ ?_
    rcases h with h | h
    · left
      rw [h, Pi.add_apply, Pi.single_eq_same]
      rfl
    · right
      rw [h, Pi.add_apply, Pi.single_eq_same]
      rfl
  have h4 : torusDist (L := l) (v (some μ)) (u (some μ)) ≤ 1 := by
    rcases hu with rfl | rfl
    · exact (torusDist_self _).le.trans zero_le_one
    · rw [Pi.add_apply]
      by_cases hν : μ = ν
      · subst hν
        rw [Pi.single_eq_same]
        have h5 : ∀ z : ZMod l, torusDist z (z + 1) ≤ 1 := fun z ↦ by
          have h6 := torusDist_add_one_le z z
          rwa [torusDist_self] at h6
        exact h5 _
      · rw [Pi.single_eq_of_ne fun h' ↦ hν (Option.some_injective _ h'), add_zero]
        exact (torusDist_self _).le.trans zero_le_one
  have h5 := torusDist_triangle (L := l) (v (some μ)) (u (some μ)) (q (some μ))
  have h6 : d ≤ 1 + torusDist (L := l) (u (some μ)) (q (some μ)) := by omega
  change d - 1 ≤ torusDist (L := l) (u (some μ)) (q (some μ))
  omega

/-- The number of links of the seam. -/
theorem card_torusSeam_le (s : Fin 2 → ℤˣ) :
    #{e : Box (sides l N) × Option (Fin 2) | spaceSign N (torusSign s) e = -1} ≤ 2 * (l * N) := by
  classical
  have h1 : (univ.filter fun e : Box (sides l N) × Option (Fin 2) ↦
      spaceSign N (torusSign s) e = -1) ⊆
        univ.image fun q : (Fin 2 × ZMod l) × ZMod N ↦
          (columnEquiv l N (Function.update (fun _ ↦ q.1.2) q.1.1 (-1), q.2),
            (some q.1.1 : Option (Fin 2))) := fun e he ↦ by
    obtain ⟨v, i⟩ := e
    have h2 := (mem_filter.1 he).2
    rcases i with - | μ
    · exact absurd h2 (by change ¬ (1 : ℤˣ) = -1; decide)
    · change (if s μ = -1 ∧ (v (some μ) : ZMod l) + 1 = 0 then (-1 : ℤˣ) else 1) = -1 at h2
      have h3 : (v (some μ) : ZMod l) + 1 = 0 := by
        by_contra h4
        rw [ite_eq_right fun h ↦ h4 h.2] at h2
        exact absurd h2 (by decide)
      refine mem_image.2 ⟨((μ, v (some (μ + 1))), v none), mem_univ _, ?_⟩
      refine Prod.ext (funext fun j ↦ ?_) rfl
      rcases j with - | j
      · rfl
      · change Function.update (fun _ ↦ (v (some (μ + 1)) : ZMod l)) μ (-1) j = _
        have h5 : ∀ j μ : Fin 2, j = μ ∨ j = μ + 1 := by decide
        have hne : ∀ μ : Fin 2, μ + 1 ≠ μ := by decide
        rcases h5 j μ with rfl | rfl
        · rw [Function.update_self]
          exact (eq_neg_of_add_eq_zero_left h3).symm
        · rw [Function.update_of_ne (hne μ)]
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin,
    mul_assoc]

/-- The correlations with the boundary of the square. -/
theorem sum_leaving_squareBox_le {t : Option (Fin 2) → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i < 1) {A C κ' : ℝ} {κ : Option (Fin 2) → ℝ}
    (hA : ∀ μ, openWeight (t (some μ)) ≤ A)
    (hC : 0 ≤ C) (hκ0 : ∀ i, 0 ≤ κ i) (hκ1 : ∀ i, κ i < 1) (hκ : ∀ μ, κ (some μ) ≤ κ')
    (hκ' : κ' ≤ 1) (hdec : ∀ y z : Box (sides l N),
      mean (bsrc _) (bdst _) (dirCoupling (sides l N) t) (pairSpin y z) ≤
        C * ∏ i, (κ i ^ torusDist (y i) (z i)) ^ 2) (hd : 2 * (d + 1) ≤ l)
    (v : Box (sides l N)) (ν : Fin 2) {u : Box (sides l N)}
    (hu : u = v ∨ u = v + Pi.single (some ν) 1) :
    ∑ e ∈ leaving (bsrc (sides l N)) (bdst (sides l N)) (squareBox d v), openWeight (t e.2) *
      mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
        (pairSpin u (inEnd (bsrc _) (bdst _) (squareBox d v) e)) ≤
      A * (C * κ' ^ (d - 1)) * (6 * ∏ i, 2 / (1 - κ i)) := by
  have hκ'0 : 0 ≤ κ' := (hκ0 _).trans (hκ 0)
  have hA0 : 0 ≤ A := (openWeight_nonneg (ht0 _) (ht1 _)).trans (hA 0)
  have hterm : ∀ e ∈ leaving (bsrc (sides l N)) (bdst (sides l N)) (squareBox d v),
      openWeight (t e.2) * mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
        (pairSpin u (inEnd (bsrc _) (bdst _) (squareBox d v) e)) ≤
          A * (C * κ' ^ (d - 1)) *
            ∏ j, κ j ^ torusDist (u j) (inEnd (bsrc _) (bdst _) (squareBox d v) e j) := by
    intro e he
    set q := inEnd (bsrc (sides l N)) (bdst (sides l N)) (squareBox d v) e with hq
    have hqB : q ∈ squareBox d v := mem_of_mem_leaving he
    have hstep : ∃ q' ∉ squareBox d v,
        q' = q + Pi.single e.2 1 ∨ q = q' + Pi.single e.2 1 := by
      have h4 := (mem_filter.1 he).2
      by_cases h5 : bsrc _ e ∈ squareBox d v
      · refine ⟨bdst _ e, fun h6 ↦ h4 (iff_of_true h5 h6), .inl ?_⟩
        rw [hq, inEnd, ite_eq_left h5]
        rfl
      · refine ⟨bsrc _ e, h5, .inr ?_⟩
        rw [hq, inEnd, ite_eq_right h5]
        rfl
    obtain ⟨q', hq', hstep⟩ := hstep
    obtain ⟨μ, hdir, hdist⟩ := squareBox_boundary hd hqB hq' hstep ν
    have h8 : ∏ j, κ j ^ torusDist (u j) (q j) ≤ κ' ^ (d - 1) := by
      rw [← mul_prod_erase _ _ (mem_univ (some μ))]
      refine (mul_le_of_le_one_right (pow_nonneg (hκ0 _) _) (prod_le_one₀
        (fun j _ ↦ pow_nonneg (hκ0 j) _) fun j _ ↦ pow_le_one₀ (hκ0 j) (hκ1 j).le)).trans ?_
      exact (pow_le_pow_left₀ (hκ0 _) (hκ μ) _).trans
        (pow_le_pow_of_le_one hκ'0 hκ' (hdist u hu))
    have h9 : 0 ≤ ∏ j, κ j ^ torusDist (u j) (q j) := prod_nonneg fun j _ ↦ pow_nonneg (hκ0 j) _
    have h10 := hdec u q
    rw [prod_pow, sq] at h10
    have h11 : mean (bsrc _) (bdst _) (dirCoupling (sides l N) t) (pairSpin u q) ≤
        C * κ' ^ (d - 1) * ∏ j, κ j ^ torusDist (u j) (q j) := by
      refine h10.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 h9) hC
    have h12 : 0 ≤ C * κ' ^ (d - 1) * ∏ j, κ j ^ torusDist (u j) (q j) :=
      mul_nonneg (mul_nonneg hC (pow_nonneg hκ'0 _)) h9
    calc _ ≤ openWeight (t e.2) * (C * κ' ^ (d - 1) * ∏ j, κ j ^ torusDist (u j) (q j)) :=
          mul_le_mul_of_nonneg_left h11 (openWeight_nonneg (ht0 _) (ht1 _))
      _ ≤ A * (C * κ' ^ (d - 1) * ∏ j, κ j ^ torusDist (u j) (q j)) := by
          refine mul_le_mul_of_nonneg_right ?_ h12
          rw [hdir]
          exact hA μ
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_leaving_le _ (g := fun q ↦
    ∏ j, κ j ^ torusDist (u j) (q j)) fun q ↦ prod_nonneg fun j _ ↦
      pow_nonneg (hκ0 j) _).trans ?_) (mul_nonneg hA0 (mul_nonneg hC (pow_nonneg hκ'0 _)))
  have hcard : (2 * (Fintype.card (Option (Fin 2)) : ℝ)) = 6 := by
    simp only [Fintype.card_option, Fintype.card_fin]
    norm_num
  rw [hcard, sum_prod_box fun i z ↦ κ i ^ torusDist (u i) z]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun z _ ↦ pow_nonneg (hκ0 i) _)
    fun i _ ↦ sum_pow_torusDist_le (u i) (hκ0 i) (hκ1 i)

/-- **Antiperiodic boundary conditions in space cost an exponentially small amount for each step in
time**, if the correlations decay exponentially. -/
theorem exp_mul_le_torusSeam {t : Option (Fin 2) → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i < 1) {A C κ' X : ℝ} {κ : Option (Fin 2) → ℝ}
    (hA : ∀ μ, openWeight (t (some μ)) ≤ A)
    (hC : 0 ≤ C) (hκ0 : ∀ i, 0 ≤ κ i) (hκ1 : ∀ i, κ i < 1) (hκ : ∀ μ, κ (some μ) ≤ κ')
    (hκ' : κ' ≤ 1) (hdec : ∀ y z : Box (sides l N),
      mean (bsrc _) (bdst _) (dirCoupling (sides l N) t) (pairSpin y z) ≤
        C * ∏ i, (κ i ^ torusDist (y i) (z i)) ^ 2) (hd1 : 1 ≤ d) (hd : 2 * (d + 1) ≤ l)
    (hX : A * (2 * (A * C * (6 * ∏ i, 2 / (1 - κ i)))) ≤ X) (hX1 : X ≤ 1 / 2)
    (s : Fin 2 → ℤˣ) :
    Real.exp (-(4 * (l * N) * (X * κ' ^ (d - 1)))) *
        ∑ σ, Ising.weight (bsrc _) (bdst _) (dirCoupling (sides l N) t) σ ≤
      ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
        (fun e ↦ sgnR (spaceSign N (torusSign s) e) * dirCoupling (sides l N) t e) σ := by
  classical
  have hκ'0 : 0 ≤ κ' := (hκ0 _).trans (hκ 0)
  have hA0 : 0 ≤ A := (openWeight_nonneg (ht0 _) (ht1 _)).trans (hA 0)
  have hgeo0 : 0 ≤ ∏ i, 2 / (1 - κ i) := prod_nonneg fun i _ ↦
    div_nonneg zero_le_two (sub_nonneg.2 (hκ1 i).le)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set f : ℝ := X * κ' ^ (d - 1) with hf
  have hf0 : 0 ≤ f := mul_nonneg hX0 (pow_nonneg hκ'0 _)
  have hf1 : f ≤ 1 / 2 := (mul_le_of_le_one_right hX0 (pow_le_one₀ hκ'0 hκ')).trans hX1
  have hmain := prod_mul_sum_weight_le_signed (src := bsrc (sides l N)) (dst := bdst (sides l N))
    (t := dirCoupling (sides l N) t) (a := fun e ↦ openWeight (t e.2))
    (J := spaceSign N (torusSign s)) (fun e ↦ ht0 e.2) (fun e ↦ ht1 e.2)
    (fun e ↦ div_mul_cancel₀ _ (sub_pos.2 (ht1 e.2)).ne')
    (B := fun e ↦ squareBox d e.1) (η := fun e ↦ squareSide s d e.1)
    (fun e he ↦ by
      obtain ⟨v, i⟩ := e
      rcases i with - | ν
      · exact absurd he (by change ¬ (1 : ℤˣ) = -1; decide)
      · exact squareBox_ends hd1 hd v ν)
    (fun e _ e' h _ ↦ torusSign_eq_mul hd s e.1 h)
    (x := fun _ ↦ f) (fun _ _ ↦ hf1.trans (by norm_num)) fun e he ↦ by
      obtain ⟨v, i⟩ := e
      rcases i with - | ν
      · exact absurd he (by change ¬ (1 : ℤˣ) = -1; decide)
      · have h4 := sum_leaving_squareBox_le ht0 ht1 hA hC hκ0 hκ1 hκ hκ' hdec hd v ν (.inl rfl)
        have h5 := sum_leaving_squareBox_le ht0 ht1 hA hC hκ0 hκ1 hκ hκ' hdec hd v ν (.inr rfl)
        change openWeight (t (some ν)) * ∑ e ∈ leaving (bsrc (sides l N)) (bdst (sides l N))
          (squareBox d v), openWeight (t e.2) * (mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
            (pairSpin v (inEnd (bsrc _) (bdst _) (squareBox d v) e)) +
              mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
                (pairSpin (v + Pi.single (some ν) 1)
                  (inEnd (bsrc _) (bdst _) (squareBox d v) e))) ≤ f
        simp only [mul_add, sum_add_distrib]
        rw [← mul_add]
        have hK := pow_nonneg hκ'0 (d - 1)
        have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5)
          (openWeight_nonneg (ht0 (some ν)) (ht1 (some ν)))
        have h7 : 0 ≤ A * (C * κ' ^ (d - 1)) * (6 * ∏ i, 2 / (1 - κ i)) := by positivity
        have h8 := mul_le_mul_of_nonneg_right (hA ν) (add_nonneg h7 h7)
        have h9 := mul_le_mul_of_nonneg_right hX hK
        refine h6.trans (h8.trans (le_trans (le_of_eq ?_) h9))
        ring
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun σ _ ↦ weight_nonneg
    (fun e : Box (sides l N) × _ ↦ ht0 e.2) (fun e : Box (sides l N) × _ ↦ (ht1 e.2).le) σ)) hmain
  rw [prod_const]
  have h1 := exp_neg_two_mul_le hf0 hf1
  have h2 := card_torusSeam_le (l := l) (N := N) s
  calc Real.exp (-(4 * (l * N) * f)) ≤ Real.exp (-(2 * f)) ^
        #{e : Box (sides l N) × Option (Fin 2) | spaceSign N (torusSign s) e = -1} := by
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have h3 : ((#{e : Box (sides l N) × Option (Fin 2) |
            spaceSign N (torusSign s) e = -1} : ℕ) : ℝ) ≤ 2 * (l * N) := by exact_mod_cast h2
        nlinarith [mul_le_mul_of_nonneg_right h3 hf0]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _

end LGT.Ising

end
