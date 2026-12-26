/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDStrongCoupling
import LGTLean.Models.FluxMatter.Screening

/-!
# Lattice QED with staggered fermions has no linear potential, at any coupling

For Kogut–Susskind lattice QED with staggered fermions on the open hypercubic lattice
`{0, …, L - 1}^d`, `L` even, let `E(x, y)` be the least energy of the states with static charges `1`
and `-1` at the vertices `x` and `y` in addition to the staggered static charges, and `E₀` the least
energy without them. Then for every coupling `g ≠ 0`, every mass `M` and hopping amplitudes
`|t_e| ≤ κ`, at least `L^{2d}/8` pairs `(x, y)`, an eighth of all pairs, satisfy

`E(x, y) ≤ E₀ + 2 |M| + 4 √7 d κ`

(`LGT.StaggeredQED.le_card_screened`), and there are such pairs at a distance larger than `R` as
soon as `8 (2R + 1)^d < L^d` (`LGT.StaggeredQED.exists_screened_pair`), for example for
`R` about `L/32`. So `E(x, y) - E₀` is not bounded below by a function of the distance that tends to
infinity: static charges are screened by pairs of fermions. In the pure gauge theory at strong
coupling, in contrast, `E(x, y) - E₀ ≥ σ |x - y|` for all `x`, `y`
(`LGTLean/Examples/CompactQEDStrongCoupling.lean`).

The theorem does not say which pairs these are; it does not exclude that the energy is larger for
some pairs at large distances, for example for two vertices on which the ground state has nearly
the same occupations.

The Hamiltonian is that of arXiv:1503.02312, lines 450–530 and 1960–2010, with the staggered static
charges and masses of Kogut and Susskind; for the breaking of the string see arXiv:1505.04441 and
arXiv:1509.00246. The statement and the constants are the library's own.

## Main results

* `LGT.StaggeredQED.le_card_screened` — **static charges are screened at every coupling**.
* `LGT.StaggeredQED.exists_screened_pair` — screened pairs at large distances.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

/-- The number of vertices of the hypercubic lattice at a distance of at most `R` from a vertex. -/
theorem card_filter_sumDist_le {L d : ℕ} (x : Fin d → Fin L) (R : ℕ) :
    (univ.filter fun y ↦ sumDist x y ≤ R).card ≤ (2 * R + 1) ^ d := by
  have h1 : (univ.filter fun y ↦ sumDist x y ≤ R) ⊆
      Fintype.piFinset fun i ↦ univ.filter fun j : Fin L ↦ ((x i : ℤ) - (j : ℤ)).natAbs ≤ R :=
    fun y hy ↦ Fintype.mem_piFinset.2 fun i ↦ mem_filter.2 ⟨mem_univ _,
      (single_le_sum (f := fun i ↦ ((x i : ℤ) - (y i : ℤ)).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i)).trans (mem_filter.1 hy).2⟩
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (2 * R + 1) fun i _ ↦ ?_).trans_eq (by simp)
  refine (card_le_card_of_injOn (fun j : Fin L ↦ (j : ℤ))
    (t := Finset.Icc ((x i : ℤ) - R) ((x i : ℤ) + R)) (fun j hj ↦ ?_)
      fun j _ j' _ h ↦ Fin.ext (Nat.cast_injective (R := ℤ) h)).trans_eq ?_
  · have h2 := (mem_filter.1 (mem_coe.1 hj)).2
    refine mem_coe.2 (Finset.mem_Icc.2 ?_)
    dsimp only
    omega
  · rw [Int.card_Icc]
    omega

namespace StaggeredQED

open FluxMatter FluxTail

variable {L d : ℕ}

/-- **Half of the vertices of the hypercubic lattice with an even side are odd.** -/
theorem two_mul_sum_vacuum (hd : 0 < d) (hL : Even L) :
    2 * ∑ v : Fin d → Fin L, occNum vacuum v = (L : ℤ) ^ d := by
  set i₀ : Fin d := ⟨0, hd⟩
  set ρ : (Fin d → Fin L) → (Fin d → Fin L) := fun v ↦ Function.update v i₀ (Fin.rev (v i₀)) with hρ
  have h1 : Function.Involutive ρ := fun v ↦ by simp [hρ]
  have h2 : ∀ v, occNum vacuum (ρ v) = 1 - occNum vacuum v := fun v ↦ by
    have h3 : hypercubicOpenParity (ρ v) = hypercubicOpenParity v + 1 := by
      rw [hρ, hypercubicOpenParity_update]
      obtain ⟨a, ha⟩ := hL
      have h4 : ((Fin.rev (v i₀) : ℕ) : ZMod 2) = ((v i₀ : ℕ) : ZMod 2) + 1 := by
        have h5 : (Fin.rev (v i₀) : ℕ) + (v i₀ : ℕ) + 1 = 2 * a := by
          rw [Fin.val_rev]
          have := (v i₀).2
          omega
        have h6 := congrArg (Nat.cast : ℕ → ZMod 2) h5
        push_cast at h6
        have h7 : (2 : ZMod 2) = 0 := rfl
        rw [h7, zero_mul] at h6
        linear_combination h6 - ((v i₀ : ℕ) : ZMod 2) * h7 - h7
      rw [h4]
      ring
    rw [occNum, occNum, vacuum, vacuum, h3]
    generalize hypercubicOpenParity v = z
    revert z
    decide
  have h3 := h1.bijective.sum_comp (occNum (vacuum (L := L) (d := d)))
  simp only [h2, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h3
  push_cast at h3
  linarith

/-- The hopping amplitudes at a vertex. -/
theorem hopSum_singleton_le {κ : ℝ} (hκ : 0 ≤ κ) {t : HypercubicOpenLink L d → ℂ}
    (ht : ∀ e, ‖t e‖ ≤ κ) [LinearOrder (Fin d → Fin L)] (v : Fin d → Fin L) :
    hopSum (hypercubicOpen L d) t {v} ≤ 2 * d * κ := by
  refine (sum_le_card_nsmul _ _ κ fun e _ ↦ ht e).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hκ
  refine (Nat.cast_le.2 ((card_le_card fun e he ↦ ?_).trans
    (card_star_hypercubicOpen_le v))).trans_eq (by push_cast; ring)
  simpa [FluxMatter.star] using he

variable (L) in
/-- **Static charges are screened at every coupling.** On the open hypercubic lattice
`{0, …, L - 1}^d`, `d ≥ 1`, `L` even, let `g ≠ 0`, let `M` be real and `|t_e| ≤ κ`. For at least an
eighth of all pairs `(x, y)` of vertices the least energy with static charges `1` at `x` and `-1`
at `y` in addition to the staggered ones is at most `2 |M| + 4 √7 d κ` above the least energy
without them. -/
theorem le_card_screened [LinearOrder (Fin d → Fin L)] (hd : 0 < d) (hL : Even L) {g : ℝ}
    (hg : g ≠ 0) (M : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {t : HypercubicOpenLink L d → ℂ}
    (ht : ∀ e, ‖t e‖ ≤ κ) :
    ((L : ℝ) ^ d) ^ 2 / 8 ≤ ((univ : Finset ((Fin d → Fin L) × (Fin d → Fin L))).filter fun z ↦
      (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
          {c | staticCharge (hypercubicOpen L d) c =
            occNum vacuum + Pi.single z.1 1 - Pi.single z.2 1} ≤
        (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
          {c | staticCharge (hypercubicOpen L d) c = occNum vacuum} +
            (2 * |M| + 4 * √7 * d * κ)).card := by
  have h1 := FluxMatter.le_card_screened (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (m := mass M) (t := t) hg hypercubicOpen_src_ne_dst
    (s := occNum vacuum) ⟨(vacuum, 0), funext fun v ↦ by simp [staticCharge]⟩
    (p := 1 / 8) (by norm_num)
  have h2 : ((∑ v : Fin d → Fin L, occNum vacuum v : ℤ) : ℝ) = (L : ℝ) ^ d / 2 := by
    have h3 := two_mul_sum_vacuum (L := L) hd hL
    have h4 : (2 : ℝ) * ((∑ v : Fin d → Fin L, occNum vacuum v : ℤ) : ℝ) = (L : ℝ) ^ d := by
      exact_mod_cast h3
    linarith
  have h3 : ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) = (L : ℝ) ^ d := by simp
  rw [h2, h3] at h1
  refine le_trans (le_of_eq (by ring)) (h1.trans (Nat.cast_le.2 (card_le_card fun z hz ↦ ?_)))
  obtain ⟨-, -, h4⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨mem_univ _, h4.trans ?_⟩
  have h5 := hopSum_singleton_le (L := L) (d := d) hκ ht
  have h6 : mass M z.1 - mass M z.2 ≤ 2 * |M| := by
    have h7 : ∀ v : Fin d → Fin L, |mass M v| = |M| := fun v ↦ by
      rw [mass]
      split_ifs
      · exact abs_neg M
      · rfl
    linarith [le_abs_self (mass M z.1), neg_abs_le (mass M z.2), h7 z.1, h7 z.2]
  have h7 : √((1 - 1 / 8) / (1 / 8) : ℝ) = √7 := by norm_num
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_right (add_le_add (h5 z.1) (h5 z.2)) (Real.sqrt_nonneg 7)
  linarith

variable (L) in
/-- **There is no linear potential between static charges, at any coupling.** For every distance `R`
and every even `L` with `8 (2R + 1)^d < L^d` there are vertices `x`, `y` with `|x - y| > R`,
`|x - y| = Σ_i |x_i - y_i|`, for which the least energy with static charges `1` at `x` and `-1` at
`y` in addition to the staggered ones is at most `2 |M| + 4 √7 d κ` above the least energy without
them. -/
theorem exists_screened_pair [LinearOrder (Fin d → Fin L)] (hd : 0 < d) (hL : Even L) {g : ℝ}
    (hg : g ≠ 0) (M : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {t : HypercubicOpenLink L d → ℂ}
    (ht : ∀ e, ‖t e‖ ≤ κ) {R : ℕ} (hR : 8 * (2 * R + 1) ^ d < L ^ d) :
    ∃ x y : Fin d → Fin L, R < sumDist x y ∧
      (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
          {c | staticCharge (hypercubicOpen L d) c =
            occNum vacuum + Pi.single x 1 - Pi.single y 1} ≤
        (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
          {c | staticCharge (hypercubicOpen L d) c = occNum vacuum} +
            (2 * |M| + 4 * √7 * d * κ) := by
  by_contra h
  push Not at h
  have h1 := le_card_screened L hd hL hg M hκ ht
  have h2 : ((univ : Finset ((Fin d → Fin L) × (Fin d → Fin L))).filter fun z ↦
      sumDist z.1 z.2 ≤ R).card ≤ L ^ d * (2 * R + 1) ^ d := by
    rw [card_filter, Fintype.sum_prod_type]
    refine (sum_le_card_nsmul _ _ ((2 * R + 1) ^ d) fun x _ ↦ ?_).trans_eq (by simp)
    rw [← card_filter]
    exact card_filter_sumDist_le x R
  have h3 : ((L : ℝ) ^ d) ^ 2 / 8 ≤ (L : ℝ) ^ d * (2 * R + 1) ^ d := by
    refine h1.trans (le_trans (Nat.cast_le.2 ((card_le_card fun z hz ↦ ?_).trans h2)) (by simp))
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra h4
    exact absurd (mem_filter.1 hz).2 (not_le.2 (h z.1 z.2 (not_le.1 h4)))
  have h4 : 8 * (2 * (R : ℝ) + 1) ^ d < (L : ℝ) ^ d := by exact_mod_cast hR
  have h5 : (0 : ℝ) < (L : ℝ) ^ d := lt_of_le_of_lt (by positivity) h4
  nlinarith

end StaggeredQED

end LGT
