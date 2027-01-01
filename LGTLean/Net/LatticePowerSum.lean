/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LatticeShell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Power laws on `ℤ^d`

Sums over the points of `ℤ^d` are bounded by the number of points in the layers of unit width around
a point (`ManyBody.card_latticeShell_le`) and a sum of powers over the layers. The constants do not
depend on the finite part of the lattice.

* `ManyBody.sum_range_rpow_le` — `∑_{k < N} (R + k)^{-β} ≤ β / (β - 1) R^{-(β - 1)}` for `β > 1` and
  `R ≥ 1`.
* `ManyBody.sum_dist_rpow_le` — the sum of `|v - w|^{-α}`, `α > d`, over the points `w` with
  `|v - w| ≥ R` is at most `12 d^{3/2} 6^{d-1} (α - d + 1) / (α - d) R^{-(α - d)}`.
* `ManyBody.sum_norm_crossing_le` — the terms of a power law that reach across a shell: if for every
  site `v` the terms that act on `v` and on a site at distance more than `R` have norms with sum at
  most `J R^{-β}`, `β > 1`, then the terms that reach across the shell of width `ℓ` around a ball of
  radius `s ≤ L` have norms with sum at most `12 d^{3/2} (3 L)^{d-1} J β / (β - 1) ℓ^{-(β - 1)}`.

The statements mention no gauge theory and belong in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody

/-- The sum of `(R + k)^{-β}`, `β > 1`, `R ≥ 1`, is at most `β / (β - 1) R^{-(β - 1)}`. -/
theorem sum_range_rpow_le {β R : ℝ} (hβ : 1 < β) (hR : 1 ≤ R) (N : ℕ) :
    ∑ k ∈ range N, (R + k) ^ (-β) ≤ β / (β - 1) * R ^ (-(β - 1)) := by
  have hR0 : 0 < R := by linarith
  have hβ0 : 0 < β - 1 := by linarith
  have h0 : R ^ (-β) ≤ R ^ (-(β - 1)) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h1 : ∑ k ∈ range N, (R + ((k + 1 : ℕ) : ℝ)) ^ (-β) ≤ R ^ (-(β - 1)) / (β - 1) := by
    have h2 : AntitoneOn (fun x : ℝ ↦ x ^ (-β)) (Set.Icc R (R + N)) := fun a ha b _ hab ↦
      Real.rpow_le_rpow_of_nonpos (hR0.trans_le ha.1) hab (by linarith)
    refine h2.sum_le_integral.trans ?_
    rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
    · have h3 : 0 ≤ (R + N) ^ (-(β - 1)) := by positivity
      rw [show -β + 1 = -(β - 1) by ring, div_neg, ← neg_div]
      gcongr
      linarith
    · rw [Set.uIcc_of_le (by linarith [N.cast_nonneg (α := ℝ)])]
      exact fun h ↦ hR0.not_ge h.1
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    positivity
  | succ N =>
    rw [sum_range_succ']
    rw [sum_range_succ] at h1
    have h4 : 0 ≤ (R + ((N + 1 : ℕ) : ℝ)) ^ (-β) := by positivity
    have h5 : β / (β - 1) * R ^ (-(β - 1)) = R ^ (-(β - 1)) / (β - 1) + R ^ (-(β - 1)) := by
      field_simp
      ring
    rw [h5, Nat.cast_zero, add_zero]
    linarith

variable {d : ℕ}

theorem one_le_dist_latticePoint {v w : Fin d → ℤ} (h : v ≠ w) :
    1 ≤ dist (latticePoint v) (latticePoint w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [EuclideanSpace.dist_eq, Real.one_le_sqrt]
  refine le_trans ?_ (single_le_sum
    (f := fun i ↦ dist ((latticePoint v).ofLp i) ((latticePoint w).ofLp i) ^ 2)
    (fun i _ ↦ sq_nonneg _) (mem_univ i))
  have h1 : (1 : ℝ) ≤ |((v i - w i : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  rw [Int.cast_sub] at h1
  exact one_le_pow₀ (by simpa [Real.dist_eq] using h1)

/-- The number of points of `ℤ^d` in a layer of unit width, for an outer radius that can be less
than `1`. -/
theorem card_latticeLayer_le (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) {L s : ℝ} (hL : 1 ≤ L)
    (hs : s ≤ L) (Λ : Finset (Fin d → ℤ)) :
    (#{v ∈ Λ | s - 1 < dist (latticePoint v) x ∧ dist (latticePoint v) x ≤ s} : ℝ) ≤
      12 * d * √d * (3 * L) ^ (d - 1) := by
  rcases le_total 1 s with h | h
  · refine (card_latticeShell_le hd x le_rfl h Λ).trans ?_
    have h1 : (3 * s) ^ (d - 1) ≤ (3 * L) ^ (d - 1) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d : ℝ) * √d),
      (by positivity : 0 ≤ (d : ℝ) * √d * (3 * L) ^ (d - 1))]
  · have h1 := card_latticeShell_le hd x (one_le_two (α := ℝ)) le_rfl Λ
    refine (Nat.cast_le.2 (card_le_card fun v hv ↦ ?_)).trans (h1.trans ?_)
    · obtain ⟨hv, -, h2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨hv, by linarith [dist_nonneg (x := latticePoint v) (y := x)], h2.trans h⟩
    · have h2 : ((3 : ℝ) * 1) ^ (d - 1) ≤ (3 * L) ^ (d - 1) := by gcongr
      calc _ = 12 * d * √d * (3 * 1) ^ (d - 1) := by ring
        _ ≤ _ := by gcongr

/-- **The tail of a power law**: for `α > d` and `R ≥ 1` the sum of `|v - w|^{-α}` over a finite set
of points `w ∈ ℤ^d` with `|v - w| ≥ R` is at most
`12 d^{3/2} 6^{d-1} (α - d + 1) / (α - d) R^{-(α - d)}`. -/
theorem sum_dist_rpow_le (hd : 0 < d) {α R : ℝ} (hα : d < α) (hR : 1 ≤ R) (v : Fin d → ℤ)
    (Λ : Finset (Fin d → ℤ)) :
    ∑ w ∈ Λ with R ≤ dist (latticePoint w) (latticePoint v),
      dist (latticePoint w) (latticePoint v) ^ (-α) ≤
      12 * d * √d * 6 ^ (d - 1) * ((α - d + 1) / (α - d)) * R ^ (-(α - d)) := by
  set f : (Fin d → ℤ) → ℝ := fun w ↦ dist (latticePoint w) (latticePoint v) with hf
  have hα0 : 0 ≤ α := d.cast_nonneg.trans hα.le
  let g : (Fin d → ℤ) → ℕ := fun w ↦ ⌊f w - R⌋₊
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ ({w ∈ Λ | R ≤ f w} : Finset _), g w ∈ range N :=
    ⟨({w ∈ Λ | R ≤ f w} : Finset _).sup g + 1, fun w hw ↦
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := g) hw))⟩
  rw [← sum_fiberwise_of_maps_to hN]
  calc _ ≤ ∑ k ∈ range N, 12 * d * √d * 6 ^ (d - 1) * (R + k) ^ (-(α - d + 1)) := by
        refine sum_le_sum fun k _ ↦ ?_
        have hk0 : 0 < R + k := by positivity
        have hk1 : 1 ≤ R + k := hR.trans (le_add_of_nonneg_right k.cast_nonneg)
        have hk : ∀ w ∈ ({w ∈ ({w ∈ Λ | R ≤ f w} : Finset _) | g w = k} : Finset _),
            R + k ≤ f w ∧ f w ≤ R + k + 1 := fun w hw ↦ by
          obtain ⟨hw, hgk⟩ := mem_filter.1 hw
          have hgk' : (⌊f w - R⌋₊ : ℝ) = k := congrArg Nat.cast hgk
          have h1 := Nat.floor_le (a := f w - R) (sub_nonneg.2 (mem_filter.1 hw).2)
          have h2 := (Nat.lt_floor_add_one (f w - R)).le
          rw [hgk'] at h1 h2
          exact ⟨by linarith, by linarith⟩
        have h1 : (#({w ∈ ({w ∈ Λ | R ≤ f w} : Finset _) | g w = k} : Finset _) : ℝ) ≤
            6 * d * √d * 2 * (3 * (R + k + 1)) ^ (d - 1) := by
          refine le_trans (Nat.cast_le.2 (card_le_card fun w hw ↦ ?_))
            (card_latticeShell_le hd (latticePoint v) one_le_two (by linarith) Λ)
          exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hw).1).1, by linarith [(hk w hw).1],
            (hk w hw).2⟩
        have h2 : (3 * (R + k + 1)) ^ (d - 1) ≤ 6 ^ (d - 1) * (R + k) ^ (d - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have h3 : (R + k) ^ (d - 1) * (R + k) ^ (-α) = (R + k) ^ (-(α - d + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hk0, Nat.cast_sub hd]
          congr 1
          push_cast
          ring
        calc _ ≤ ∑ w ∈ ({w ∈ ({w ∈ Λ | R ≤ f w} : Finset _) | g w = k} : Finset _),
              (R + k) ^ (-α) := sum_le_sum fun w hw ↦
                Real.rpow_le_rpow_of_nonpos hk0 (hk w hw).1 (by linarith)
          _ ≤ 6 * d * √d * 2 * (6 ^ (d - 1) * (R + k) ^ (d - 1)) * (R + k) ^ (-α) := by
              rw [sum_const, nsmul_eq_mul]
              have := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              gcongr
          _ = 12 * d * √d * 6 ^ (d - 1) * ((R + k) ^ (d - 1) * (R + k) ^ (-α)) := by ring
          _ = _ := by rw [h3]
    _ ≤ 12 * d * √d * 6 ^ (d - 1) *
        ((α - d + 1) / (α - d + 1 - 1) * R ^ (-(α - d + 1 - 1))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_rpow_le (by linarith) hR N) (by positivity)
    _ = _ := by
        rw [add_sub_cancel_right]
        ring

private theorem le_sum_sum {ι κ : Type*} {F : ι → κ → ℝ} (hF : ∀ i k, 0 ≤ F i k) {s : Finset ι}
    {t : ι → Finset κ} {i : ι} (hi : i ∈ s) {k : κ} (hk : k ∈ t i) :
    F i k ≤ ∑ i ∈ s, ∑ k ∈ t i, F i k :=
  (single_le_sum (fun k _ ↦ hF i k) hk).trans
    (single_le_sum (f := fun i ↦ ∑ k ∈ t i, F i k) (fun i _ ↦ sum_nonneg fun k _ ↦ hF i k) hi)

/-- **The terms of a power law that reach across a shell.** Let `T_a` be terms on sets
`X_a ⊆ Λ ⊆ ℤ^d` such that, for every site `v` and `R ≥ ℓ`, the norms of the terms that act on `v`
and on a site at distance more than `R` from `v` have sum at most `J R^{-β}`, with `β > 1`. Then,
for `L ≥ 1`, `s ≤ L` and `ℓ ≥ 1`, the norms of the terms that act both on a site at distance at most
`s` from `x` and on a site at distance more than `s + ℓ` have sum at most
`12 d^{3/2} (3 L)^{d-1} J β / (β - 1) ℓ^{-(β - 1)}`. -/
theorem sum_norm_crossing_le {E τ : Type*} [SeminormedAddCommGroup E] [Fintype τ]
    {X : τ → Finset (Fin d → ℤ)} {T : τ → E} {Λ : Finset (Fin d → ℤ)} (hX : ∀ a, X a ⊆ Λ)
    (hd : 0 < d) {β ℓ J : ℝ} (hβ : 1 < β) (hℓ : 1 ≤ ℓ) (hJ0 : 0 ≤ J)
    (hJ : ∀ v ∈ Λ, ∀ R, ℓ ≤ R → open scoped Classical in
      ∑ a with v ∈ X a ∧ ∃ w ∈ X a, R < dist (latticePoint w) (latticePoint v), ‖T a‖ ≤
        J * R ^ (-β)) (x : EuclideanSpace ℝ (Fin d)) {L s : ℝ} (hL : 1 ≤ L) (hs : s ≤ L) :
    open scoped Classical in ∑ a with (∃ u ∈ X a, dist (latticePoint u) x ≤ s) ∧
      ∃ v ∈ X a, s + ℓ < dist (latticePoint v) x, ‖T a‖ ≤
      12 * d * √d * (3 * L) ^ (d - 1) * J * (β / (β - 1)) * ℓ ^ (-(β - 1)) := by
  classical
  set ρ : (Fin d → ℤ) → ℝ := fun v ↦ dist (latticePoint v) x with hρ
  let N := ⌊s⌋₊ + 1
  let W : ℕ → Finset (Fin d → ℤ) := fun k ↦ {v ∈ Λ | s - k - 1 < ρ v ∧ ρ v ≤ s - k}
  let Q : ℕ → (Fin d → ℤ) → τ → Prop := fun k u a ↦
    u ∈ X a ∧ ∃ w ∈ X a, ℓ + k < dist (latticePoint w) (latticePoint u)
  calc _ ≤ ∑ a, ∑ k ∈ range N, ∑ u ∈ W k, if Q k u a then ‖T a‖ else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun a _ ↦ ?_
        have h0 : ∀ k u, 0 ≤ if Q k u a then ‖T a‖ else 0 := fun k u ↦ by
          split_ifs
          exacts [norm_nonneg _, le_rfl]
        split_ifs with h
        · obtain ⟨⟨u, hu, hus⟩, v, hv, hvs⟩ := h
          have h1 := Nat.floor_le (sub_nonneg.2 hus)
          have h2 := Nat.lt_floor_add_one (s - ρ u)
          have h3 : ⌊s - ρ u⌋₊ ∈ range N := mem_range.2 (Nat.lt_succ_of_le
            (Nat.floor_le_floor (sub_le_self _ dist_nonneg)))
          have h4 : u ∈ W ⌊s - ρ u⌋₊ :=
            mem_filter.2 ⟨hX a hu, by linarith, by linarith⟩
          have h5 : Q ⌊s - ρ u⌋₊ u a := by
            refine ⟨hu, v, hv, ?_⟩
            have := dist_triangle (latticePoint v) (latticePoint u) x
            change s + ℓ < ρ v at hvs
            change ρ v ≤ _ + ρ u at this
            linarith
          exact (ite_eq_left h5).symm.trans_le
            (le_sum_sum (F := fun k u ↦ if Q k u a then ‖T a‖ else 0) h0 h3 h4)
        · exact sum_nonneg fun k _ ↦ sum_nonneg fun w _ ↦ h0 k w
    _ = ∑ k ∈ range N, ∑ u ∈ W k, ∑ a with Q k u a, ‖T a‖ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ ∑ k ∈ range N, 12 * d * √d * (3 * L) ^ (d - 1) * J * (ℓ + k) ^ (-β) := by
        refine sum_le_sum fun k _ ↦ ?_
        have h1 : (#(W k) : ℝ) ≤ 12 * d * √d * (3 * L) ^ (d - 1) :=
          card_latticeLayer_le hd x hL ((sub_le_self _ k.cast_nonneg).trans hs) Λ
        calc _ ≤ ∑ u ∈ W k, J * (ℓ + k) ^ (-β) := sum_le_sum fun u hu ↦ by
              convert hJ u (mem_filter.1 hu).1 (ℓ + k) (le_add_of_nonneg_right k.cast_nonneg)
          _ = #(W k) * (J * (ℓ + k) ^ (-β)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 12 * d * √d * (3 * L) ^ (d - 1) * (J * (ℓ + k) ^ (-β)) := by gcongr
          _ = _ := by ring
    _ ≤ 12 * d * √d * (3 * L) ^ (d - 1) * J * (β / (β - 1) * ℓ ^ (-(β - 1))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_rpow_le hβ hℓ N) (by positivity)
    _ = _ := by ring

end ManyBody
