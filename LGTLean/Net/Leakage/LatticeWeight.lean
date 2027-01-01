/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Weights on a lattice that change slowly along the links

The occupation of one vertex of a lattice does not obey a closed bound under a Hamiltonian with
hopping terms, because particles come from the neighbours. A sum `Σ_w k_w n_w` of the occupations
with weights `0 ≤ k ≤ 1` does, if the weights change along every link at most by a fraction `a` of
their value, `ManyBody.IsLinkGradualWeight`: a hop along a link from `x` to `y` changes the sum by
`|k_x - k_y| ≤ a min(k_x, k_y)`. With `k_v = 1` at one vertex `v` the sum bounds `n_v`, and the
constants in the theorems on leakage contain only the sum `Σ_w k_w`, not the number of vertices.

* `ManyBody.isLinkGradualWeight_pow` — the powers `q^(d_w)` of a function `d` with values in `ℕ`
  that changes at most by one along every link, for `(1 + a) q ≥ 1`, for instance of a distance.
* `ManyBody.sum_pow_sum_natAbs_le` — `Σ_z q^(|z_1| + … + |z_D|) ≤ ((1 + q) / (1 - q))^D` over any
  finite set of points `z` of `ℤ^D`.
* `ManyBody.exists_isLinkGradualWeight_cubic` — for vertices at different positions in `ℤ^D`, links
  that change `Σ_i |z_i|` at most by one and any `ξ > 0` there are weights with `a = 1/ξ`, the value
  `1` at the origin, and a sum of at most `(1 + 2 ξ)^D`.
* `ManyBody.torusShift` — the displacements on the torus `(ℤ/L)^D`, with coordinates of least
  modulus; they have these properties.
* `ManyBody.sum_mul_ends_le` — a sum over the links of the values at both ends, as a sum over the
  vertices.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.
-/

open Finset

noncomputable section

namespace ManyBody

variable {V E : Type*}

/-! ### Weights and links -/

/-- **Weights that change slowly along the links**: `0 ≤ k ≤ 1`, and the values at the two ends of a
link differ at most by the factor `1 + a`. -/
structure IsLinkGradualWeight (src dst : E → V) (a : ℝ) (k : V → ℝ) : Prop where
  nonneg (v : V) : 0 ≤ k v
  le_one (v : V) : k v ≤ 1
  src_le (e : E) : k (src e) ≤ (1 + a) * k (dst e)
  dst_le (e : E) : k (dst e) ≤ (1 + a) * k (src e)

namespace IsLinkGradualWeight

variable {src dst : E → V} {a : ℝ} {k : V → ℝ} (h : IsLinkGradualWeight src dst a k)
include h

/-- The change along a link is at most the fraction `a` of the value at either end. -/
theorem abs_sub_mul_add_le (ha : 0 ≤ a) (e : E) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    |k (src e) - k (dst e)| * (m + n) ≤ a * (k (src e) * m + k (dst e) * n) := by
  have h1 : |k (src e) - k (dst e)| ≤ a * k (src e) := by
    rw [abs_le]
    constructor
    · linarith [h.dst_le e]
    · rcases le_total (k (src e)) (k (dst e)) with h2 | h2
      · linarith [mul_nonneg ha (h.nonneg (src e))]
      · linarith [h.src_le e, mul_le_mul_of_nonneg_left h2 ha]
  have h2 : |k (src e) - k (dst e)| ≤ a * k (dst e) := by
    rw [abs_le]
    constructor
    · rcases le_total (k (dst e)) (k (src e)) with h2 | h2
      · linarith [mul_nonneg ha (h.nonneg (dst e))]
      · linarith [h.dst_le e, mul_le_mul_of_nonneg_left h2 ha]
    · linarith [h.src_le e]
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 hm)
    (mul_le_mul_of_nonneg_right h2 hn)).trans_eq (by ring)

theorem abs_sub_le_one (e : E) : |k (src e) - k (dst e)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [h.nonneg (src e), h.nonneg (dst e), h.le_one (src e), h.le_one (dst e)]

end IsLinkGradualWeight

/-- **Powers of a distance are weights that change slowly**: `k_v = q^(d_v)`, where `d` changes at
most by one along every link and `(1 + a) q ≥ 1`. -/
theorem isLinkGradualWeight_pow {src dst : E → V} {a q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (haq : 1 ≤ (1 + a) * q) {d : V → ℕ} (hd : ∀ e, |(d (src e) : ℤ) - d (dst e)| ≤ 1) :
    IsLinkGradualWeight src dst a fun v ↦ q ^ d v := by
  have h1 : ∀ m n : ℕ, |(m : ℤ) - n| ≤ 1 → q ^ m ≤ (1 + a) * q ^ n := fun m n hmn ↦ by
    have ha : 0 ≤ 1 + a := by
      by_contra! h2
      linarith [mul_nonpos_of_nonpos_of_nonneg h2.le hq]
    have h2 : n ≤ m + 1 := by
      have := (abs_le.mp hmn).1
      omega
    calc q ^ m ≤ (1 + a) * q * q ^ m := le_mul_of_one_le_left (pow_nonneg hq m) haq
      _ = (1 + a) * q ^ (m + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 h2) ha
  exact ⟨fun _ ↦ pow_nonneg hq _, fun _ ↦ pow_le_one₀ hq hq1, fun e ↦ h1 _ _ (hd e),
    fun e ↦ h1 _ _ (by rw [abs_sub_comm]; exact hd e)⟩

/-- **A sum over the links as a sum over the vertices**: if the amplitudes of the links at every
vertex add up to at most `T`, then `Σ_e t_e (g(src e) + g(dst e)) ≤ T Σ_v g_v` for `g ≥ 0`. -/
theorem sum_mul_ends_le [Fintype V] [Fintype E] [DecidableEq V] {src dst : E → V}
    (hloop : ∀ e, src e ≠ dst e) {t : E → ℝ} {T : ℝ}
    (hT : ∀ v, ∑ e with src e = v ∨ dst e = v, t e ≤ T) {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) :
    ∑ e, t e * (g (src e) + g (dst e)) ≤ T * ∑ v, g v := by
  have h1 : ∑ v, (∑ e with src e = v ∨ dst e = v, t e) * g v =
      ∑ e, t e * (g (src e) + g (dst e)) := by
    simp only [sum_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, show ({v | src e = v ∨ dst e = v} : Finset V) = {src e, dst e} by
      ext v; simp [eq_comm], sum_pair (hloop e), mul_add]
  rw [← h1, mul_sum]
  exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hT v) (hg v)

/-- The amplitude of one link. -/
theorem le_of_sum_ends_le [Fintype E] [DecidableEq V] {src dst : E → V} {t : E → ℝ}
    (ht : ∀ e, 0 ≤ t e) {T : ℝ} (hT : ∀ v, ∑ e with src e = v ∨ dst e = v, t e ≤ T) (e : E) :
    t e ≤ T :=
  (single_le_sum (fun e _ ↦ ht e) (by simp : e ∈ ({e' | src e' = src e ∨ dst e' = src e} :
    Finset E))).trans (hT (src e))

/-! ### Geometric weights in `ℤ^D` -/

/-- `Σ_{|z| ≤ m} q^|z| ≤ (1 + q) / (1 - q)`. -/
theorem sum_Icc_pow_natAbs_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ z ∈ Icc (-m : ℤ) m, q ^ z.natAbs ≤ (1 + q) / (1 - q) := by
  have h1 : ∀ m : ℕ, (1 - q) * ∑ z ∈ Icc (-m : ℤ) m, q ^ z.natAbs = 1 + q - 2 * q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      have h2 : Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ) =
          insert (-(m + 1 : ℤ)) (insert (m + 1 : ℤ) (Icc (-m : ℤ) m)) := by
        ext z
        simp only [mem_insert, mem_Icc]
        push_cast
        omega
      have h3 : (-(m + 1 : ℤ)).natAbs = m + 1 := by omega
      have h4 : ((m + 1 : ℤ)).natAbs = m + 1 := by omega
      rw [h2, sum_insert, sum_insert, h3, h4, mul_add, mul_add, ih]
      · ring
      · simp
      · simp only [mem_insert, mem_Icc]
        omega
  rw [le_div_iff₀ (by linarith), mul_comm, h1]
  linarith [pow_nonneg hq (m + 1)]

/-- **The sum of `q^(|z_1| + … + |z_D|)`** over any finite set of points of `ℤ^D` is at most
`((1 + q) / (1 - q))^D`. -/
theorem sum_pow_sum_natAbs_le {D : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (s : Finset (Fin D → ℤ)) :
    ∑ z ∈ s, q ^ ∑ i, (z i).natAbs ≤ ((1 + q) / (1 - q)) ^ D := by
  set m := s.sup fun z ↦ univ.sup fun i ↦ (z i).natAbs with hm
  have h1 : s ⊆ Fintype.piFinset fun _ : Fin D ↦ Icc (-m : ℤ) m := fun z hz ↦ by
    rw [Fintype.mem_piFinset]
    intro i
    have h2 : (z i).natAbs ≤ m :=
      (le_sup (f := fun i ↦ (z i).natAbs) (mem_univ i)).trans
        (le_sup (f := fun z : Fin D → ℤ ↦ univ.sup fun i ↦ (z i).natAbs) hz)
    rw [mem_Icc]
    omega
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ pow_nonneg hq _).trans ?_
  simp only [← prod_pow_eq_pow_sum]
  rw [← prod_univ_sum (fun _ : Fin D ↦ Icc (-m : ℤ) m) fun _ z ↦ q ^ z.natAbs, prod_const,
    card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ pow_nonneg hq _) (sum_Icc_pow_natAbs_le hq hq1 m) D

/-- **Weights on a hypercubic lattice.** Let the vertices have different positions `φ_w ∈ ℤ^D`, and
let every link change `Σ_i |φ_i|` at most by one. For every `ξ > 0` there are weights that change
along every link at most by the fraction `1/ξ`, have the value `1` at the origin and a sum of at
most `(1 + 2 ξ)^D`, for any number of vertices. They are `(ξ / (1 + ξ))^(Σ_i |φ_i|)`. -/
theorem exists_isLinkGradualWeight_cubic [Fintype V] {src dst : E → V} {D : ℕ}
    {φ : V → Fin D → ℤ} (hφ : Function.Injective φ)
    (hφ1 : ∀ e, |((∑ i, (φ (src e) i).natAbs : ℕ) : ℤ) - (∑ i, (φ (dst e) i).natAbs : ℕ)| ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ k : V → ℝ, IsLinkGradualWeight src dst (1 / ξ) k ∧ (∀ v, φ v = 0 → k v = 1) ∧
      ∑ v, k v ≤ (1 + 2 * ξ) ^ D := by
  classical
  have h1 : 0 < 1 + ξ := by linarith
  refine ⟨fun v ↦ (ξ / (1 + ξ)) ^ ∑ i, (φ v i).natAbs,
    isLinkGradualWeight_pow (by positivity) ((div_le_one h1).mpr (by linarith)) (le_of_eq ?_) hφ1,
    fun v hv ↦ by simp [hv], ?_⟩
  · field_simp
    ring
  · have h2 := sum_pow_sum_natAbs_le (q := ξ / (1 + ξ)) (by positivity)
      ((div_lt_one h1).mpr (by linarith)) (univ.image φ)
    rw [sum_image fun _ _ _ _ h ↦ hφ h] at h2
    have h3 : (1 + ξ / (1 + ξ)) / (1 - ξ / (1 + ξ)) = 1 + 2 * ξ := by
      have h4 : 1 - ξ / (1 + ξ) = 1 / (1 + ξ) := by field_simp; ring
      rw [h4]
      field_simp
      ring
    rwa [h3] at h2

/-! ### The torus -/

/-- **The displacement** from `v` to `w` on the torus `(ℤ/L)^D`, with coordinates of least
modulus. -/
def torusShift {L D : ℕ} (v w : Fin D → ZMod L) : Fin D → ℤ := fun i ↦ (w i - v i).valMinAbs

variable {L D : ℕ}

theorem torusShift_injective (v : Fin D → ZMod L) : Function.Injective (torusShift v) :=
  fun _ _ h ↦ funext fun i ↦ sub_left_injective (ZMod.injective_valMinAbs (congrFun h i))

@[simp]
theorem torusShift_self (v : Fin D → ZMod L) : torusShift v v = 0 :=
  funext fun i ↦ by simp [torusShift]

/-- A step in one direction changes the least modulus at most by one. -/
theorem natAbs_valMinAbs_add_one_le [NeZero L] (z : ZMod L) :
    (z + 1).valMinAbs.natAbs ≤ z.valMinAbs.natAbs + 1 ∧
      z.valMinAbs.natAbs ≤ (z + 1).valMinAbs.natAbs + 1 := by
  have h1 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    rcases eq_or_ne L 1 with rfl | hL
    · exact (ZMod.natAbs_valMinAbs_le _).trans (by norm_num)
    · have : Fact (1 < L) := ⟨by have := NeZero.ne L; omega⟩
      rw [ZMod.valMinAbs_natAbs_eq_min]
      exact (min_le_left _ _).trans (ZMod.val_one L).le
  have h2 : ∀ x y : ZMod L, (x + y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs :=
    fun x y ↦ (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)
  refine ⟨(h2 z 1).trans (by omega), ?_⟩
  have h3 := h2 (z + 1) (-1)
  rw [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h3
  omega

/-- **A step to a neighbour changes `Σ_i |w_i - v_i|` at most by one** on the torus. -/
theorem abs_sum_torusShift_sub_le [NeZero L] (v w : Fin D → ZMod L) (μ : Fin D) :
    |((∑ i, (torusShift v w i).natAbs : ℕ) : ℤ) -
      (∑ i, (torusShift v (w + Pi.single μ 1) i).natAbs : ℕ)| ≤ 1 := by
  have h0 : ∑ i ∈ univ.erase μ, (torusShift v w i).natAbs =
      ∑ i ∈ univ.erase μ, (torusShift v (w + Pi.single μ 1) i).natAbs :=
    sum_congr rfl fun i hi ↦ by simp [torusShift, Pi.single_eq_of_ne (ne_of_mem_erase hi)]
  have h3 : ∀ w' : Fin D → ZMod L, ∑ i, (torusShift v w' i).natAbs =
      (torusShift v w' μ).natAbs + ∑ i ∈ univ.erase μ, (torusShift v w' i).natAbs :=
    fun w' ↦ (add_sum_erase _ _ (mem_univ μ)).symm
  rw [h3 w, h3 (w + Pi.single μ 1), h0]
  have h1 := natAbs_valMinAbs_add_one_le (w μ - v μ)
  have h2 : torusShift v (w + Pi.single μ 1) μ = (w μ - v μ + 1).valMinAbs := by
    simp [torusShift, add_sub_right_comm]
  rw [h2, torusShift, abs_le, Nat.cast_add, Nat.cast_add]
  omega

end ManyBody
