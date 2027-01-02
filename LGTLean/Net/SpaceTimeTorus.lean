/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterBounds
import LGTLean.Net.UniformSharpness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Random clusters on a torus in space and time with small time steps

The vertices are `(y, s)`, `y` in the torus `(ℤ/M)^d` and `s ∈ ℤ/T` a number of time steps, with
`τ ≥ 1` steps in a unit of time. The bonds go from every vertex to its neighbours in space and in
time. With the odds `α/τ` in space and `q τ/β` in time and spins in a group of order `q`, the random
clusters are those of the quantum Potts model with `q` colours,
`-α Σ_{⟨ij⟩} δ(s_i, s_j) - β Σ_i E_i`, with the time step `Δ = 1/τ`: the factor
`1 + Δ α δ(s_i, s_j)` gives the odds `Δ α`, and `1 + Δ β E_i`, `E_i` the matrix with all entries
`1/q`, gives the odds `q/(Δ β)`.

* `LGT.SpaceTime.dist`: the largest distance in one of the directions, the time in units of `τ`
  steps. The ends of a bond have at most the distance one, and it is invariant under all
  translations, also by single time steps.
* `LGT.SpaceTime.radiusProb_eq`: so the probability of a connection to the distance `n` is the same
  for all vertices.
* `LGT.SpaceTime.one_sub_radiusProb_one_ge`: **the probability that a vertex is not joined to the
  distance one is at least `(β/(q + β))² e^{-6dα}`, for all `τ ≥ 1` and `T ≥ 2 τ + 1`.**

* `LGT.SpaceTime.exists_deriv_curveProb_ge`: the differential inequality of
  `LGTLean/Net/HomogeneousClusters.lean` along `α e^t`, `β e^{-t}`, with a constant that does not
  depend on `τ`. Both couplings have to move: with `α` alone the bonds in time do not contribute.
* `LGT.SpaceTime.exists_curveProb_ge`: **if at `t₀` the probability of a connection to a large
  distance `N` is at least a power of `1/N`, then at every `t₁ > t₀` the probability of a connection
  to a given distance is at least `c (t₁ - t₀) - ε`, uniformly in `τ` and the size of the torus.**
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

/-- The vertices of the torus in space and time. -/
abbrev Vertex (d M T : ℕ) := (Fin d → ZMod M) × ZMod T

/-- The bonds: `none` is the direction of time. -/
abbrev Bond (d M T : ℕ) := Vertex d M T × Option (Fin d)

variable {d M T : ℕ}

/-- The step in a direction. -/
def step : Option (Fin d) → Vertex d M T
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- The ends of a bond. -/
def ends (e : Bond d M T) : Finset (Vertex d M T) := {e.1, e.1 + step e.2}

theorem mem_ends {e : Bond d M T} {v : Vertex d M T} :
    v ∈ ends e ↔ v = e.1 ∨ v = e.1 + step e.2 := by simp [ends]

theorem card_ends_le (e : Bond d M T) : (ends e).card ≤ 2 := card_le_two

/-- The odds, for `τ` time steps in a unit of time. -/
def odds (q α β τ : ℝ) (e : Bond d M T) : ℝ := if e.2 = none then q * τ / β else α / τ

theorem odds_pos {q α β τ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)
    (e : Bond d M T) : 0 < odds q α β τ e := by
  unfold odds
  split_ifs <;> positivity

/-! ### The distance -/

/-- The length of a vector: the largest number of steps in space, and the number of time steps
divided by `τ`. -/
def len (τ : ℝ) (z : Vertex d M T) : ℝ :=
  max ((univ.sup fun i ↦ (z.1 i).valMinAbs.natAbs : ℕ) : ℝ) ((z.2.valMinAbs.natAbs : ℝ) / τ)

/-- **The distance** `len τ (x - y)`. -/
def dist (τ : ℝ) (x y : Vertex d M T) : ℝ := len τ (x - y)

theorem dist_self (τ : ℝ) (x : Vertex d M T) : dist τ x x = 0 := by
  have h : (univ.sup fun _ : Fin d ↦ (0 : ℕ)) = 0 := by simp
  simp [dist, len, h]

theorem dist_comm (τ : ℝ) (x y : Vertex d M T) : dist τ x y = dist τ y x := by
  have h : ∀ z : Vertex d M T, len τ (-z) = len τ z := fun z ↦ by
    simp only [len, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]
  rw [dist, dist, ← h, neg_sub]

/-- The triangle inequality, for `τ > 0`. -/
theorem dist_triangle {τ : ℝ} (hτ : 0 < τ) (x y z : Vertex d M T) :
    dist τ x z ≤ dist τ x y + dist τ y z := by
  have hadd : ∀ {n : ℕ} (a b : ZMod n), (a + b).valMinAbs.natAbs ≤
      a.valMinAbs.natAbs + b.valMinAbs.natAbs := fun a b ↦
    (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
  have h : ∀ u v : Vertex d M T, len τ (u + v) ≤ len τ u + len τ v := fun u v ↦ by
    refine max_le ?_ ?_
    · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
      rw [← Nat.cast_add, Nat.cast_le]
      refine Finset.sup_le fun i hi ↦ (hadd (u.1 i) (v.1 i)).trans (Nat.add_le_add ?_ ?_)
      · exact le_sup (f := fun i ↦ (u.1 i).valMinAbs.natAbs) hi
      · exact le_sup (f := fun i ↦ (v.1 i).valMinAbs.natAbs) hi
    · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (hadd u.2 v.2)) hτ.le
  have h1 := h (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h1

theorem natAbs_valMinAbs_natCast_le {n : ℕ} (k : ℕ) (hk : 2 * k ≤ n) :
    ((k : ZMod n).valMinAbs).natAbs = k := by
  rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]

theorem natAbs_valMinAbs_one_le (n : ℕ) : ((1 : ZMod n).valMinAbs).natAbs ≤ 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact le_rfl
    · exact (ZMod.natAbs_valMinAbs_le (1 : ZMod 1)).trans (by norm_num)
  · have h1 := natAbs_valMinAbs_natCast_le (n := n) 1 (by omega)
    rw [Nat.cast_one] at h1
    exact h1.le

theorem len_step_le {τ : ℝ} (hτ : 1 ≤ τ) (o : Option (Fin d)) :
    len τ (step o : Vertex d M T) ≤ 1 := by
  rcases o with - | i
  · refine max_le ?_ ?_
    · simp [step]
    · rw [div_le_one (by linarith)]
      have h1 : (((1 : ZMod T).valMinAbs.natAbs : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast natAbs_valMinAbs_one_le T
      exact h1.trans hτ
  · refine max_le ?_ ?_
    · have h1 : (univ.sup fun j ↦
          ((step (some i) : Vertex d M T).1 j).valMinAbs.natAbs) ≤ 1 := by
        refine Finset.sup_le fun j _ ↦ ?_
        change ((Pi.single i (1 : ZMod M) : Fin d → ZMod M) j).valMinAbs.natAbs ≤ 1
        by_cases h : j = i
        · subst h
          rw [Pi.single_eq_same]
          exact natAbs_valMinAbs_one_le M
        · simp [Pi.single_eq_of_ne h]
      exact_mod_cast h1
    · simp [step]

/-- **The ends of a bond** have at most the distance one. -/
theorem dist_ends_le {τ : ℝ} (hτ : 1 ≤ τ) (e : Bond d M T) :
    ∀ u ∈ ends e, ∀ v ∈ ends e, dist τ u v ≤ 1 := by
  have h1 : dist τ (e.1 + step e.2) e.1 ≤ 1 := by
    rw [dist, add_sub_cancel_left]
    exact len_step_le hτ e.2
  intro u hu v hv
  rcases mem_ends.1 hu with rfl | rfl <;> rcases mem_ends.1 hv with rfl | rfl
  · rw [dist_self]; exact zero_le_one
  · rwa [dist_comm]
  · exact h1
  · rw [dist_self]; exact zero_le_one

variable [NeZero M] [NeZero T] {G : Type*} [CommGroup G] [Finite G]

/-! ### Translations -/

/-- **All vertices are equivalent**, for odds that depend on the direction only. -/
theorem radiusProb_eq {a : Bond d M T → ℝ} (ha : ∀ x y o, a (x, o) = a (y, o)) (τ : ℝ) (n : ℕ)
    (x y : Vertex d M T) :
    radiusProb G ends (dist τ) a n x = radiusProb G ends (dist τ) a n y := by
  have h1 := radiusProb_map (G := G) (S := ends) (ρ := dist τ) (a := a) (Equiv.addRight (x - y))
    ((Equiv.addRight (x - y)).prodCongr (Equiv.refl (Option (Fin d)))) (fun e ↦ ?_)
    (fun e ↦ ha _ _ e.2) (fun u v ↦ ?_) n y
  · have h2 : (Equiv.addRight (x - y)) y = x := add_sub_cancel y x
    rwa [h2] at h1
  · simp only [ends, map_insert, map_singleton]
    change ({e.1 + (x - y), e.1 + (x - y) + step e.2} : Finset (Vertex d M T)) =
      {e.1 + (x - y), e.1 + step e.2 + (x - y)}
    rw [add_right_comm]
  · simp only [dist, Equiv.coe_addRight, add_sub_add_right_eq_sub]

/-! ### One unit of space and time -/

/-- The vertex `k` time steps later. -/
def later (x : Vertex d M T) (k : ℤ) : Vertex d M T := (x.1, x.2 + (k : ZMod T))

theorem later_eq_iff {x : Vertex d M T} {j k : ℤ} (h : |j - k| < T) :
    later x j = later x k ↔ j = k := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1 ▸ rfl⟩
  have h2 : (j : ZMod T) = k := add_left_cancel (Prod.ext_iff.1 h1).2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub k j T).1 h2.symm
  have h4 := Int.eq_zero_of_abs_lt_dvd h3 h
  omega

/-- The vertices up to `h < τ` time steps before or after `x` have a distance less than one from
`x`, if `2 h ≤ T`. -/
theorem dist_later_lt {τ : ℝ} (hτ : 0 < τ) (x : Vertex d M T) {h : ℕ} (hh : (h : ℝ) < τ)
    (hT : 2 * h ≤ T) {k : ℤ} (hk : |k| ≤ h) : dist τ x (later x k) < 1 := by
  have h1 : ((-(k : ZMod T)).valMinAbs).natAbs ≤ h := by
    have hk' : k.natAbs ≤ h := by
      rw [Int.abs_eq_natAbs] at hk
      exact_mod_cast hk
    rw [ZMod.natAbs_valMinAbs_neg]
    rcases Int.natAbs_eq k with h2 | h2
    · rw [h2, Int.cast_natCast, natAbs_valMinAbs_natCast_le _ (by omega)]
      exact hk'
    · rw [h2, Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg,
        natAbs_valMinAbs_natCast_le _ (by omega)]
      exact hk'
  have h2 : x - later x k = (0, -(k : ZMod T)) := Prod.ext (sub_self _) (by
    change x.2 - (x.2 + (k : ZMod T)) = _
    ring)
  rw [dist, h2, len]
  refine max_lt (by simp) ((div_lt_one hτ).2 (lt_of_le_of_lt ?_ hh))
  exact_mod_cast h1

/-- For the vertices up to `h` time steps before and after `x`: the `h + 1` bonds in time that
follow `x` (`upper`), the `h + 1` bonds in time that precede `x` (`lower`), and the bonds in space
at these vertices (`side`). -/
def upper (x : Vertex d M T) (h : ℕ) : Finset (Bond d M T) :=
  (range (h + 1)).image fun j : ℕ ↦ (later x (j : ℤ), none)

@[inherit_doc upper]
def lower (x : Vertex d M T) (h : ℕ) : Finset (Bond d M T) :=
  (range (h + 1)).image fun j : ℕ ↦ (later x (-((j + 1 : ℕ) : ℤ)), none)

@[inherit_doc upper]
def side (x : Vertex d M T) (h : ℕ) : Finset (Bond d M T) :=
  ((Icc (-h : ℤ) h) ×ˢ (univ : Finset (Fin d)) ×ˢ (univ : Finset Bool)).image fun p ↦
    (if p.2.2 then later x p.1 else later x p.1 - step (some p.2.1), some p.2.1)

/-- Consider the vertices up to `h` time steps before and after `x`. **If one of the `h + 1` bonds
in time that follow `x` and one of the `h + 1` that precede it are closed, and no bond in space at
these vertices is open**, then `x` is not connected to a set `b` that contains none of these
vertices. -/
theorem not_reach_of_cut {x : Vertex d M T} {h : ℕ} {O : Finset (Bond d M T)}
    (h1 : ¬upper x h ⊆ O) (h2 : ¬lower x h ⊆ O) (h3 : Disjoint (side x h) O)
    {b : Finset (Vertex d M T)} (hb : ∀ k : ℤ, |k| ≤ h → later x k ∉ b) : ¬Reach ends O b x := by
  obtain ⟨e₁, he₁, he₁'⟩ := not_subset.1 h1
  obtain ⟨j₁, hj₁, rfl⟩ := mem_image.1 he₁
  obtain ⟨e₂, he₂, he₂'⟩ := not_subset.1 h2
  obtain ⟨j₂, hj₂, rfl⟩ := mem_image.1 he₂
  have hj₁ := mem_range.1 hj₁
  have hj₂ := mem_range.1 hj₂
  have hlater : ∀ k : ℤ, later x k + step none = later x (k + 1) := fun k ↦
    Prod.ext (add_zero _) (by
      change x.2 + (k : ZMod T) + 1 = x.2 + ((k + 1 : ℤ) : ZMod T)
      push_cast
      ring)
  have key : ∀ v, Reach ends O b v →
      ¬∃ k : ℤ, -(j₂ : ℤ) ≤ k ∧ k ≤ j₁ ∧ v = later x k := fun v hv ↦ by
    induction hv with
    | start hv =>
      rintro ⟨k, hk1, hk2, rfl⟩
      exact hb k (abs_le.2 ⟨by omega, by omega⟩) hv
    | @step u v e _ he hu hv ih =>
      rintro ⟨k, hk1, hk2, rfl⟩
      refine ih ?_
      obtain ⟨y, - | i⟩ := e
      · rcases mem_ends.1 hv with h4 | h4
        · -- `v` is the lower end
          change later x k = y at h4
          subst h4
          rcases mem_ends.1 hu with h5 | h5
          · exact ⟨k, hk1, hk2, h5⟩
          · refine ⟨k + 1, by omega, ?_, h5.trans (hlater k)⟩
            by_contra h6
            obtain rfl : k = j₁ := by omega
            exact he₁' he
        · -- `v` is the upper end
          have h6 : y = later x (k - 1) := by
            have h7 := hlater (k - 1)
            rw [sub_add_cancel, h4] at h7
            exact (add_right_cancel h7).symm
          subst h6
          rcases mem_ends.1 hu with h5 | h5
          · refine ⟨k - 1, ?_, by omega, h5⟩
            by_contra h6
            obtain rfl : k = -(j₂ : ℤ) := by omega
            refine he₂' ?_
            have h7 : (-(j₂ : ℤ) - 1) = -((j₂ + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [← h7]
            exact he
          · exact ⟨k, hk1, hk2, h5.trans h4.symm⟩
      · refine (disjoint_left.1 h3 ?_ he).elim
        have hk : k ∈ Icc (-h : ℤ) h := mem_Icc.2 ⟨by omega, by omega⟩
        rcases mem_ends.1 hv with h4 | h4
        · refine mem_image.2 ⟨(k, i, true), by simp [mem_Icc.1 hk], ?_⟩
          exact Prod.ext h4 rfl
        · refine mem_image.2 ⟨(k, i, false), by simp [mem_Icc.1 hk], ?_⟩
          refine Prod.ext ?_ rfl
          change later x k - step (some i) = y
          rw [h4]
          exact add_sub_cancel_right y _
  exact fun hx ↦ key x hx ⟨0, by omega, by omega, Prod.ext rfl (by simp [later])⟩

/-- **The probability that a vertex is not joined to the distance one is at least
`(β/(q + β))² e^{-6dα}`**, for `q, α, β > 0`, every number `τ ≥ 1` of time steps in a unit of time
and `T ≥ 2 τ + 1`. -/
theorem one_sub_radiusProb_one_ge {q α β τ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 1 ≤ τ)
    (hT : 2 * τ + 1 ≤ T) (x : Vertex d M T) :
    (β / (q + β)) ^ 2 * Real.exp (-(6 * d * α)) ≤
      1 - radiusProb G ends (dist τ) (odds q α β τ) 1 x := by
  classical
  have hτ0 : 0 < τ := by linarith
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ0
  -- the largest number of steps with a length below one
  obtain ⟨h, hh1, hh2⟩ : ∃ h : ℕ, (h : ℝ) < τ ∧ τ ≤ h + 1 := by
    refine ⟨⌈τ⌉₊ - 1, ?_, ?_⟩
    · have h1 : 0 < ⌈τ⌉₊ := Nat.ceil_pos.2 hτ0
      have h2 := Nat.ceil_lt_add_one hτ0.le
      rw [Nat.cast_sub h1]
      push_cast
      linarith
    · have h1 : 0 < ⌈τ⌉₊ := Nat.ceil_pos.2 hτ0
      have h2 := Nat.le_ceil τ
      rw [Nat.cast_sub h1]
      push_cast
      linarith
  have hT' : 2 * h + 1 < T := by
    have : (2 : ℝ) * h + 1 < T := by linarith
    exact_mod_cast this
  -- the cut
  have hinj : ∀ (f : ℕ → ℤ), (∀ i j : ℕ, i ≤ h → j ≤ h → |f i - f j| < T) →
      (∀ i j, f i = f j → i = j) →
      ((range (h + 1)).image fun j ↦ ((later x (f j), none) : Bond d M T)).card = h + 1 :=
    fun f hf hf' ↦ by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj hij
      have hi := mem_range.1 (mem_coe.1 hi)
      have hj := mem_range.1 (mem_coe.1 hj)
      exact hf' i j ((later_eq_iff (hf i j (by omega) (by omega))).1 (Prod.ext_iff.1 hij).1)
  have hu : (upper x h).card = h + 1 := hinj (fun j ↦ j)
    (fun i j hi hj ↦ by rw [abs_lt]; constructor <;> omega) fun i j hij ↦ by exact_mod_cast hij
  have hl : (lower x h).card = h + 1 := hinj (fun j ↦ -((j + 1 : ℕ) : ℤ))
    (fun i j hi hj ↦ by rw [abs_lt]; constructor <;> push_cast <;> omega) fun i j hij ↦ by
      omega
  have hs : (side x h).card ≤ (2 * h + 1) * (d * 2) := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool,
      Int.card_Icc]
    congr 1
    omega
  have h12 : Disjoint (upper x h) (lower x h) := disjoint_left.2 fun e he he' ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    obtain ⟨j, hj, hij⟩ := mem_image.1 he'
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    have h4 := (later_eq_iff (by rw [abs_lt]; constructor <;> push_cast <;> omega)).1
      (Prod.ext_iff.1 hij).1
    omega
  have hnone : ∀ e ∈ upper x h ∪ lower x h, e.2 = none := fun e he ↦ by
    rcases mem_union.1 he with he | he <;> obtain ⟨j, -, rfl⟩ := mem_image.1 he <;> rfl
  have hsome : ∀ e ∈ side x h, e.2 ≠ none := fun e he ↦ by
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    exact Option.some_ne_none _
  have h13 : Disjoint (upper x h) (side x h) := disjoint_left.2 fun e he he' ↦
    hsome e he' (hnone e (mem_union_left _ he))
  have h23 : Disjoint (lower x h) (side x h) := disjoint_left.2 fun e he he' ↦
    hsome e he' (hnone e (mem_union_right _ he))
  have hcut := sum_cut_ge (K := fun e ↦ constOn G (ends e))
    (D := constOn G (far (dist τ) x (2 * 1))) ha h12 h13 h23
  -- the products
  have hy : 0 < β / (q * τ) := by positivity
  have hpow : ∀ F : Finset (Bond d M T), F.card = h + 1 → (∀ e ∈ F, e.2 = none) →
      ∏ e ∈ F, odds q α β τ e / (1 + odds q α β τ e) ≤ q / (q + β) := fun F hF hF' ↦ by
    have h4 : ∀ e ∈ F, odds q α β τ e / (1 + odds q α β τ e) = (1 + β / (q * τ))⁻¹ := fun e he ↦ by
      rw [odds, ite_eq_left (hF' e he)]
      field_simp
      ring
    rw [prod_congr rfl h4, prod_const, hF, inv_pow]
    have h5 := one_add_mul_le_pow (show (-2 : ℝ) ≤ β / (q * τ) by linarith) (h + 1)
    have h6 : (q + β) / q ≤ (1 + β / (q * τ)) ^ (h + 1) := by
      refine le_trans ?_ h5
      push_cast
      have h7 : τ * (β / (q * τ)) ≤ ((h : ℝ) + 1) * (β / (q * τ)) :=
        mul_le_mul_of_nonneg_right hh2 hy.le
      have h8 : τ * (β / (q * τ)) = β / q := by field_simp
      rw [add_div, div_self hq.ne']
      linarith
    calc _ ≤ ((q + β) / q)⁻¹ := inv_anti₀ (by positivity) h6
      _ = _ := inv_div _ _
  have hside : Real.exp (-(6 * d * α)) ≤ ∏ e ∈ side x h, (1 + odds q α β τ e)⁻¹ := by
    have h4 : ∀ e ∈ side x h, Real.exp (-(α / τ)) ≤ (1 + odds q α β τ e)⁻¹ := fun e he ↦ by
      rw [odds, ite_eq_right (hsome e he), Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      linarith [Real.add_one_le_exp (α / τ)]
    refine le_trans ?_ (prod_le_prod₀ (fun e _ ↦ (Real.exp_pos _).le) h4)
    rw [prod_const, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h5 : ((side x h).card : ℝ) ≤ (2 * h + 1) * (d * 2) := by exact_mod_cast hs
    have h6 : (2 * (h : ℝ) + 1) * (d * 2) ≤ 6 * d * τ := by
      have h7 := mul_le_mul_of_nonneg_right (show 2 * (h : ℝ) + 1 ≤ 3 * τ by linarith)
        (show (0 : ℝ) ≤ d * 2 by positivity)
      linarith
    have h7 := mul_le_mul_of_nonneg_right (h5.trans h6) (show 0 ≤ α / τ by positivity)
    have h8 : 6 * d * τ * (α / τ) = 6 * d * α := by field_simp
    linarith
  -- the event
  have hev : eventWeight (fun e ↦ constOn G (ends e)) (odds q α β τ)
      (constOn G (far (dist τ) x (2 * 1)))
        (fun O ↦ ¬upper x h ⊆ O ∧ ¬lower x h ⊆ O ∧ Disjoint (side x h) O) ≤
      eventWeight (fun e ↦ constOn G (ends e)) (odds q α β τ) (constOn G (far (dist τ) x (2 * 1)))
        fun O ↦ True ∧ ¬Reach ends O (far (dist τ) x 1) x :=
    eventWeight_mono ha fun O ⟨h4, h5, h6⟩ ↦ ⟨trivial, not_reach_of_cut h4 h5 h6 fun k hk h7 ↦ by
      have h8 := mem_far.1 h7
      rw [Nat.cast_one] at h8
      exact absurd (dist_later_lt hτ0 x hh1 (by omega) hk) (not_lt.2 h8)⟩
  have hZ := eventWeight_true_pos (K := fun e ↦ constOn G (ends e))
    (D := constOn G (far (dist τ) x (2 * 1))) ha
  have hsplit := eventWeight_split (K := fun e ↦ constOn G (ends e)) (a := odds q α β τ)
    (D := constOn G (far (dist τ) x (2 * 1))) (fun _ ↦ True)
      fun O ↦ Reach ends O (far (dist τ) x 1) x
  have hmean : radiusProb G ends (dist τ) (odds q α β τ) 1 x =
      eventWeight (fun e ↦ constOn G (ends e)) (odds q α β τ) (constOn G (far (dist τ) x (2 * 1)))
        (fun O ↦ True ∧ Reach ends O (far (dist τ) x 1) x) /
      eventWeight (fun e ↦ constOn G (ends e)) (odds q α β τ) (constOn G (far (dist τ) x (2 * 1)))
        fun _ ↦ True := by
    rw [eventWeight_congr (fun O ↦ Iff.of_eq (true_and (Reach ends O (far (dist τ) x 1) x)))]
    exact mean_event _
  rw [hmean, le_sub_comm, div_le_iff₀ hZ]
  have hq1 : 1 - q / (q + β) = β / (q + β) := by field_simp; ring
  have h7 := sub_le_sub_left (hpow _ hu fun e he ↦ hnone e (mem_union_left _ he)) 1
  have h8 := sub_le_sub_left (hpow _ hl fun e he ↦ hnone e (mem_union_right _ he)) 1
  rw [hq1] at h7 h8
  have h9 : 0 < β / (q + β) := by positivity
  have h10 : (β / (q + β)) ^ 2 * Real.exp (-(6 * d * α)) ≤
      (1 - ∏ e ∈ upper x h, odds q α β τ e / (1 + odds q α β τ e)) *
        (1 - ∏ e ∈ lower x h, odds q α β τ e / (1 + odds q α β τ e)) *
          ∏ e ∈ side x h, (1 + odds q α β τ e)⁻¹ := by
    rw [sq]
    exact mul_le_mul (mul_le_mul h7 h8 h9.le (h9.le.trans h7)) hside (Real.exp_pos _).le
      (mul_nonneg (h9.le.trans h7) (h9.le.trans h8))
  have h11 := (mul_le_mul_of_nonneg_right h10 hZ.le).trans (hcut.trans hev)
  linarith

/-! ### Both couplings move -/

/-- **The probability of a connection to the distance `n`** at the couplings `α e^t` in space and
`β e^{-t}` in time. For larger `t` there are more open bonds in both directions. -/
def curveProb (G : Type*) [CommGroup G] [Finite G] (d M T : ℕ) [NeZero M] [NeZero T]
    (q α β τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  radiusProb G ends (dist τ) (odds q (α * Real.exp t) (β * Real.exp (-t)) τ) n
    (0 : Vertex d M T)

/-- The constant `(β₁/(q + β₁))² e^{-6dα₁} / 18`, `α₁ = α e^{t₁}` and `β₁ = β e^{-t₁}`, in the
differential inequality for `t ≤ t₁`. -/
def curveConst (d : ℕ) (q α β t₁ : ℝ) : ℝ :=
  (β * Real.exp (-t₁) / (q + β * Real.exp (-t₁))) ^ 2 *
    Real.exp (-(6 * d * (α * Real.exp t₁))) / 18

theorem curveConst_pos {q α β : ℝ} (hq : 0 < q) (hβ : 0 < β) (t₁ : ℝ) :
    0 < curveConst d q α β t₁ := by
  have := Real.exp_pos (-t₁)
  unfold curveConst
  positivity

/-- The constant decreases with the end of the interval. -/
theorem curveConst_anti {q α β t s : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (h : t ≤ s) :
    curveConst d q α β s ≤ curveConst d q α β t := by
  unfold curveConst
  have h1 : β * Real.exp (-s) ≤ β * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hβ.le
  have hs := mul_pos hβ (Real.exp_pos (-s))
  have ht := mul_pos hβ (Real.exp_pos (-t))
  have h2 : β * Real.exp (-s) / (q + β * Real.exp (-s)) ≤
      β * Real.exp (-t) / (q + β * Real.exp (-t)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hα.le
  gcongr

/-- **The differential inequality, uniformly in the number `τ` of the time steps in a unit of
time.** Let `θ_k(t)` be the probability `curveProb` of a connection to the distance `k`, and `c` the
number `curveConst` for `t₁`. For `t ≤ t₁`, `n ≥ 1`, `τ ≥ 1` and `T ≥ 2 τ + 1`, the derivative
satisfies `θ_n'(t) ≥ c n θ_n(t) / ∑_{k < n} θ_k(t)`. -/
theorem exists_deriv_curveProb_ge {q α β τ t t₁ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hτ : 1 ≤ τ) (hT : 2 * τ + 1 ≤ T) (ht : t ≤ t₁) {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ' : ℝ, HasDerivAt (curveProb G d M T q α β τ n) θ' t ∧ curveConst d q α β t₁ *
      (n / ∑ k ∈ range n, curveProb G d M T q α β τ k t) * curveProb G d M T q α β τ n t ≤ θ' := by
  have hτ0 : 0 < τ := by linarith
  have hαt : ∀ s, 0 < α * Real.exp s := fun s ↦ mul_pos hα (Real.exp_pos s)
  have hβt : ∀ s, 0 < β * Real.exp (-s) := fun s ↦ mul_pos hβ (Real.exp_pos _)
  set a : Bond d M T → ℝ → ℝ := fun e s ↦
    odds q (α * Real.exp s) (β * Real.exp (-s)) τ e with ha
  have hapos : ∀ e s, 0 < a e s := fun e s ↦ odds_pos hq (hαt s) (hβt s) hτ0 e
  -- all odds grow at the rate one
  have hd : ∀ e, HasDerivAt (a e) (a e t) t := fun e ↦ by
    by_cases he : e.2 = none
    · have h1 : a e = fun s ↦ q * τ / β * Real.exp s := funext fun s ↦ by
        simp only [ha, odds, ite_eq_left he, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        field_simp
      rw [h1]
      exact (Real.hasDerivAt_exp t).const_mul _
    · have h1 : a e = fun s ↦ α / τ * Real.exp s := funext fun s ↦ by
        simp only [ha, odds, ite_eq_right he]
        ring
      rw [h1]
      exact (Real.hasDerivAt_exp t).const_mul _
  set θ : ℕ → ℝ := fun n ↦ curveProb G d M T q α β τ n t with hθ
  have hhom : ∀ n x, radiusProb G ends (dist τ) (fun e ↦ a e t) n x = θ n := fun n x ↦
    radiusProb_eq (fun _ _ _ ↦ rfl) τ n x 0
  obtain ⟨θ', h1, h2⟩ := exists_deriv_radiusProb_ge (G := G) (S := ends) (ρ := dist τ) (a := a)
    (a' := fun e ↦ a e t) (c := 1) (fun e ↦ hapos e t) hd zero_le_one
    (fun e ↦ (div_self (hapos e t).ne').ge) (dist_self τ) (dist_comm τ) (dist_triangle hτ0)
    (dist_ends_le hτ) card_ends_le hhom 0 hn
  refine ⟨θ', h1, le_trans ?_ h2⟩
  have hmem := fun k ↦ radiusProb_mem_Icc (G := G) (S := ends) (ρ := dist τ) (fun e ↦ hapos e t) k
    (0 : Vertex d M T)
  have h0 : ∀ k, 0 ≤ θ k := fun k ↦ (hmem k).1
  -- the lower bound of `1 - θ n`
  have h3 : 18 * curveConst d q α β t₁ ≤ 1 - θ n := by
    have h4 := one_sub_radiusProb_one_ge (G := G) hq (hαt t) (hβt t) hτ hT (0 : Vertex d M T)
    have h5 : θ n ≤ θ 1 :=
      radiusProb_antitone (G := G) (S := ends) (ρ := dist τ) (fun e ↦ hapos e t) 0 hn
    have h6 : β * Real.exp (-t₁) / (q + β * Real.exp (-t₁)) ≤
        β * Real.exp (-t) / (q + β * Real.exp (-t)) := by
      have h7 : β * Real.exp (-t₁) ≤ β * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht)) hβ.le
      rw [div_le_div_iff₀ (by linarith [hβt t₁]) (by linarith [hβt t])]
      nlinarith
    have h7 : Real.exp (-(6 * d * (α * Real.exp t₁))) ≤ Real.exp (-(6 * d * (α * Real.exp t))) := by
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) hα.le
    have h8 : 0 ≤ β * Real.exp (-t₁) / (q + β * Real.exp (-t₁)) :=
      div_nonneg (hβt t₁).le (by linarith [hβt t₁])
    have h9 := (mul_le_mul (pow_le_pow_left₀ h8 h6 2) h7 (Real.exp_pos _).le (by positivity)).trans
      h4
    have h10 : 18 * curveConst d q α β t₁ = (β * Real.exp (-t₁) / (q + β * Real.exp (-t₁))) ^ 2 *
        Real.exp (-(6 * d * (α * Real.exp t₁))) := by
      rw [curveConst]
      ring
    rw [h10]
    exact h9.trans (sub_le_sub_left h5 1)
  have h4 : 0 ≤ (n : ℝ) / ∑ k ∈ range n, θ k :=
    div_nonneg (Nat.cast_nonneg n) (sum_nonneg fun k _ ↦ h0 k)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 (h0 n))
  change curveConst d q α β t₁ * (n / ∑ k ∈ range n, θ k) * θ n ≤ _
  linarith

/-- **Long connections above a point where they decay at most with a power**, uniformly in the
number of the time steps. For given `t₀ < t₁`, `C > 0`, `p`, `n₀` and `ε > 0` there is a number `N`
such that for all `τ ≥ 1` and all tori with `T ≥ 2 τ + 1`: if at `t₀` the probability of a
connection to the distance `N` is at least `C / N^p`, then at `t₁` that to the distance `n₀` is at
least `c (t₁ - t₀) - ε`, `c` the number `LGT.SpaceTime.curveConst`. Neither `c` nor `N` depends on
`τ` and the size of the torus. -/
theorem exists_curveProb_ge (d : ℕ) {q α β t₀ t₁ C ε : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (ht : t₀ < t₁) (hC : 0 < C) (p n₀ : ℕ) (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ n₀ ≤ N ∧
      ∀ (M T : ℕ) [NeZero M] [NeZero T] (τ : ℝ), 1 ≤ τ → 2 * τ + 1 ≤ T →
        C / (N : ℝ) ^ p ≤ curveProb G d M T q α β τ N t₀ →
          curveConst d q α β t₁ * (t₁ - t₀) - ε ≤ curveProb G d M T q α β τ n₀ t₁ := by
  obtain ⟨N, hN, hn₀, H⟩ := UniformSharpness.exists_forall_ge ht
    (curveConst_pos (d := d) (α := α) hq hβ t₁) hC p n₀ hε
  refine ⟨N, hN, hn₀, fun M T _ _ τ hτ hT h ↦ ?_⟩
  have hpos : ∀ t e, 0 < odds (d := d) (M := M) (T := T) q (α * Real.exp t)
      (β * Real.exp (-t)) τ e := fun t e ↦
    odds_pos hq (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _)) (by linarith) e
  exact H (curveProb G d M T q α β τ) (fun k _ t _ ↦ (radiusProb_mem_Icc (hpos t) k _).1)
    (fun k _ t _ ↦ (radiusProb_mem_Icc (hpos t) k _).2)
    (fun t _ ↦ radiusProb_zero (hpos t) (fun x ↦ (dist_self τ x).ge) _)
    (fun t _ k k' hk _ ↦ radiusProb_antitone (hpos t) _ hk)
    (fun i hi _ t ht ↦ exists_deriv_curveProb_ge hq hα hβ hτ hT ht.2 hi) h

end LGT.SpaceTime

end
