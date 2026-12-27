/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BadChains
import LGTLean.Net.FreeBox

/-!
# Chains of bad cells in free boxes

A system of cells as in `LGTLean/Net/BadChains.lean`, with a distance `ρ` between cells such that
neighbours have at most the distance one. Being bad is a decreasing condition, so a free boundary
makes bad chains more probable than any other one.

* `LGT.BadChains.FarBad`: the event that a bad chain from the cell `x` reaches the distance `n`.
* `LGT.BadChains.freeBox`: the law with a free boundary around the set `J` of elements. The elements
  outside of `J` are kept, but they do not constrain the group elements, so they are independent of
  `J`; in this way all boxes have one underlying set.
* `LGT.BadChains.freeBox_mono`: in a larger box, increasing functions of the elements of the smaller
  one have larger means.
* `LGT.BadChains.exists_deriv_farBad`: **the differential inequality.** Let `θ n` be the
  probability of `FarBad x n` in the free box with the radius `2 n` around `x`, and let it not
  depend on `x`. If all odds are proportional to `e^s`, then
  `-∂_s θ n ≥ c (n / Σ_{k<n} θ k) θ n (1 - θ n)`, with a constant `c` that depends only on the
  number of the neighbours of a cell and on the number of the blocks with a given element.

The proof is that of `LGT.HomogeneousClusters.exists_deriv_radiusProb_ge`, with bad chains in place
of open connections and free boundaries in place of wired ones.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/DecisionTree.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.BadChains

variable {E X : Type*} [Fintype E] [DecidableEq E]

/-! ### Chains -/

section Chains

variable {Bad : X → Finset E → Prop} {Adj : X → X → Prop} {ρ : X → X → ℕ} {O O' : Finset E}

theorem BadReach.bad {b : Set X} {x : X} (h : BadReach Bad Adj O b x) : Bad x O := by
  cases h with
  | start _ h => exact h
  | step _ _ h => exact h

theorem BadReach.trans {b : Set X} {x y : X} (h1 : BadReach Bad Adj O b x)
    (h2 : BadReach Bad Adj O {x} y) : BadReach Bad Adj O b y := by
  induction h2 with
  | start hx _ => rw [Set.mem_singleton_iff.1 hx]; exact h1
  | step _ ha hB ih => exact .step ih ha hB

theorem BadReach.symm (hsymm : ∀ x y, Adj x y → Adj y x) {x y : X}
    (h : BadReach Bad Adj O {x} y) : BadReach Bad Adj O {y} x := by
  induction h with
  | start hx hB => rw [Set.mem_singleton_iff.1 hx] at hB ⊢; exact .start rfl hB
  | step h ha hB ih => exact (BadReach.step (.start rfl hB) (hsymm _ _ ha) h.bad).trans ih

theorem BadReach.exists_mem {b : Set X} {x : X} (h : BadReach Bad Adj O b x) :
    ∃ y ∈ b, BadReach Bad Adj O {y} x := by
  induction h with
  | start hb hB => exact ⟨_, hb, .start rfl hB⟩
  | step _ ha hB ih =>
    obtain ⟨y, hy, h⟩ := ih
    exact ⟨y, hy, .step h ha hB⟩

theorem BadReach.mono_start {b b' : Set X} (hb : b ⊆ b') {x : X} (h : BadReach Bad Adj O b x) :
    BadReach Bad Adj O b' x := by
  induction h with
  | start hx hB => exact .start (hb hx) hB
  | step _ ha hB ih => exact .step ih ha hB

/-- Bad and not farther than `n` from `x`. -/
def Near (Bad : X → Finset E → Prop) (ρ : X → X → ℕ) (x : X) (n : ℕ) (y : X) (O : Finset E) :
    Prop := ρ x y ≤ n ∧ Bad y O

/-- **A bad chain from `x` reaches the distance `n`.** For `n = 0` this is always true. -/
def FarBad (Bad : X → Finset E → Prop) (Adj : X → X → Prop) (ρ : X → X → ℕ) (x : X) (n : ℕ)
    (O : Finset E) : Prop :=
  n = 0 ∨ ∃ y, ρ x y = n ∧ BadReach (Near Bad ρ x n) Adj O {x} y

variable (hself : ∀ x, ρ x x = 0) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
  (hadj : ∀ x y, Adj x y → ρ x y ≤ 1)
include hself htri hadj

/-- A long bad chain contains one that ends at the distance `n`. -/
theorem farBad_of_chain {x y : X} {n : ℕ} (h : BadReach Bad Adj O {x} y) (hy : n ≤ ρ x y) :
    FarBad Bad Adj ρ x n O := by
  have key : ∀ y, BadReach Bad Adj O {x} y → FarBad Bad Adj ρ x n O ∨
      BadReach (Near Bad ρ x n) Adj O {x} y ∧ ρ x y < n := fun y h ↦ by
    induction h with
    | @start z hz hB =>
      obtain rfl := Set.mem_singleton_iff.1 hz
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact .inl (.inl rfl)
      · exact .inr ⟨.start rfl ⟨by rw [hself]; exact hn.le, hB⟩, by rwa [hself]⟩
    | @step y z _ ha hB ih =>
      refine ih.elim .inl fun ⟨h1, h2⟩ ↦ ?_
      have h3 := htri x y z
      have h4 := hadj y z ha
      have h5 : BadReach (Near Bad ρ x n) Adj O {x} z := .step h1 ha ⟨by omega, hB⟩
      rcases Nat.lt_or_ge (ρ x z) n with h6 | h6
      · exact .inr ⟨h5, h6⟩
      · exact .inl (.inr ⟨z, by omega, h5⟩)
  exact (key y h).resolve_right fun h1 ↦ absurd h1.2 (not_lt.2 hy)

theorem farBad_anti {x : X} {k n : ℕ} (hkn : k ≤ n) (h : FarBad Bad Adj ρ x n O) :
    FarBad Bad Adj ρ x k O := by
  rcases h with rfl | ⟨y, hy, h⟩
  · exact .inl (Nat.le_zero.1 hkn)
  · exact farBad_of_chain hself htri hadj (h.mono fun _ h ↦ h.2) (hkn.trans hy.ge)

/-- A chain to the distance `n` passes every smaller distance `k ≥ 1`, so the event is a function of
the cells that are joined to the sphere with the radius `k`. -/
theorem farBad_iff_of_sphere (hsymm : ∀ x y, Adj x y → Adj y x) {x : X} {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (h : ∀ y, BadReach (Near Bad ρ x n) Adj O {y | ρ x y = k} y ↔
      BadReach (Near Bad ρ x n) Adj O' {y | ρ x y = k} y) :
    FarBad Bad Adj ρ x n O ↔ FarBad Bad Adj ρ x n O' := by
  have key : ∀ O O' : Finset E, (∀ y, BadReach (Near Bad ρ x n) Adj O {y | ρ x y = k} y ↔
      BadReach (Near Bad ρ x n) Adj O' {y | ρ x y = k} y) → FarBad Bad Adj ρ x n O →
        FarBad Bad Adj ρ x n O' := fun O O' h hO ↦ by
    rcases hO with rfl | ⟨y, hy, h1⟩
    · omega
    obtain ⟨z, hz, h2⟩ : ∃ z, ρ x z = k ∧ BadReach (Near Bad ρ x n) Adj O {x} z := by
      have h3 := farBad_of_chain (Bad := Near Bad ρ x n) hself htri hadj h1 (hkn.trans hy.ge)
      rcases h3 with h3 | ⟨z, hz, h3⟩
      · omega
      · exact ⟨z, hz, h3.mono fun _ h ↦ h.2⟩
    -- every cell of the chain is joined to the sphere
    have h3 : BadReach (Near Bad ρ x n) Adj O {y | ρ x y = k} x :=
      (h2.symm hsymm).mono_start (Set.singleton_subset_iff.2 hz)
    refine .inr ⟨y, hy, ?_⟩
    clear hy
    induction h1 with
    | start hx hB => exact .start hx ((h _).1 (Set.mem_singleton_iff.1 hx ▸ h3)).bad
    | step h4 ha hB ih =>
      exact .step ih ha ((h _).1 (h3.trans (.step h4 ha hB))).bad
  exact ⟨key O O' h, key O' O fun y ↦ (h y).symm⟩

end Chains

/-! ### Free boxes -/

section Box

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢]

/-- The subgroups for a free boundary around `J`: elements outside of `J` do not constrain. -/
def boxSub (K : E → Subgroup 𝒢) (J : Finset E) (e : E) : Subgroup 𝒢 := if e ∈ J then K e else ⊤

/-- **The mean with a free boundary around `J`.** -/
def freeBox (K : E → Subgroup 𝒢) (D : Subgroup 𝒢) (a : E → ℝ) (J : Finset E)
    (f : Finset E → ℝ) : ℝ := mean (weight (boxSub K J) a D) f

variable {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

/-- The two forms of the free box agree. -/
theorem freeBox_eq (ha : ∀ e, 0 < a e) {J : Finset E} {f : Finset E → ℝ} (hf : Monotone f)
    (hJ : ∀ O, f O = f (O ∩ J)) : freeBox K D a J f = boxMean K D a J f := by
  have h1 : boxMean (boxSub K J) D a J f = boxMean K D a J f := by
    have h2 : (fun e : J ↦ boxSub K J e) = fun e : J ↦ K e :=
      funext fun e ↦ ite_eq_left e.property
    rw [boxMean, boxMean, h2]
  rw [← h1]
  exact le_antisymm (mean_le_boxMean ha le_rfl
    (fun e he ↦ by rw [boxSub, ite_eq_right he]; exact le_top) hf hJ) (boxMean_le_mean ha hf hJ)

/-- **A larger free box** has larger means of increasing functions. -/
theorem freeBox_mono (ha : ∀ e, 0 < a e) {J J' : Finset E} (hJJ : J ⊆ J') {f : Finset E → ℝ}
    (hf : Monotone f) (hJ : ∀ O, f O = f (O ∩ J)) : freeBox K D a J f ≤ freeBox K D a J' f := by
  rw [freeBox_eq ha hf hJ]
  have h1 : boxMean (boxSub K J') D a J f = boxMean K D a J f := by
    have h2 : (fun e : J ↦ boxSub K J' e) = fun e : J ↦ K e :=
      funext fun e ↦ ite_eq_left (hJJ e.property)
    rw [boxMean, boxMean, h2]
  rw [← h1]
  exact boxMean_le_mean ha hf hJ

/-- **The whole system** has larger means of increasing functions than a free box. -/
theorem freeBox_le_mean (ha : ∀ e, 0 < a e) {J : Finset E} {f : Finset E → ℝ}
    (hf : Monotone f) (hJ : ∀ O, f O = f (O ∩ J)) : freeBox K D a J f ≤ mean (weight K a D) f := by
  rw [freeBox_eq ha hf hJ]
  exact boxMean_le_mean ha hf hJ

end Box

/-! ### The differential inequality -/

section Inequality

variable [Fintype X] {Bl : X → Finset E} {Bad : X → Finset E → Prop} {Adj : X → X → Prop}
  {ρ : X → X → ℕ} {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}

/-- The elements in the blocks of the cells that are not farther than `m` from `x`. -/
def ball (Bl : X → Finset E) (ρ : X → X → ℕ) (x : X) (m : ℕ) : Finset E :=
  (univ.filter fun y ↦ ρ x y ≤ m).biUnion Bl

theorem block_subset_ball {x y : X} {m : ℕ} (h : ρ x y ≤ m) : Bl y ⊆ ball Bl ρ x m :=
  subset_biUnion_of_mem Bl (mem_filter.2 ⟨mem_univ y, h⟩)

open scoped Classical in
/-- **The probability of a bad chain from `x` to the distance `n`**, in the free box with the radius
`2 n`. -/
def farProb (Bl : X → Finset E) (Bad : X → Finset E → Prop) (Adj : X → X → Prop) (ρ : X → X → ℕ)
    (K : E → Subgroup 𝒢) (D : Subgroup 𝒢) (a : E → ℝ) (n : ℕ) (x : X) : ℝ :=
  freeBox K D a (ball Bl ρ x (2 * n)) fun O ↦ if FarBad Bad Adj ρ x n O then 1 else 0

variable (hBad : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x))
  (hdec : ∀ x O O', O ⊆ O' → Bad x O' → Bad x O)

include hBad in
/-- The event depends on the box with the radius `n`. -/
theorem farBad_iff_inter {x : X} {n m : ℕ} (hnm : n ≤ m) (O : Finset E) :
    FarBad Bad Adj ρ x n O ↔ FarBad Bad Adj ρ x n (O ∩ ball Bl ρ x m) := by
  have h1 : ∀ y, Near Bad ρ x n y O ↔ Near Bad ρ x n y (O ∩ ball Bl ρ x m) := fun y ↦
    and_congr_right fun h ↦ by
      have h2 : O ∩ ball Bl ρ x m ∩ Bl y = O ∩ Bl y := by
        rw [inter_assoc, inter_eq_right.2 (block_subset_ball (h.trans hnm))]
      have h3 := hBad y (O ∩ ball Bl ρ x m)
      rw [h2] at h3
      exact (hBad y O).trans h3.symm
  exact or_congr_right (exists_congr fun y ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.mono fun z hz ↦ (h1 z).1 hz, fun h ↦ h.mono fun z hz ↦ (h1 z).2 hz⟩)

include hdec in
theorem FarBad.anti {x : X} {n : ℕ} {O O' : Finset E} (hO : O ⊆ O')
    (h : FarBad Bad Adj ρ x n O') : FarBad Bad Adj ρ x n O :=
  h.imp_right fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.mono fun z hz ↦ ⟨hz.1, hdec z O O' hO hz.2⟩⟩

open scoped Classical in
include hdec in
theorem monotone_not_farBad (x : X) (n : ℕ) :
    Monotone fun O : Finset E ↦ if ¬ FarBad Bad Adj ρ x n O then (1 : ℝ) else 0 := fun O O' h ↦ by
  beta_reduce
  by_cases h1 : FarBad Bad Adj ρ x n O
  · rw [ite_eq_right (not_not.2 h1)]
    split_ifs <;> norm_num
  · rw [ite_eq_left h1, ite_eq_left fun h2 : FarBad Bad Adj ρ x n O' ↦ h1 (h2.anti hdec h)]

open scoped Classical in
theorem mean_not {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) (N : Finset E → Prop) :
    mean μ (fun O ↦ if ¬ N O then 1 else 0) = 1 - mean μ fun O ↦ if N O then 1 else 0 := by
  have h1 : (fun O ↦ if ¬ N O then (1 : ℝ) else 0) = fun O ↦ -1 * (if N O then 1 else 0) + 1 :=
    funext fun O ↦ by by_cases h : N O <;> simp [h]
  rw [h1, mean_add_const hμ, mean_const_mul]
  ring

open scoped Classical in
/-- The union bound. -/
theorem mean_exists_le {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) {ι : Type*} (I : Finset ι)
    (P : ι → Finset E → Prop) {Q : Finset E → Prop} (hQ : ∀ O, Q O → ∃ i ∈ I, P i O) :
    mean μ (fun O ↦ if Q O then 1 else 0) ≤ ∑ i ∈ I, mean μ fun O ↦ if P i O then 1 else 0 := by
  rw [← mean_sum]
  refine mean_mono hμ fun O ↦ ?_
  have h0 : ∀ i ∈ I, (0 : ℝ) ≤ if P i O then 1 else 0 := fun i _ ↦ by split_ifs <;> norm_num
  by_cases h : Q O
  · obtain ⟨i, hi, h1⟩ := hQ O h
    have h2 := single_le_sum (f := fun i ↦ if P i O then (1 : ℝ) else 0) h0 hi
    simpa only [h, h1, ite_true] using h2
  · rw [ite_eq_right h]
    exact sum_nonneg h0

open scoped Classical in
include hBad hdec in
/-- **Smaller boxes have more bad chains.** -/
theorem freeBox_farBad_le {a : E → ℝ} (ha : ∀ e, 0 < a e) {x : X} {n : ℕ} {J : Finset E}
    (hJ : ball Bl ρ x (2 * n) ⊆ J) :
    freeBox K D a J (fun O ↦ if FarBad Bad Adj ρ x n O then 1 else 0) ≤
      farProb Bl Bad Adj ρ K D a n x := by
  have h1 := freeBox_mono (K := K) (D := D) ha hJ
    (monotone_not_farBad (Adj := Adj) (ρ := ρ) hdec x n)
      fun O ↦ by simp only [← farBad_iff_inter hBad (show n ≤ 2 * n by omega) O]
  rw [freeBox, freeBox, mean_not (weight_pos ha), mean_not (weight_pos ha)] at h1
  rw [farProb, freeBox, freeBox]
  linarith

variable (hself : ∀ x, ρ x x = 0) (hρsymm : ∀ x y, ρ x y = ρ y x)
  (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hadj : ∀ x y, Adj x y → ρ x y ≤ 1)
  (hsymm : ∀ x y, Adj x y → Adj y x)
include hBad hdec hself hρsymm htri hadj hsymm

open scoped Classical in
/-- **A cell and a sphere.** A bad chain from the sphere with the radius `k` around `x₀` to `y`. -/
theorem mean_sphere_le {a : E → ℝ} (ha : ∀ e, 0 < a e) {x₀ y : X} {n k j : ℕ}
    (hj : j ≤ (k - ρ x₀ y) + (ρ x₀ y - k)) (hjn : 2 * j + ρ x₀ y ≤ 2 * n) :
    freeBox K D a (ball Bl ρ x₀ (2 * n)) (fun O ↦
      if BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y then 1 else 0) ≤
        farProb Bl Bad Adj ρ K D a j y := by
  refine le_trans (mean_mono (weight_pos ha) fun O ↦ ?_) (freeBox_farBad_le hBad hdec ha
    (biUnion_subset_biUnion_of_subset_left Bl fun z hz ↦ ?_))
  · split_ifs with h1 h2
    · exact le_rfl
    · refine (h2 ?_).elim
      obtain ⟨z, hz, h3⟩ := h1.exists_mem
      have hz : ρ x₀ z = k := hz
      refine farBad_of_chain hself htri hadj ((h3.symm hsymm).mono fun _ h ↦ h.2) ?_
      have h4 := htri x₀ y z
      have h5 := htri x₀ z y
      rw [hρsymm z y] at h5
      omega
    · exact zero_le_one
    · exact le_rfl
  · have h1 := (mem_filter.1 hz).2
    have h2 := htri x₀ y z
    exact mem_filter.2 ⟨mem_univ z, by omega⟩

/-- The element is in the block of a cell that is touched from the sphere with the radius `k`. -/
def InTouched (Bl : X → Finset E) (Bad : X → Finset E → Prop) (Adj : X → X → Prop)
    (ρ : X → X → ℕ) (x₀ : X) (n k : ℕ) (e : E) (O : Finset E) : Prop :=
  ∃ x, e ∈ Bl x ∧ Touched (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} x

section Revealment

variable {w : E → ℝ} (hw : ∀ e, 0 < w e) {t : ℝ} {θ : ℕ → ℝ}
  (hθ : ∀ n x, farProb Bl Bad Adj ρ K D (expOdds w t) n x = θ n) (hθ0 : ∀ n, 0 ≤ θ n)
  (hθanti : Antitone θ) (x₀ : X) {n : ℕ} (hn : 1 ≤ n)
include hw hθ hθ0 hθanti hn

open scoped Classical in
/-- The sum over the spheres, for one cell. -/
theorem sum_cell_le (y : X) : ∑ k ∈ Icc 1 n, freeBox K D (expOdds w t) (ball Bl ρ x₀ (2 * n))
    (fun O ↦ if BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y then 1 else 0) ≤
      9 * ∑ k ∈ range n, θ k := by
  have ha := expOdds_pos hw t
  rcases Nat.lt_or_ge n (ρ x₀ y) with h1 | h1
  · refine (sum_nonpos fun k _ ↦ le_of_eq ?_).trans
      (mul_nonneg (by norm_num) (sum_nonneg fun k _ ↦ hθ0 k))
    have h2 : (fun O : Finset E ↦ if BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y
        then (1 : ℝ) else 0) = fun _ ↦ 0 :=
      funext fun O ↦ ite_eq_right fun h ↦ absurd h.bad.1 (not_le.2 h1)
    rw [h2, freeBox, mean]
    simp
  refine (sum_le_sum fun k _ ↦ ?_).trans (HomogeneousClusters.sum_shells_le hθ0 hθanti hn h1)
  rw [← hθ _ y]
  refine mean_sphere_le hBad hdec hself hρsymm htri hadj hsymm ha ?_ ?_
  · exact (min_le_left _ _).trans (by omega)
  · have : min ((k - ρ x₀ y - 1) + (ρ x₀ y - k - 1)) ((n - 1) / 2) ≤ (n - 1) / 2 :=
      min_le_right _ _
    omega

open scoped Classical in
/-- The sum over the spheres, for one touched cell. -/
theorem sum_touched_le {κ : ℕ} (hκ : ∀ x, #(univ.filter fun y ↦ Adj y x) ≤ κ)
    (hΘ : 1 ≤ ∑ k ∈ range n, θ k) (x : X) :
    ∑ k ∈ Icc 1 n, freeBox K D (expOdds w t) (ball Bl ρ x₀ (2 * n))
      (fun O ↦ if Touched (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} x then 1 else 0) ≤
        (1 + 9 * κ) * ∑ k ∈ range n, θ k := by
  have hμ := weight_pos (K := boxSub K (ball Bl ρ x₀ (2 * n))) (D := D) (expOdds_pos hw t)
  -- the cell itself, or a neighbour
  have h1 : ∀ k ∈ Icc 1 n, freeBox K D (expOdds w t) (ball Bl ρ x₀ (2 * n)) (fun O ↦
      if Touched (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} x then 1 else 0) ≤
        (if ρ x₀ x = k then 1 else 0) + ∑ y ∈ univ.filter (fun y ↦ Adj y x),
          freeBox K D (expOdds w t) (ball Bl ρ x₀ (2 * n)) (fun O ↦
            if BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y then 1 else 0) :=
    fun k _ ↦ by
      by_cases hk : ρ x₀ x = k
      · rw [ite_eq_left hk]
        have h2 := (mean_mem_Icc hμ (f := fun O ↦
          if Touched (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} x then 1 else 0)
            (fun O ↦ by split_ifs <;> norm_num) fun O ↦ by split_ifs <;> norm_num).2
        have h3 : 0 ≤ ∑ y ∈ univ.filter (fun y ↦ Adj y x),
          freeBox K D (expOdds w t) (ball Bl ρ x₀ (2 * n)) (fun O ↦
            if BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y then 1 else 0) :=
          sum_nonneg fun y _ ↦ (mean_mem_Icc hμ (fun O ↦ by split_ifs <;> norm_num)
            fun O ↦ by split_ifs <;> norm_num).1
        rw [freeBox]
        linarith
      · rw [ite_eq_right hk, zero_add]
        refine mean_exists_le hμ _ (fun y O ↦
          BadReach (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} y) fun O h ↦ ?_
        rcases h with h | ⟨y, h, ha⟩
        · exact absurd h hk
        · exact ⟨y, mem_filter.2 ⟨mem_univ y, ha⟩, h⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_comm]
  have h2 : ∑ k ∈ Icc 1 n, (if ρ x₀ x = k then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq]
    split_ifs <;> norm_num
  have h3 := sum_le_sum fun y (_ : y ∈ univ.filter fun y ↦ Adj y x) ↦
    sum_cell_le hBad hdec hself hρsymm htri hadj hsymm hw hθ hθ0 hθanti x₀ hn y
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 : (#(univ.filter fun y ↦ Adj y x) : ℝ) ≤ κ := Nat.cast_le.2 (hκ x)
  have h5 := mul_le_mul_of_nonneg_right h4
    (by linarith : 0 ≤ 9 * ∑ k ∈ range n, θ k)
  linarith

open scoped Classical in
/-- The sum over the spheres, for one element. -/
theorem sum_revealment_le {κ κ' : ℕ} (hκ : ∀ x, #(univ.filter fun y ↦ Adj y x) ≤ κ)
    (hκ' : ∀ e, #(univ.filter fun x ↦ e ∈ Bl x) ≤ κ') (hΘ : 1 ≤ ∑ k ∈ range n, θ k) (e : E) :
    ∑ k ∈ Icc 1 n, mean (weight (boxSub K (ball Bl ρ x₀ (2 * n))) (expOdds w t) D)
      (fun O ↦ if InTouched Bl Bad Adj ρ x₀ n k e O then 1 else 0) ≤
        (κ' + 1) * ((1 + 9 * κ) * ∑ k ∈ range n, θ k) := by
  have hμ := weight_pos (K := boxSub K (ball Bl ρ x₀ (2 * n))) (D := D) (expOdds_pos hw t)
  refine (sum_le_sum fun k _ ↦ mean_exists_le hμ (univ.filter fun x ↦ e ∈ Bl x)
    (fun x O ↦ Touched (Near Bad ρ x₀ n) Adj O {z | ρ x₀ z = k} x)
      fun O ⟨x, hx, h⟩ ↦ ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩, h⟩).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun x _ ↦ sum_touched_le hBad hdec hself hρsymm htri hadj hsymm hw hθ hθ0
    hθanti x₀ hn hκ hΘ x).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 : (#(univ.filter fun x ↦ e ∈ Bl x) : ℝ) ≤ κ' := Nat.cast_le.2 (hκ' e)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Revealment

theorem farProb_mem_Icc {a : E → ℝ} (ha : ∀ e, 0 < a e) (n : ℕ) (x : X) :
    farProb Bl Bad Adj ρ K D a n x ∈ Set.Icc (0 : ℝ) 1 :=
  mean_mem_Icc (weight_pos ha) (fun O ↦ by split_ifs <;> norm_num)
    fun O ↦ by split_ifs <;> norm_num

theorem farProb_zero {a : E → ℝ} (ha : ∀ e, 0 < a e) (x : X) :
    farProb Bl Bad Adj ρ K D a 0 x = 1 := by
  classical
  have h1 : (fun O : Finset E ↦ if FarBad Bad Adj ρ x 0 O then (1 : ℝ) else 0) = fun _ ↦ 1 :=
    funext fun O ↦ ite_eq_left (.inl rfl)
  rw [farProb, freeBox, h1, mean]
  simp only [one_mul]
  exact div_self (sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty).ne'

/-- The probability decreases with the distance. -/
theorem farProb_antitone {a : E → ℝ} (ha : ∀ e, 0 < a e) (x : X) :
    Antitone fun n ↦ farProb Bl Bad Adj ρ K D a n x := fun k n h ↦ by
  classical
  refine le_trans (mean_mono (weight_pos ha) fun O ↦ ?_) (freeBox_farBad_le hBad hdec ha
    (biUnion_subset_biUnion_of_subset_left Bl fun z hz ↦
      mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.trans (by omega)⟩))
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (farBad_anti hself htri hadj h h1)).elim, zero_le_one, le_rfl]

open scoped Classical in
/-- **The differential inequality for bad chains in free boxes.** `κ` bounds the number of the
neighbours of a cell, and `κ'` that of the blocks with a given element. -/
theorem exists_deriv_farBad {w : E → ℝ} (hw : ∀ e, 0 < w e) {κ κ' : ℕ}
    (hκ : ∀ x, #(univ.filter fun y ↦ Adj y x) ≤ κ) (hκ' : ∀ e, #(univ.filter fun x ↦ e ∈ Bl x) ≤ κ')
    {t : ℝ} {θ : ℕ → ℝ} (hθ : ∀ n x, farProb Bl Bad Adj ρ K D (expOdds w t) n x = θ n) (x₀ : X)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ' : ℝ, HasDerivAt (fun t ↦ farProb Bl Bad Adj ρ K D (expOdds w t) n x₀) θ' t ∧
      θ' ≤ -(n / ((κ' + 1) * ((1 + 9 * κ) * ∑ k ∈ range n, θ k)) * (θ n * (1 - θ n))) := by
  have ha := expOdds_pos hw t
  have hθ0 : ∀ n, 0 ≤ θ n := fun n ↦ hθ n x₀ ▸
    (farProb_mem_Icc hBad hdec hself hρsymm htri hadj hsymm ha n x₀).1
  have hθ1 : θ 0 = 1 := by
    rw [← hθ 0 x₀, farProb_zero hBad hdec hself hρsymm htri hadj hsymm ha]
  have hθanti : Antitone θ := fun k n h ↦ by
    rw [← hθ n x₀, ← hθ k x₀]
    exact farProb_antitone hBad hdec hself hρsymm htri hadj hsymm ha x₀ h
  have hΘ1 : 1 ≤ ∑ k ∈ range n, θ k := by
    rw [← hθ1]
    exact single_le_sum (f := θ) (fun k _ ↦ hθ0 k) (mem_range.2 hn)
  have hM0 : (0 : ℝ) < (κ' + 1) * ((1 + 9 * κ) * ∑ k ∈ range n, θ k) := by positivity
  have hrev := sum_revealment_le (D := D) hBad hdec hself hρsymm htri hadj hsymm hw hθ hθ0 hθanti
    x₀ hn hκ hκ' hΘ1
  have hnear : ∀ y O, Near Bad ρ x₀ n y O ↔ Near Bad ρ x₀ n y (O ∩ Bl y) := fun y O ↦
    and_congr_right fun _ ↦ hBad y O
  obtain ⟨θ', h1, h2⟩ := exists_deriv_mean_ge (K := boxSub K (ball Bl ρ x₀ (2 * n))) (D := D)
    hnear hw (N := fun O ↦ ¬ FarBad Bad Adj ρ x₀ n O)
      (fun O O' hO h (h' : FarBad Bad Adj ρ x₀ n O') ↦ h (h'.anti hdec hO)) (Icc 1 n)
        (fun k ↦ {z | ρ x₀ z = k}) hM0 (fun k hk O O' h ↦ not_congr
          (farBad_iff_of_sphere hself htri hadj hsymm (mem_Icc.1 hk).1 (mem_Icc.1 hk).2 h)) hrev
  have h3 : ∀ t, mean (weight (boxSub K (ball Bl ρ x₀ (2 * n))) (expOdds w t) D)
      (fun O ↦ @ite ℝ (¬ FarBad Bad Adj ρ x₀ n O) (Classical.propDecidable _) 1 0) =
        1 - farProb Bl Bad Adj ρ K D (expOdds w t) n x₀ := fun t ↦ by
    rw [farProb, freeBox, ← mean_not (weight_pos (expOdds_pos hw t))]
    refine congrArg _ (funext fun O ↦ ?_)
    split_ifs <;> rfl
  simp only [h3] at h1 h2
  rw [hθ n x₀, Nat.card_Icc, Nat.add_sub_cancel] at h2
  refine ⟨-θ', ?_, neg_le_neg (le_trans (le_of_eq ?_) h2)⟩
  · have h4 := h1.const_sub 1
    simpa only [sub_sub_cancel] using h4
  · ring

end Inequality

end LGT.BadChains

end
