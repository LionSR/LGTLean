/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LiebRobinson
import LGTLean.Net.LocalNet
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential

/-!
# Propagation in a net of local algebras

Let `𝔄` be a net of local algebras in a C*-algebra (`ManyBody.LocalNet`) over a set `V`, finite for
the bound of this file, and let `H = Σ_v D_v + Σ_k h_k`, with `D_v` localized at `v` and `h_k`
localized in the region `S(k)`. Two terms are neighbours if their supports meet. For `A` localized
in `S(j)` and `B` localized in `Y`, the Lieb–Robinson bound of `LGTLean/Net/LiebRobinson.lean` reads

`‖[A, e^{itH} B e^{-itH}]‖ ≤ 2 ‖A‖ ‖B‖ (2 v |t|)^r / r!`, `v ≥ Σ_{k ~ j} ‖h_k‖`,

`r` the number of steps from `Y` to `S(j)` through overlapping supports
(`ManyBody.LocalNet.Interaction.norm_lie_conjEvolution_le`). The norms of the on-site terms `D_v` do
not enter.

The number of terms at distance `r` is at most `N₀ b^r` if each term has at most `b` neighbours
and `N₀` terms touch `Y`. Sums over all terms of quantities that decay with the distance are
therefore bounded independently of the number of sites (`ManyBody.sum_pow_div_factorial_depth_le`,
`ManyBody.sum_sqrt_pow_div_factorial_depth_le`).

The steps through overlapping supports are defined for infinitely many terms, as long as every site
belongs to finitely many supports (`ManyBody.IsLocallyFinite`). For an interaction on an infinite
lattice, `Φ.hamiltonianOn F` is the Hamiltonian of a finite set `F` of terms, and
`ManyBody.LocalNet.Interaction.IsUniform` collects the bounds that do not depend on `F`; the
dynamics in the limit is the subject of `LGTLean/Reduction/InfiniteVolume.lean`.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.IsLocallyFinite` — every site belongs to finitely many supports.
* `ManyBody.near` — the terms whose supports meet the support of a given term.
* `ManyBody.reach` — the terms reached from a region in a given number of steps.
* `ManyBody.ball` — the terms reached from a region in fewer than a given number of steps.
* `ManyBody.depth` — the number of steps from a region to a term, cut off at `R`.
* `ManyBody.LocalNet.Interaction.hamiltonianOn` — the Hamiltonian of a finite set of terms.
* `ManyBody.LocalNet.Interaction.IsUniform` — a uniformly bounded interaction of finite range.

## Main results

* `ManyBody.LocalNet.commute_conjEvolution` — on-site terms do not spread an operator.
* `ManyBody.LocalNet.Interaction.norm_lie_conjEvolution_le` — **the Lieb–Robinson bound in a net**.
* `ManyBody.card_reach_le` — the growth of the number of terms.
* `ManyBody.exists_le_of_mem_ball` — the distance of the terms reached in a number of steps.
-/

open Finset

noncomputable section

namespace ManyBody

/-! ### Steps through overlapping supports -/

section Depth

variable {V K : Type*} (S : K → Finset V) (Y : Finset V)

/-- **Every site belongs to finitely many of the supports.** There may be infinitely many supports,
as for the interactions of an infinite lattice. -/
class IsLocallyFinite : Prop where
  /-- the supports that contain a given site -/
  finite_setOf_mem : ∀ v, {k | v ∈ S k}.Finite

instance [Finite K] : IsLocallyFinite S :=
  ⟨fun _ ↦ Set.toFinite _⟩

variable [IsLocallyFinite S]

/-- Finitely many supports meet a finite region. -/
theorem finite_setOf_not_disjoint : {k | ¬Disjoint (S k) Y}.Finite := by
  refine (Y.finite_toSet.biUnion fun v _ ↦ IsLocallyFinite.finite_setOf_mem (S := S) v).subset
    fun k hk ↦ ?_
  obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 hk
  exact Set.mem_biUnion (mem_coe.2 h2) h1

/-- The terms whose supports meet the support of the term `j`. -/
def near (j : K) : Finset K :=
  (finite_setOf_not_disjoint S (S j)).toFinset

variable [DecidableEq K]

/-- The terms reached from the region `Y` in `r` steps through overlapping supports. -/
def reach : ℕ → Finset K
  | 0 => (finite_setOf_not_disjoint S Y).toFinset
  | r + 1 => (reach r).biUnion (near S)

/-- The terms reached from the region `Y` in fewer than `R` steps. -/
def ball (R : ℕ) : Finset K :=
  (range R).biUnion (reach S Y)

variable {S Y}

omit [DecidableEq K] in
theorem mem_near {j k : K} : k ∈ near S j ↔ ¬Disjoint (S j) (S k) := by
  simp [near, disjoint_comm]

omit [DecidableEq K] in
theorem mem_near_comm {j k : K} : k ∈ near S j ↔ j ∈ near S k := by
  rw [mem_near, mem_near, disjoint_comm]

theorem mem_reach_zero {k : K} : k ∈ reach S Y 0 ↔ ¬Disjoint (S k) Y := by
  simp [reach]

theorem mem_reach_succ {r : ℕ} {k : K} : k ∈ reach S Y (r + 1) ↔ ∃ j ∈ reach S Y r, k ∈ near S j :=
  mem_biUnion

theorem mem_ball {R : ℕ} {k : K} : k ∈ ball S Y R ↔ ∃ r, r < R ∧ k ∈ reach S Y r := by
  simp [ball]

/-- **The distance of the terms reached in `r` steps.** Let `δ` satisfy the triangle inequality, and
let any two sites of the same support have distance at most `c`. Every site of a term reached from
`Y` in fewer than `r` steps has distance at most `c r` from a site of `Y`. -/
theorem exists_le_of_mem_ball {δ : V → V → ℕ} (hδ : ∀ u v w, δ u w ≤ δ u v + δ v w) {c : ℕ}
    (hS : ∀ k, ∀ v ∈ S k, ∀ w ∈ S k, δ v w ≤ c) {r : ℕ} {k : K} (hk : k ∈ ball S Y r) {v : V}
    (hv : v ∈ S k) : ∃ y ∈ Y, δ v y ≤ c * r := by
  have h : ∀ r, ∀ k ∈ reach S Y r, ∀ v ∈ S k, ∃ y ∈ Y, δ v y ≤ c * (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro k hk v hv
      obtain ⟨y, hy, hyY⟩ := not_disjoint_iff.1 (mem_reach_zero.1 hk)
      exact ⟨y, hyY, by simpa using hS k v hv y hy⟩
    | succ r ih =>
      intro k hk v hv
      obtain ⟨j, hj, hkj⟩ := mem_reach_succ.1 hk
      obtain ⟨w, hw, hwk⟩ := not_disjoint_iff.1 (mem_near.1 hkj)
      obtain ⟨y, hyY, hy⟩ := ih j hj w hw
      refine ⟨y, hyY, (hδ v w y).trans ((add_le_add (hS k v hv w hwk) hy).trans (le_of_eq ?_))⟩
      ring
  obtain ⟨r', hr', hk'⟩ := mem_ball.1 hk
  obtain ⟨y, hy, hle⟩ := h r' k hk' v hv
  exact ⟨y, hy, hle.trans (Nat.mul_le_mul_left c hr')⟩

/-- **The number of terms reached in `r` steps** is at most `N₀ b^r`. -/
theorem card_reach_le {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) (r : ℕ) :
    (reach S Y r).card ≤ (reach S Y 0).card * b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc (reach S Y (r + 1)).card ≤ (reach S Y r).card * b := card_biUnion_le_card_mul _ _ _
          fun j _ ↦ hb j
      _ ≤ (reach S Y 0).card * b ^ r * b := Nat.mul_le_mul_right b ih
      _ = _ := by ring

/-- If every site belongs to at most `n` supports, at most `n |Y|` supports meet `Y`. -/
theorem card_reach_zero_le_of_ncard {n : ℕ} (hn : ∀ v, {k | v ∈ S k}.ncard ≤ n) (Y : Finset V) :
    (reach S Y 0).card ≤ Y.card * n := by
  have hf : ∀ v, {k | v ∈ S k}.Finite := IsLocallyFinite.finite_setOf_mem
  refine (card_le_card fun k hk ↦ ?_).trans (card_biUnion_le_card_mul Y
    (fun v ↦ (hf v).toFinset) n fun v _ ↦ by rw [← Set.ncard_eq_toFinset_card _ (hf v)]; exact hn v)
  obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 (mem_reach_zero.1 hk)
  exact mem_biUnion.2 ⟨v, h2, (hf v).mem_toFinset.2 h1⟩

omit [DecidableEq K] in
/-- If every site belongs to at most `n` supports, and the supports have at most `q` sites, a
support meets at most `q n` supports. -/
theorem card_near_le_of_ncard {n q : ℕ} (hn : ∀ v, {k | v ∈ S k}.ncard ≤ n)
    (hq : ∀ k, (S k).card ≤ q) (k : K) : (near S k).card ≤ q * n := by
  classical
  exact (card_reach_zero_le_of_ncard hn (S k)).trans (Nat.mul_le_mul_right n (hq k))

open Classical in
variable (S Y) in
/-- The number of steps from the region `Y` to the term `k`, cut off at `R`. -/
def depth (R : ℕ) (k : K) : ℕ :=
  if h : ∃ r, r < R ∧ k ∈ reach S Y r then Nat.find h else R

theorem depth_le (R : ℕ) (k : K) : depth S Y R k ≤ R := by
  classical
  rw [depth]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

theorem depth_le_of_mem {R r : ℕ} {k : K} (h : k ∈ reach S Y r) : depth S Y R k ≤ r := by
  classical
  by_cases hr : r < R
  · have h1 : ∃ r, r < R ∧ k ∈ reach S Y r := ⟨r, hr, h⟩
    rw [depth, dite_eq_left h1]
    exact Nat.find_min' h1 ⟨hr, h⟩
  · exact (depth_le R k).trans (not_lt.1 hr)

theorem mem_reach_depth {R : ℕ} {k : K} (h : depth S Y R k < R) :
    k ∈ reach S Y (depth S Y R k) := by
  classical
  by_cases h1 : ∃ r, r < R ∧ k ∈ reach S Y r
  · rw [depth, dite_eq_left h1]
    exact (Nat.find_spec h1).2
  · rw [depth, dite_eq_right h1] at h
    exact absurd h (lt_irrefl _)

/-- The number of steps changes by at most one between neighbours. -/
theorem depth_le_succ {R : ℕ} {j k : K} (h : k ∈ near S j) :
    depth S Y R j ≤ depth S Y R k + 1 := by
  by_cases hk : depth S Y R k < R
  · exact depth_le_of_mem (mem_reach_succ.2 ⟨k, mem_reach_depth hk, mem_near_comm.1 h⟩)
  · exact (depth_le R j).trans (by omega)

/-- A term at positive distance does not meet the region. -/
theorem disjoint_of_one_le_depth {R : ℕ} {k : K} (h : 1 ≤ depth S Y R k) : Disjoint (S k) Y := by
  by_contra h1
  have := depth_le_of_mem (R := R) (mem_reach_zero.2 h1)
  omega

theorem depth_lt_iff {R : ℕ} {k : K} : depth S Y R k < R ↔ k ∈ ball S Y R :=
  ⟨fun h ↦ mem_ball.2 ⟨_, h, mem_reach_depth h⟩,
    fun h ↦ (mem_ball.1 h).elim fun _ h ↦ (depth_le_of_mem h.2).trans_lt h.1⟩

/-! ### Finitely many terms -/

variable [Fintype K]

omit [DecidableEq K] [IsLocallyFinite S] in
private theorem ncard_setOf_mem [DecidableEq V] {n : ℕ}
    (hn : ∀ v, (univ.filter fun k ↦ v ∈ S k).card ≤ n) (v : V) : {k | v ∈ S k}.ncard ≤ n := by
  rw [← coe_filter_univ, Set.ncard_coe_finset]
  exact hn v

/-- At most `n |Y|` terms are reached from `Y` in no step. -/
theorem card_reach_zero_le [DecidableEq V] {n : ℕ}
    (hn : ∀ v, (univ.filter fun k ↦ v ∈ S k).card ≤ n) (Y : Finset V) :
    (reach S Y 0).card ≤ Y.card * n :=
  card_reach_zero_le_of_ncard (ncard_setOf_mem hn) Y

omit [DecidableEq K] in
/-- If every site belongs to at most `n` supports, and the supports have at most `q` sites, a
support meets at most `q n` supports. -/
theorem card_near_le [DecidableEq V] {n q : ℕ}
    (hn : ∀ v, (univ.filter fun k ↦ v ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q) (k : K) :
    (near S k).card ≤ q * n :=
  card_near_le_of_ncard (ncard_setOf_mem hn) hq k

/-- A sum over all terms of a function of the distance. -/
theorem sum_depth_le {F : ℕ → ℝ} (hF : ∀ r, 0 ≤ F r) (R : ℕ) :
    ∑ k, F (depth S Y R k) ≤
      ∑ r ∈ range R, (reach S Y r).card * F r + Fintype.card K * F R := by
  have h1 : ∀ k, F (depth S Y R k) ≤
      ∑ r ∈ range R, (if k ∈ reach S Y r then F r else 0) + F R := fun k ↦ by
    have h0 : ∀ r ∈ range R, 0 ≤ if k ∈ reach S Y r then F r else 0 := fun r _ ↦ by
      split_ifs
      exacts [hF r, le_rfl]
    by_cases hk : depth S Y R k < R
    · have h2 := single_le_sum h0 (mem_range.2 hk)
      rw [ite_eq_left (mem_reach_depth hk)] at h2
      linarith [hF R]
    · rw [le_antisymm (depth_le R k) (not_lt.1 hk)]
      linarith [sum_nonneg h0]
  refine (sum_le_sum fun k _ ↦ h1 k).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]

/-- `Σ_k x^{r(k)} / r(k)! ≤ N₀ e^{b x} + (a remainder that vanishes for `R → ∞`)`. -/
theorem sum_pow_div_factorial_depth_le {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) {x : ℝ} (hx : 0 ≤ x)
    (R : ℕ) : ∑ k, x ^ depth S Y R k / (depth S Y R k).factorial ≤
      (reach S Y 0).card * Real.exp (b * x) + Fintype.card K * (x ^ R / R.factorial) := by
  refine (sum_depth_le (F := fun r ↦ x ^ r / r.factorial) (fun r ↦ by positivity) R).trans
    (add_le_add ?_ le_rfl)
  calc ∑ r ∈ range R, (reach S Y r).card * (x ^ r / r.factorial)
      ≤ ∑ r ∈ range R, (reach S Y 0).card * ((b * x) ^ r / r.factorial) := by
        refine sum_le_sum fun r _ ↦ ?_
        have h : ((reach S Y r).card : ℝ) ≤ (reach S Y 0).card * b ^ r := by
          exact_mod_cast card_reach_le hb r
        calc ((reach S Y r).card : ℝ) * (x ^ r / r.factorial)
            ≤ (reach S Y 0).card * b ^ r * (x ^ r / r.factorial) :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) R)
          (Nat.cast_nonneg _)

/-- `Σ_k √(x^{r(k)} / r(k)!) ≤ N₀ √2 e^{b² x} + (a remainder that vanishes for `R → ∞`)`. -/
theorem sum_sqrt_pow_div_factorial_depth_le {b : ℕ} (hb : ∀ j, (near S j).card ≤ b) {x : ℝ}
    (hx : 0 ≤ x) (R : ℕ) : ∑ k, √(x ^ depth S Y R k / (depth S Y R k).factorial) ≤
      (reach S Y 0).card * (√2 * Real.exp (b ^ 2 * x)) +
        Fintype.card K * √(x ^ R / R.factorial) := by
  refine (sum_depth_le (F := fun r ↦ √(x ^ r / r.factorial)) (fun r ↦ Real.sqrt_nonneg _) R).trans
    (add_le_add ?_ le_rfl)
  have h1 : ∀ r ∈ range R, ((reach S Y r).card : ℝ) * √(x ^ r / r.factorial) ≤
      (reach S Y 0).card * (√((1 / 2) ^ r) * √((2 * (b ^ 2 * x)) ^ r / r.factorial)) :=
    fun r _ ↦ by
      have h : ((reach S Y r).card : ℝ) ≤ (reach S Y 0).card * b ^ r := by
        exact_mod_cast card_reach_le hb r
      have h2 : √((1 / 2 : ℝ) ^ r) * √((2 * (b ^ 2 * x)) ^ r / r.factorial) =
          b ^ r * √(x ^ r / r.factorial) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ b ^ r),
          ← Real.sqrt_mul (by positivity)]
        congr 1
        rw [mul_pow, mul_pow, one_div, inv_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
        field_simp
      rw [h2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h3 : ∑ r ∈ range R, (1 / 2 : ℝ) ^ r ≤ 2 := by
    have := sum_geometric_two_le R
    simpa using this
  calc ∑ r ∈ range R, √((1 / 2 : ℝ) ^ r) * √((2 * (b ^ 2 * x)) ^ r / r.factorial)
      ≤ √(∑ r ∈ range R, (1 / 2 : ℝ) ^ r) *
          √(∑ r ∈ range R, (2 * (b ^ 2 * x)) ^ r / r.factorial) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun r ↦ by positivity) fun r ↦ by positivity
    _ ≤ √2 * √(Real.exp (2 * (b ^ 2 * x))) :=
        mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt (Real.sum_le_exp_of_nonneg
          (by positivity) R)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [show 2 * (b ^ 2 * x) = b ^ 2 * x + b ^ 2 * x by ring, Real.exp_add,
          Real.sqrt_mul_self (Real.exp_pos _).le]

end Depth

/-! ### The bound in a net -/

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-- An element that commutes with the Hamiltonian and with `A` commutes with the evolution of
`A`. -/
theorem commute_conjEvolution_of_commute {H A B : 𝒜} (hH : Commute B H) (hA : Commute B A)
    (t : ℝ) : Commute B (conjEvolution H t A) := by
  have h : ∀ z : ℂ, Commute B (NormedSpace.exp (z • (Complex.I • H))) := fun z ↦
    ((hH.smul_right Complex.I).smul_right z).exp_right
  exact ((h _).mul_right hA).mul_right (h _)

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LocalNet

variable {𝔄 : LocalNet ℂ V 𝒜} {D : V → 𝒜}

omit [DecidableEq V] in
/-- **On-site terms do not spread an operator**: if `D_v` is localized at `v` for every site, `A` in
`Y` and `B` in a region disjoint from `Y`, then `B` commutes with the evolution of `A` under
`Σ_v D_v`. -/
theorem commute_conjEvolution (hD : ∀ v, D v ∈ 𝔄.region {v}) {Y Z : Finset V} (h : Disjoint Z Y)
    {A B : 𝒜} (hA : A ∈ 𝔄.region Y) (hB : B ∈ 𝔄.region Z) (t : ℝ) :
    Commute B (conjEvolution (∑ v, D v) t A) := by
  classical
  have h1 : ∑ v ∈ Y, D v ∈ 𝔄.region Y :=
    sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)
  have h2 : ∑ v ∈ Yᶜ, D v ∈ 𝔄.region Yᶜ :=
    sum_mem fun v hv ↦ 𝔄.mem_region_of_subset (singleton_subset_iff.2 hv) (hD v)
  have hc : Disjoint Yᶜ Y := disjoint_compl_left
  rw [← sum_add_sum_compl Y, conjEvolution_add_eq fun s ↦ commute_conjEvolution_of_commute
    (𝔄.commute_of_disjoint hc h2 h1) (𝔄.commute_of_disjoint hc h2 hA) s]
  exact commute_conjEvolution_of_commute (𝔄.commute_of_disjoint h hB h1)
    (𝔄.commute_of_disjoint h hB hA) t

variable {K : Type*} [Fintype K] [DecidableEq K] {S : K → Finset V}

omit [DecidableEq V] in
/-- **The Lieb–Robinson bound in a net.** Let `H = Σ_v D_v + Σ_k h_k` with self-adjoint terms, `D_v`
localized at `v` and `h_k` in `S(k)`, and let `v` be at least the sum of `‖h_k‖` over the terms `k`
whose supports meet `S(j)`, for every `j`. If `A` is localized in `S(j)` and `B` in `Y`, then
`‖[A, e^{itH} B e^{-itH}]‖ ≤ 2 ‖A‖ ‖B‖ (2 v |t|)^r / r!`, `r` the number of steps from `Y` to `S(j)`
through overlapping supports, cut off at an arbitrary `R`. The norms of the `D_v` do not enter. -/
theorem Interaction.norm_lie_conjEvolution_le (Φ : 𝔄.Interaction S)
    (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (hD : ∀ v, D v ∈ 𝔄.region {v})
    (hDs : ∀ v, IsSelfAdjoint (D v)) {v : ℝ} (hv : ∀ j, ∑ k ∈ near S j, ‖Φ.term k‖ ≤ v)
    {j : K} {A : 𝒜} (hA : A ∈ 𝔄.region (S j)) {Y : Finset V} {B : 𝒜} (hB : B ∈ 𝔄.region Y)
    (R : ℕ) (t : ℝ) :
    ‖⁅A, conjEvolution (∑ v, D v + Φ.hamiltonian) t B⁆‖ ≤
      2 * ‖A‖ * ‖B‖ * ((2 * v * |t|) ^ depth S Y R j / (depth S Y R j).factorial) := by
  have hnear : ∀ j k, k ∉ near S j → Disjoint (S k) (S j) := fun j k hk ↦ by
    rw [mem_near, not_not] at hk
    exact hk.symm
  exact norm_lie_conjEvolution_le_of_near (h := Φ.term) (N := near S) (ρ := depth S Y R)
    (isSelfAdjoint_sum _ fun v _ ↦ hDs v) hΦ
    (fun j k hk s ↦ 𝔄.commute_conjEvolution hD (hnear j k hk) (Φ.mem j) (Φ.mem k) s)
    (fun j k hk ↦ depth_le_succ hk)
    (fun j hj s ↦ (𝔄.commute_conjEvolution hD (disjoint_of_one_le_depth hj).symm (Φ.mem j) hB
      s).symm) hv
    (fun k hk s ↦ 𝔄.commute_conjEvolution hD (hnear j k hk) hA (Φ.mem k) s)
    (fun k hk ↦ depth_le_succ hk)
    (fun hj s ↦ (𝔄.commute_conjEvolution hD (disjoint_of_one_le_depth hj).symm hA hB s).symm)
    (hv j) t

end LocalNet

/-! ### Infinitely many terms -/

namespace LocalNet.Interaction

variable {V K : Type*} {𝔄 : LocalNet ℂ V 𝒜} {S : K → Finset V}

/-- **The Hamiltonian of the terms in a finite set `F`**, `H_F = Σ_{k ∈ F} h_k`. The interaction may
have infinitely many terms. -/
def hamiltonianOn (Φ : 𝔄.Interaction S) (F : Finset K) : 𝒜 :=
  ∑ k ∈ F, Φ.term k

theorem isSelfAdjoint_hamiltonianOn {Φ : 𝔄.Interaction S} (h : ∀ k, IsSelfAdjoint (Φ.term k))
    (F : Finset K) : IsSelfAdjoint (Φ.hamiltonianOn F) :=
  isSelfAdjoint_sum _ fun k _ ↦ h k

/-- **A uniformly bounded interaction of finite range**: self-adjoint terms of norm at most `J` with
at most `q` sites in every support, every site belonging to at most `n` supports. The number of
sites and of terms may be infinite. -/
structure IsUniform (Φ : 𝔄.Interaction S) (n q : ℕ) (J : ℝ) : Prop where
  /-- the terms are self-adjoint -/
  isSelfAdjoint_term : ∀ k, IsSelfAdjoint (Φ.term k)
  /-- the bound `J` is not negative -/
  bound_nonneg : 0 ≤ J
  /-- the norms of the terms -/
  norm_term_le : ∀ k, ‖Φ.term k‖ ≤ J
  /-- every site belongs to finitely many supports -/
  finite_setOf_mem : ∀ v, {k | v ∈ S k}.Finite
  /-- the number of supports that contain a site -/
  ncard_le : ∀ v, {k | v ∈ S k}.ncard ≤ n
  /-- the number of sites of a support -/
  card_le : ∀ k, (S k).card ≤ q

namespace IsUniform

variable {Φ : 𝔄.Interaction S} {n q : ℕ} {J : ℝ}

theorem isLocallyFinite (h : Φ.IsUniform n q J) : IsLocallyFinite S :=
  ⟨h.finite_setOf_mem⟩

variable [IsLocallyFinite S]

/-- The sum of the norms of the terms that meet a given one. -/
theorem sum_near_le (h : Φ.IsUniform n q J) (j : K) : ∑ k ∈ near S j, ‖Φ.term k‖ ≤ q * n * J := by
  have h1 : ((near S j).card : ℝ) ≤ q * n := by
    exact_mod_cast card_near_le_of_ncard h.ncard_le h.card_le j
  calc _ ≤ ∑ _k ∈ near S j, J := sum_le_sum fun k _ ↦ h.norm_term_le k
    _ = (near S j).card * J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h.bound_nonneg

/-- The sum of the norms of the terms reached in `r` steps from `Y`. -/
theorem sum_reach_le [DecidableEq K] (h : Φ.IsUniform n q J) (Y : Finset V) (r : ℕ) :
    ∑ k ∈ reach S Y r, ‖Φ.term k‖ ≤ Y.card * n * (q * n) ^ r * J := by
  have h1 : ((reach S Y r).card : ℝ) ≤ Y.card * n * (q * n) ^ r := by
    exact_mod_cast (card_reach_le (S := S) (Y := Y)
      (card_near_le_of_ncard h.ncard_le h.card_le) r).trans
        (Nat.mul_le_mul_right _ (card_reach_zero_le_of_ncard h.ncard_le Y))
  calc _ ≤ ∑ _k ∈ reach S Y r, J := sum_le_sum fun k _ ↦ h.norm_term_le k
    _ = (reach S Y r).card * J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h.bound_nonneg

end IsUniform

end LocalNet.Interaction

end ManyBody
