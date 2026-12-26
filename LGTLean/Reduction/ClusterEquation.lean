/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterAlgebra
import QICLean.Analysis.Exponential.ProductFormula

/-!
# Weakly coupled systems above a product state: the ground state and the gap

Let `E` be a finite set of sites with finitely many basis states each, one of them the vacuum, and
let on the functions of the configurations `l`

`H = ν + Σ_i V_i`,

where `ν(l)` is additive over the excited sites and at least `Δ` for each of them, and `V_i` acts on
at most `k` sites and has norm at most `v` for the norm `Σ_l |f(l)|`. Let every site lie in the
regions of at most `n` of the `V_i`. No sign and no symmetry of the `V_i` is assumed. If

`2 (k + 2) e n v < Δ`   (here `e` is Euler's number)

then, for any number of sites, `H` has an eigenvector `exp s` in the algebra of excitations
(`LGTLean/Reduction/ClusterAlgebra.lean`), with

`Σ_{l : l_e ≠ 0} |l| |s(l)| ≤ 1/(2k)` at every site `e`, `|l|` the number of excited sites of `l`

(`LGT.ClusterAlgebra.IsClusterSystem.exists_clusterMap_eq`), and for every other eigenvector `φ`
with the eigenvalue `z` the function `exp(-s) ⋆ φ` has a component `l ≠ 0` with

`Re (z - E) ≥ ν(l) - 2 e n v |l|`

(`LGT.ClusterAlgebra.IsClusterSystem.eq_smul_or_exists`). In particular `Re (z - E) ≥ Δ - 2 e n v`:
**the ground state is unique and the gap does not close in the limit of a large volume.** Under a
constraint that is preserved by `H` the bound is the least value of `ν(l) - 2 e n v |l|` under the
constraint; for a lattice gauge theory with static charges this is a linear potential.

*The argument.* With `G_i(s) = exp(-s) ⋆ V_i exp s` the eigenvalue equation for `exp s` is
`ν s + Σ_i G_i(s) = E`, because `ν` acts by a derivation. Only the part of `s` near the region of
`V_i` enters `G_i(s)`. Hence `s ↦ -ν⁻¹ Σ_i G_i(s)` is a contraction for the largest of the norms
above; the factor `|l|` in the norm is gained from `ν(l) ≥ Δ |l|`. The same transformation turns `H`
into `E + ν + W` with `W` the vacuum in its kernel and `‖W χ‖ ≤ 2 e n v ‖ |·| χ ‖`, a small
perturbation of `ν`.

The use of the logarithm of the ground state goes back to Kirkwood and Thomas (Commun. Math. Phys.
88, 569 (1983)); that the gap of a system without interactions persists under weak interactions, in
any volume, is a theorem of Yarotsky (arXiv:math-ph/0411042, and arXiv:math-ph/0412040 for
relatively bounded perturbations of classical systems). The form of the statement, the algebra and
the constants are the library's own.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.ClusterAlgebra.siteNorm` — the norm at a site.
* `LGT.ClusterAlgebra.IsLocalTerm` — an operator that acts on a set of sites.
* `LGT.ClusterAlgebra.IsClusterSystem` — the systems considered.
* `LGT.ClusterAlgebra.clusterMap` — the map whose fixed point is the logarithm of the ground state.

## Main results

* `LGT.ClusterAlgebra.IsClusterSystem.exists_clusterMap_eq` — **the logarithm of the ground state**.
* `LGT.ClusterAlgebra.IsClusterSystem.weight_add_sum_exp` — the eigenvalue equation.
* `LGT.ClusterAlgebra.IsClusterSystem.eq_smul_or_exists` — **uniqueness and the gap**.
-/

noncomputable section

namespace LGT

open Finset NormedSpace

namespace ClusterAlgebra

variable {E B : Type*} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Zero B]

instance : NormedAlgebra ℚ (ClusterAlgebra E B) := .restrictScalars ℚ ℂ _

/-! ### Excitations at a site and in a region -/

omit [Fintype E] [DecidableEq E] [Fintype B] in
/-- One if the site `e` is excited, zero otherwise. -/
def atSite (e : E) (l : E → B) : ℝ := if l e = 0 then 0 else 1

omit [DecidableEq E] [Fintype B] in
/-- The number of excited sites. -/
def size (l : E → B) : ℝ := (excited l).card

omit [Fintype E] [DecidableEq E] [Fintype B] in
/-- One if a site of `p` is excited, zero otherwise. -/
def touches (p : Finset E) (l : E → B) : ℝ := if ∃ e ∈ p, l e ≠ 0 then 1 else 0

omit [Fintype E] [DecidableEq E] [Fintype B] in
theorem atSite_nonneg (e : E) (l : E → B) : 0 ≤ atSite e l := by
  rw [atSite]
  split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] [Fintype B] in
theorem atSite_le_one (e : E) (l : E → B) : atSite e l ≤ 1 := by
  rw [atSite]
  split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] [Fintype B] in
theorem touches_nonneg (p : Finset E) (l : E → B) : 0 ≤ touches p l := by
  rw [touches]
  split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] [Fintype B] in
theorem touches_le_sum (p : Finset E) (l : E → B) : touches p l ≤ ∑ e ∈ p, atSite e l := by
  rw [touches]
  split_ifs with h
  · obtain ⟨e, he, hl⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun e ↦ atSite e l) (fun e _ ↦ atSite_nonneg e l) he)
    simp [atSite, hl]
  · exact sum_nonneg fun e _ ↦ atSite_nonneg e l

omit [DecidableEq E] [Fintype B] in
theorem size_nonneg (l : E → B) : 0 ≤ size l := Nat.cast_nonneg _

omit [DecidableEq E] [Fintype B] in
theorem size_eq_sum (l : E → B) : size l = ∑ e, atSite e l := by
  simp only [size, excited, atSite]
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all

omit [DecidableEq E] [Fintype B] in
theorem one_le_size {l : E → B} (hl : l ≠ 0) : 1 ≤ size l := by
  rw [size, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, excited_eq_empty]
  exact hl

omit [DecidableEq E] [Fintype B] in
theorem atSite_le_mul_size (e : E) (l : E → B) : atSite e l ≤ atSite e l * size l := by
  rw [atSite]
  split_ifs with h
  · simp
  · rw [one_mul]
    exact one_le_size fun h1 ↦ h (congrFun h1 e)

omit [Fintype B] in
theorem atSite_add (e : E) (l : E → B) (A : Finset E) :
    atSite e l = atSite e (restrict A l) + atSite e (restrict Aᶜ l) := by
  by_cases h : e ∈ A <;> by_cases h1 : l e = 0 <;> simp [atSite, restrict_apply, h, h1]

/-! ### Norms of weighted functions -/

omit [DecidableEq B] [Zero B] in
theorem norm_weight {w : (E → B) → ℝ} (hw : ∀ l, 0 ≤ w l) (f : ClusterAlgebra E B) :
    ‖weight w f‖ = ∑ l, w l * ‖f l‖ := by
  rw [norm_def]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [weight_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw l)]

omit [DecidableEq B] [Zero B] in
theorem norm_weight_le {w u : (E → B) → ℝ} {f : ClusterAlgebra E B}
    (h : ∀ l, f l ≠ 0 → |w l| ≤ u l) : ‖weight w f‖ ≤ ∑ l, u l * ‖f l‖ := by
  rw [norm_def]
  refine sum_le_sum fun l _ ↦ ?_
  rw [weight_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hf : f l = 0
  · simp [hf]
  · exact mul_le_mul_of_nonneg_right (h l hf) (norm_nonneg _)

omit [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Zero B] in
theorem weight_comm (w u : (E → B) → ℝ) (f : ClusterAlgebra E B) :
    weight w (weight u f) = weight u (weight w f) := by
  ext l
  simp only [weight_apply]
  ring

theorem norm_weight_atSite_le (e : E) (f : ClusterAlgebra E B) :
    ‖weight (atSite e) f‖ ≤ ‖f‖ := by
  rw [norm_weight (atSite_nonneg e), norm_def]
  exact sum_le_sum fun l _ ↦ mul_le_of_le_one_left (norm_nonneg _) (atSite_le_one e l)

/-- **The norm at a site**: the sum of `|s(l)|` over the configurations excited at `e`, each counted
as often as it has excited sites. -/
def siteNorm (e : E) (s : ClusterAlgebra E B) : ℝ := ∑ l, atSite e l * size l * ‖s l‖

theorem siteNorm_eq (e : E) (s : ClusterAlgebra E B) :
    siteNorm e s = ‖weight (fun l ↦ atSite e l * size l) s‖ :=
  (norm_weight (fun l ↦ mul_nonneg (atSite_nonneg e l) (size_nonneg l)) s).symm

theorem siteNorm_nonneg (e : E) (s : ClusterAlgebra E B) : 0 ≤ siteNorm e s := by
  rw [siteNorm_eq]
  exact norm_nonneg _

theorem norm_weight_atSite_le_siteNorm (e : E) (s : ClusterAlgebra E B) :
    ‖weight (atSite e) s‖ ≤ siteNorm e s := by
  rw [norm_weight (atSite_nonneg e), siteNorm]
  exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (atSite_le_mul_size e l) (norm_nonneg _)

theorem continuous_siteNorm (e : E) : Continuous (siteNorm (B := B) e) :=
  continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply' l).norm

/-- **A function in the neighbourhood of a region** is bounded by the norms at the sites. -/
theorem norm_weight_touches_le {p : Finset E} {k : ℕ} (hp : p.card ≤ k) {s : ClusterAlgebra E B}
    {x : ℝ} (hx0 : 0 ≤ x) (hx : ∀ e, siteNorm e s ≤ x) : ‖weight (touches p) s‖ ≤ k * x := by
  rw [norm_weight (touches_nonneg p)]
  calc ∑ l, touches p l * ‖s l‖ ≤ ∑ l, ∑ e ∈ p, atSite e l * ‖s l‖ := by
        refine sum_le_sum fun l _ ↦ ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (touches_le_sum p l) (norm_nonneg _)
    _ = ∑ e ∈ p, ‖weight (atSite e) s‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ ↦ (norm_weight (atSite_nonneg e) s).symm
    _ ≤ ∑ _e ∈ p, x := sum_le_sum fun e _ ↦ (norm_weight_atSite_le_siteNorm e s).trans (hx e)
    _ ≤ k * x := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hp) hx0

/-- A function without vacuum component is bounded by the norms at the sites. -/
theorem norm_le_sum_siteNorm {s : ClusterAlgebra E B} (hs : s 0 = 0) :
    ‖s‖ ≤ ∑ e, siteNorm e s := by
  simp only [siteNorm]
  rw [norm_def, sum_comm]
  refine sum_le_sum fun l _ ↦ ?_
  by_cases hl : l = 0
  · rw [hl, hs, norm_zero]
    exact sum_nonneg fun e _ ↦ by simp
  · rw [← sum_mul, ← sum_mul, ← size_eq_sum]
    have h1 := one_le_size hl
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)

variable {ι : Type*} [Fintype ι]

omit [Fintype B] in
/-- Every excited site is in at most `n` of the regions. -/
theorem sum_touches_le {S : ι → Finset E} {n : ℕ}
    (hn : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ n) (l : E → B) :
    ∑ i, touches (S i) l ≤ n * size l := by
  calc ∑ i, touches (S i) l ≤ ∑ i, ∑ e, if e ∈ S i then atSite e l else 0 :=
        sum_le_sum fun i _ ↦ (touches_le_sum (S i) l).trans (by rw [sum_ite_mem, univ_inter])
    _ = ∑ e, ((univ.filter fun i ↦ e ∈ S i).card : ℝ) * atSite e l := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ e, n * atSite e l :=
        sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn e)) (atSite_nonneg e l)
    _ = n * size l := by rw [← mul_sum, size_eq_sum]

/-- The sum over the regions of the parts of a function near them. -/
theorem sum_norm_weight_touches_le {S : ι → Finset E} {n : ℕ}
    (hn : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ n) (f : ClusterAlgebra E B) :
    ∑ i, ‖weight (touches (S i)) f‖ ≤ n * ‖weight size f‖ := by
  simp only [norm_weight (touches_nonneg _), norm_weight size_nonneg]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_touches_le hn l) (norm_nonneg _)

theorem sum_norm_weight_atSite_touches_le {S : ι → Finset E} {n : ℕ}
    (hn : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ n) (e : E) (f : ClusterAlgebra E B) :
    ∑ i, ‖weight (atSite e) (weight (touches (S i)) f)‖ ≤ n * siteNorm e f := by
  have h1 := sum_norm_weight_touches_le hn (weight (atSite e) f)
  rw [weight_comm size, norm_weight (atSite_nonneg e)] at h1
  rw [siteNorm]
  calc _ = ∑ i, ‖weight (touches (S i)) (weight (atSite e) f)‖ :=
        sum_congr rfl fun i _ ↦ by rw [weight_comm]
    _ ≤ _ := h1
    _ = _ := by
        congr 1
        refine sum_congr rfl fun l _ ↦ ?_
        rw [weight_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (size_nonneg l)]
        ring

/-! ### Local terms -/

/-- **An operator that acts on the sites of `p`**: it commutes with the multiplication by functions
without excitations in `p`, and does not change whether a site outside `p` is excited. The number
`v` bounds its norm on the functions with the norm `Σ_l |f(l)|`. -/
structure IsLocalTerm (V : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B) (p : Finset E) (v : ℝ) :
    Prop where
  norm_le : ∀ φ, ‖V φ‖ ≤ v * ‖φ‖
  mul : ∀ a φ, (∀ l, a l ≠ 0 → ∀ e ∈ p, l e = 0) → V (a * φ) = a * V φ
  atSite : ∀ e ∉ p, ∀ φ, weight (atSite e) (V φ) = V (weight (atSite e) φ)

namespace IsLocalTerm

variable {V : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B} {p : Finset E} {v : ℝ}

theorem zero_le (h : IsLocalTerm V p v) : 0 ≤ v := by
  have h1 := (norm_nonneg _).trans (h.norm_le 1)
  rwa [norm_one, mul_one] at h1

theorem map_exp_mul (h : IsLocalTerm V p v) {a : ClusterAlgebra E B}
    (ha : ∀ l, a l ≠ 0 → ∀ e ∈ p, l e = 0) (φ : ClusterAlgebra E B) :
    V (exp a * φ) = exp a * V φ := by
  have h1 : ∀ n : ℕ, V (a ^ n * φ) = a ^ n * V φ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, h.mul a _ ha, ih, mul_assoc]
  have h2 := ((exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right φ).mapL
    (LinearMap.toContinuousLinearMap V)
  have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right (V φ)
  refine h2.unique (h3.congr_fun fun n ↦ ?_)
  rw [LinearMap.coe_toContinuousLinearMap', smul_mul_assoc, smul_mul_assoc, map_smul, h1]

/-- **The local form of a transformed term.** Only the part of `s` near the region matters. -/
theorem exp_neg_mul_map (h : IsLocalTerm V p v) (s φ : ClusterAlgebra E B) :
    exp (-s) * V (exp s * φ) =
      exp (-weight (touches p) s) * V (exp (weight (touches p) s) * φ) := by
  set t := weight (touches p) s with ht
  have hr : ∀ l, (s - t) l ≠ 0 → ∀ e ∈ p, l e = 0 := fun l hl e he ↦ by
    by_contra h1
    refine hl ?_
    rw [sub_apply, ht, weight_apply, touches, ite_eq_left ⟨e, he, h1⟩, Complex.ofReal_one, one_mul,
      sub_self]
  have h1 : exp s = exp (s - t) * exp t := by rw [← exp_add, sub_add_cancel]
  have h2 : exp (-s) * exp (s - t) = exp (-t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h1, mul_assoc, h.map_exp_mul hr, ← mul_assoc, h2]

/-- The commutator with the function `x`, transformed with `exp t`. -/
theorem weight_atSite_exp_neg_mul_map (h : IsLocalTerm V p v) {e : E} (he : e ∉ p)
    (t : ClusterAlgebra E B) :
    weight (ClusterAlgebra.atSite e) (exp (-t) * V (exp t)) =
      exp (-t) * (V (weight (ClusterAlgebra.atSite e) t * exp t) -
        weight (ClusterAlgebra.atSite e) t * V (exp t)) := by
  have hw : ∀ l : E → B, ∀ A ⊆ excited l, ClusterAlgebra.atSite e l =
      ClusterAlgebra.atSite e (restrict A l) + ClusterAlgebra.atSite e (restrict Aᶜ l) :=
    fun l A _ ↦ atSite_add e l A
  rw [weight_mul hw, weight_exp hw, h.atSite e he, weight_exp hw, map_neg]
  ring

variable {t t' : ClusterAlgebra E B} {R : ℝ}

theorem norm_exp_neg_mul_map_le (h : IsLocalTerm V p v) (ht : ‖t‖ ≤ R) (φ : ClusterAlgebra E B) :
    ‖exp (-t) * V (exp t * φ)‖ ≤ v * Real.exp (2 * R) * ‖φ‖ := by
  have hv := h.zero_le
  have h1 : ‖exp t‖ ≤ Real.exp R := (norm_exp_le_real_exp_norm t).trans (Real.exp_le_exp.2 ht)
  have h2 : ‖exp (-t)‖ ≤ Real.exp R :=
    (norm_exp_le_real_exp_norm (-t)).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
  calc _ ≤ ‖exp (-t)‖ * (v * (‖exp t‖ * ‖φ‖)) := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (h.norm_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hv)
    _ ≤ Real.exp R * (v * (Real.exp R * ‖φ‖)) := by gcongr
    _ = _ := by
        rw [two_mul, Real.exp_add]
        ring

/-- The transformed term is Lipschitz. -/
theorem norm_exp_neg_mul_map_sub_le (h : IsLocalTerm V p v) (ht : ‖t‖ ≤ R) (ht' : ‖t'‖ ≤ R) :
    ‖exp (-t) * V (exp t) - exp (-t') * V (exp t')‖ ≤
      2 * v * Real.exp (2 * R) * ‖t - t'‖ := by
  have hv := h.zero_le
  have h1 : ‖exp t‖ ≤ Real.exp R := (norm_exp_le_real_exp_norm t).trans (Real.exp_le_exp.2 ht)
  have h2 : ‖exp (-t')‖ ≤ Real.exp R :=
    (norm_exp_le_real_exp_norm (-t')).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
  have h3 := norm_exp_sub_exp_le ht ht'
  have h4 := norm_exp_sub_exp_le (x := -t) (y := -t') (r := R) (by rwa [norm_neg])
    (by rwa [norm_neg])
  rw [show -t - -t' = -(t - t') by ring, norm_neg] at h4
  have h5 : exp (-t) * V (exp t) - exp (-t') * V (exp t') =
      (exp (-t) - exp (-t')) * V (exp t) + exp (-t') * V (exp t - exp t') := by
    rw [map_sub]
    ring
  rw [h5]
  calc _ ≤ ‖exp (-t) - exp (-t')‖ * (v * ‖exp t‖) + ‖exp (-t')‖ * (v * ‖exp t - exp t'‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le _) (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le _) (norm_nonneg _))
    _ ≤ Real.exp R * ‖t - t'‖ * (v * Real.exp R) + Real.exp R * (v * (Real.exp R * ‖t - t'‖)) := by
        gcongr
    _ = _ := by
        rw [two_mul R, Real.exp_add]
        ring

theorem norm_map_mul_sub_le (h : IsLocalTerm V p v) (x y : ClusterAlgebra E B) :
    ‖V (x * y) - x * V y‖ ≤ 2 * v * ‖x‖ * ‖y‖ := by
  have hv := h.zero_le
  calc _ ≤ v * (‖x‖ * ‖y‖) + ‖x‖ * (v * ‖y‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (h.norm_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hv)
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_exp_neg_mul_commutator_le (h : IsLocalTerm V p v) (ht : ‖t‖ ≤ R)
    (x : ClusterAlgebra E B) :
    ‖exp (-t) * (V (x * exp t) - x * V (exp t))‖ ≤ 2 * v * Real.exp (2 * R) * ‖x‖ := by
  have hv := h.zero_le
  have h1 : ‖exp t‖ ≤ Real.exp R := (norm_exp_le_real_exp_norm t).trans (Real.exp_le_exp.2 ht)
  have h2 : ‖exp (-t)‖ ≤ Real.exp R :=
    (norm_exp_le_real_exp_norm (-t)).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
  calc _ ≤ ‖exp (-t)‖ * (2 * v * ‖x‖ * ‖exp t‖) :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (h.norm_map_mul_sub_le _ _) (norm_nonneg _))
    _ ≤ Real.exp R * (2 * v * ‖x‖ * Real.exp R) := by gcongr
    _ = _ := by
        rw [two_mul R, Real.exp_add]
        ring

theorem norm_exp_neg_mul_commutator_sub_le (h : IsLocalTerm V p v) (ht : ‖t‖ ≤ R)
    (ht' : ‖t'‖ ≤ R) (x x' : ClusterAlgebra E B) :
    ‖exp (-t) * (V (x * exp t) - x * V (exp t)) - exp (-t') * (V (x' * exp t') - x' * V (exp t'))‖ ≤
      4 * v * Real.exp (2 * R) * ‖t - t'‖ * ‖x‖ + 2 * v * Real.exp (2 * R) * ‖x - x'‖ := by
  have hv := h.zero_le
  have h1 : ‖exp t‖ ≤ Real.exp R := (norm_exp_le_real_exp_norm t).trans (Real.exp_le_exp.2 ht)
  have h2 : ‖exp (-t')‖ ≤ Real.exp R :=
    (norm_exp_le_real_exp_norm (-t')).trans (Real.exp_le_exp.2 (by rwa [norm_neg]))
  have h3 := norm_exp_sub_exp_le ht ht'
  have h4 := norm_exp_sub_exp_le (x := -t) (y := -t') (r := R) (by rwa [norm_neg])
    (by rwa [norm_neg])
  rw [show -t - -t' = -(t - t') by ring, norm_neg] at h4
  have h5 : exp (-t) * (V (x * exp t) - x * V (exp t)) -
        exp (-t') * (V (x' * exp t') - x' * V (exp t')) =
      (exp (-t) - exp (-t')) * (V (x * exp t) - x * V (exp t)) +
        exp (-t') * (V (x * (exp t - exp t')) - x * V (exp t - exp t')) +
        exp (-t') * (V ((x - x') * exp t') - (x - x') * V (exp t')) := by
    simp only [mul_sub, sub_mul, map_sub]
    ring
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
    (h.norm_exp_neg_mul_commutator_le ht' _))
  calc _ ≤ ‖exp (-t) - exp (-t')‖ * (2 * v * ‖x‖ * ‖exp t‖) +
          ‖exp (-t')‖ * (2 * v * ‖x‖ * ‖exp t - exp t'‖) :=
        add_le_add
          ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (h.norm_map_mul_sub_le _ _) (norm_nonneg _)))
          ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (h.norm_map_mul_sub_le _ _) (norm_nonneg _)))
    _ ≤ Real.exp R * ‖t - t'‖ * (2 * v * ‖x‖ * Real.exp R) +
          Real.exp R * (2 * v * ‖x‖ * (Real.exp R * ‖t - t'‖)) := by gcongr
    _ = _ := by
        rw [two_mul R, Real.exp_add]
        ring

/-- A multiple of a sum of two terms on the same sites. -/
theorem smul_add (h : IsLocalTerm V p v) {V' : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B}
    {v' : ℝ} (h' : IsLocalTerm V' p v') (c : ℂ) :
    IsLocalTerm (c • (V + V')) p (‖c‖ * (v + v')) where
  norm_le φ := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, norm_smul, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (h.norm_le φ) (h'.norm_le φ))) (norm_nonneg _)
  mul a φ ha := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, h.mul a φ ha, h'.mul a φ ha, ← mul_add,
      LinearMap.smul_apply, LinearMap.add_apply, mul_smul_comm]
  atSite e he φ := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, h.atSite e he, h'.atSite e he,
      LinearMap.smul_apply, LinearMap.add_apply]

end IsLocalTerm

/-! ### The equation of the connected amplitudes -/

/-- **A weakly coupled system above the vacuum**: the operator `ν + Σ_i V_i` on the functions of the
configurations. The function `ν` is additive over the excitations; `V_i` acts on the at most `k`
sites of `S_i` and has norm at most `v`; every site is in at most `n` of the regions. The
configurations with the property `Q` (such as Gauss' law without charges) contain the vacuum, are
preserved by the `V_i`, and have `ν(l) ≥ Δ` for every excited site. The coupling is weak in the
sense that `2 (k + 2) e n v < Δ`. -/
structure IsClusterSystem (ν : (E → B) → ℝ) (V : ι → ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B)
    (S : ι → Finset E) (Q : (E → B) → Prop) (v Δ : ℝ) (n k : ℕ) : Prop where
  add : ∀ l, ∀ A ⊆ excited l, ν l = ν (restrict A l) + ν (restrict Aᶜ l)
  isLocalTerm : ∀ i, IsLocalTerm (V i) (S i) v
  card_le : ∀ i, (S i).card ≤ k
  card_filter_le : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ n
  neutral_zero : Q 0
  neutral_add : ∀ l, ∀ A ⊆ excited l, Q (restrict A l) → Q (restrict Aᶜ l) → Q l
  neutral_map : ∀ i φ, (∀ l, φ l ≠ 0 → Q l) → ∀ l, V i φ l ≠ 0 → Q l
  mul_size_le : ∀ l, Q l → Δ * size l ≤ ν l
  gap_pos : 0 < Δ
  card_pos : 0 < k
  zero_le : 0 ≤ v
  small : 2 * (k + 2) * Real.exp 1 * n * v < Δ

/-- **The equation of the connected amplitudes** as a fixed point equation: for `l ≠ 0`,
`s(l) = -ν(l)⁻¹ (Σ_i exp(-s) ⋆ V_i exp s)(l)`. -/
def clusterMap (ν : (E → B) → ℝ) (V : ι → ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B)
    (s : ClusterAlgebra E B) : ClusterAlgebra E B :=
  weight (fun l ↦ if l = 0 then 0 else -(ν l)⁻¹) (∑ i, exp (-s) * V i (exp s))

/-- The set in which the fixed point is found. -/
structure IsSmall (Q : (E → B) → Prop) (r : ℝ) (s : ClusterAlgebra E B) : Prop where
  neutral : ∀ l, s l ≠ 0 → Q l
  apply_zero : s 0 = 0
  siteNorm_le : ∀ e, siteNorm e s ≤ r

namespace IsClusterSystem

variable {ν : (E → B) → ℝ} {V : ι → ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B}
  {S : ι → Finset E} {Q : (E → B) → Prop} {v Δ : ℝ} {n k : ℕ}

/-- The functions that vanish off the configurations with the property `Q`. -/
def neutral (h : IsClusterSystem ν V S Q v Δ n k) : Subalgebra ℂ (ClusterAlgebra E B) where
  carrier := {f | ∀ l, f l ≠ 0 → Q l}
  mul_mem' := fun {f g} hf hg l hl ↦ by
    rw [mul_apply] at hl
    obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero hl
    exact h.neutral_add l A (mem_powerset.1 hA) (hf _ (left_ne_zero_of_mul h1))
      (hg _ (right_ne_zero_of_mul h1))
  add_mem' := fun {f g} hf hg l hl ↦ by
    by_cases h1 : f l = 0
    · refine hg l fun h2 ↦ hl ?_
      rw [add_apply, h1, h2, add_zero]
    · exact hf l h1
  algebraMap_mem' := fun c l hl ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply] at hl
    by_cases h1 : l = 0
    · exact h1 ▸ h.neutral_zero
    · exact absurd (by rw [ite_eq_right h1, mul_zero]) hl

theorem mem_neutral (h : IsClusterSystem ν V S Q v Δ n k) {f : ClusterAlgebra E B} :
    f ∈ h.neutral ↔ ∀ l, f l ≠ 0 → Q l := Iff.rfl

theorem isClosed_neutral (h : IsClusterSystem ν V S Q v Δ n k) :
    IsClosed (h.neutral : Set (ClusterAlgebra E B)) :=
  Submodule.isClosed_of_finiteDimensional (Subalgebra.toSubmodule h.neutral)

theorem exp_mem_neutral (h : IsClusterSystem ν V S Q v Δ n k) {f : ClusterAlgebra E B}
    (hf : f ∈ h.neutral) : exp f ∈ h.neutral :=
  exp_mem (R := ℂ) h.isClosed_neutral hf

theorem sum_mem_neutral (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : s ∈ h.neutral) : ∑ i, exp (-s) * V i (exp s) ∈ h.neutral :=
  Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (h.exp_mem_neutral (neg_mem hs))
    (h.neutral_map i _ (h.exp_mem_neutral hs))

/-- Division by `ν` gains the number of excited sites. -/
theorem siteNorm_weight_le (h : IsClusterSystem ν V S Q v Δ n k) {f : ClusterAlgebra E B}
    (hf : f ∈ h.neutral) (e : E) :
    siteNorm e (weight (fun l ↦ if l = 0 then 0 else -(ν l)⁻¹) f) ≤
      Δ⁻¹ * ‖weight (atSite e) f‖ := by
  have hΔ := h.gap_pos
  rw [siteNorm, norm_weight (atSite_nonneg e), mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  rw [weight_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hl : l = 0
  · rw [ite_eq_left hl, abs_zero, zero_mul, mul_zero]
    exact mul_nonneg (inv_nonneg.2 hΔ.le) (mul_nonneg (atSite_nonneg e l) (norm_nonneg _))
  by_cases hfl : f l = 0
  · rw [hfl, norm_zero]
    simp
  have h1 := h.mul_size_le l (hf l hfl)
  have h2 := one_le_size hl
  have h3 : 0 < Δ * size l := mul_pos hΔ (by linarith)
  rw [ite_eq_right hl, abs_neg, abs_inv, abs_of_pos (h3.trans_le h1)]
  have h4 : size l * (ν l)⁻¹ ≤ Δ⁻¹ := by
    calc size l * (ν l)⁻¹ ≤ size l * (Δ * size l)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ h3 h1) (by linarith)
      _ = Δ⁻¹ := by
          have h5 : size l ≠ 0 := by linarith
          field_simp
  calc atSite e l * size l * ((ν l)⁻¹ * ‖f l‖) = size l * (ν l)⁻¹ * (atSite e l * ‖f l‖) := by ring
    _ ≤ Δ⁻¹ * (atSite e l * ‖f l‖) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg (atSite_nonneg e l) (norm_nonneg _))

/-- The radius `1/(2k)`. -/
theorem mul_radius (h : IsClusterSystem ν V S Q v Δ n k) : (k : ℝ) * (1 / (2 * k)) = 1 / 2 := by
  have h1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.card_pos.ne'
  field_simp

theorem norm_touches_le (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (i : ι) : ‖weight (touches (S i)) s‖ ≤ 1 / 2 := by
  rw [← h.mul_radius]
  exact norm_weight_touches_le (h.card_le i) (by positivity) hs.siteNorm_le

theorem term_eq (h : IsClusterSystem ν V S Q v Δ n k) (s : ClusterAlgebra E B) (i : ι) :
    exp (-s) * V i (exp s) =
      exp (-weight (touches (S i)) s) * V i (exp (weight (touches (S i)) s)) := by
  have h1 := (h.isLocalTerm i).exp_neg_mul_map s 1
  rwa [mul_one, mul_one] at h1

/-- The number of terms at a site. -/
theorem sum_ite_mem_le (h : IsClusterSystem ν V S Q v Δ n k) (e : E) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i, (if e ∈ S i then c else 0) ≤ n * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h.card_filter_le e)) hc

/-- **The map preserves the ball.** -/
theorem isSmall_clusterMap (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) : IsSmall Q (1 / (2 * k)) (clusterMap ν V s) := by
  have hv := h.zero_le
  have hΔ := h.gap_pos
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 h.card_pos
  have hmem := h.sum_mem_neutral hs.neutral
  refine ⟨fun l hl ↦ hmem l (right_ne_zero_of_mul hl), ?_, fun e ↦ ?_⟩
  · rw [clusterMap, weight_apply, ite_eq_left rfl, Complex.ofReal_zero, zero_mul]
  refine (h.siteNorm_weight_le hmem e).trans ?_
  have h1 : ∀ i, ‖weight (atSite e) (exp (-s) * V i (exp s))‖ ≤
      (if e ∈ S i then v * Real.exp 1 else 0) +
        2 * v * Real.exp 1 * ‖weight (atSite e) (weight (touches (S i)) s)‖ := fun i ↦ by
    have ht := h.norm_touches_le hs i
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h.term_eq]
    by_cases he : e ∈ S i
    · rw [ite_eq_left he]
      have h3 := (h.isLocalTerm i).norm_exp_neg_mul_map_le ht 1
      rw [mul_one, norm_one, mul_one, h2] at h3
      exact (norm_weight_atSite_le e _).trans (h3.trans (le_add_of_nonneg_right (by positivity)))
    · rw [ite_eq_right he, zero_add, (h.isLocalTerm i).weight_atSite_exp_neg_mul_map he]
      have h3 := (h.isLocalTerm i).norm_exp_neg_mul_commutator_le ht
        (weight (atSite e) (weight (touches (S i)) s))
      rwa [h2] at h3
  have h2 : ‖weight (atSite e) (∑ i, exp (-s) * V i (exp s))‖ ≤
      n * (v * Real.exp 1) + 2 * v * Real.exp 1 * (n * (1 / (2 * k))) := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans ?_)
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add (h.sum_ite_mem_le e (by positivity)) (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    exact (sum_norm_weight_atSite_touches_le h.card_filter_le e s).trans
      (mul_le_mul_of_nonneg_left (hs.siteNorm_le e) (Nat.cast_nonneg n))
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hΔ.le)).trans ?_
  rw [inv_mul_le_iff₀ hΔ]
  have h3 := h.small
  have h4 : (n : ℝ) * (v * Real.exp 1) + 2 * v * Real.exp 1 * (n * (1 / (2 * k))) =
      2 * (k + 1) * Real.exp 1 * n * v * (1 / (2 * k)) := by
    field_simp
  rw [h4]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h3.le) (by positivity)
  gcongr
  norm_num

/-- **The map is a contraction.** -/
theorem siteNorm_clusterMap_sub_le (h : IsClusterSystem ν V S Q v Δ n k)
    {s s' : ClusterAlgebra E B} (hs : IsSmall Q (1 / (2 * k)) s) (hs' : IsSmall Q (1 / (2 * k)) s')
    {y : ℝ} (hy0 : 0 ≤ y) (hy : ∀ e, siteNorm e (s - s') ≤ y) (e : E) :
    siteNorm e (clusterMap ν V s - clusterMap ν V s') ≤
      2 * (k + 2) * Real.exp 1 * n * v / Δ * y := by
  have hv := h.zero_le
  have hΔ := h.gap_pos
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 h.card_pos
  have hmem := h.sum_mem_neutral hs.neutral
  have hmem' := h.sum_mem_neutral hs'.neutral
  rw [clusterMap, clusterMap, ← map_sub]
  refine (h.siteNorm_weight_le (sub_mem hmem hmem') e).trans ?_
  have h1 : ∀ i, ‖weight (atSite e) (exp (-s) * V i (exp s) - exp (-s') * V i (exp s'))‖ ≤
      (if e ∈ S i then 2 * v * Real.exp 1 * (k * y) else 0) +
        (4 * v * Real.exp 1 * (k * y) * ‖weight (atSite e) (weight (touches (S i)) s)‖ +
        2 * v * Real.exp 1 * ‖weight (atSite e) (weight (touches (S i)) (s - s'))‖) := fun i ↦ by
    have ht := h.norm_touches_le hs i
    have ht' := h.norm_touches_le hs' i
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h5 : ‖weight (touches (S i)) s - weight (touches (S i)) s'‖ ≤ k * y := by
      rw [← map_sub]
      exact norm_weight_touches_le (h.card_le i) hy0 hy
    rw [h.term_eq s, h.term_eq s']
    by_cases he : e ∈ S i
    · rw [ite_eq_left he]
      have h3 := (h.isLocalTerm i).norm_exp_neg_mul_map_sub_le ht ht'
      rw [h2] at h3
      refine (norm_weight_atSite_le e _).trans (h3.trans ?_)
      refine le_trans (mul_le_mul_of_nonneg_left h5 (by positivity)) ?_
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right he, zero_add, map_sub, (h.isLocalTerm i).weight_atSite_exp_neg_mul_map he,
        (h.isLocalTerm i).weight_atSite_exp_neg_mul_map he]
      have h3 := (h.isLocalTerm i).norm_exp_neg_mul_commutator_sub_le ht ht'
        (weight (atSite e) (weight (touches (S i)) s))
        (weight (atSite e) (weight (touches (S i)) s'))
      rw [h2, ← map_sub, ← map_sub] at h3
      refine h3.trans (add_le_add ?_ (le_of_eq (by rw [map_sub (weight (touches (S i)))])))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (norm_nonneg _)
      rw [map_sub]
      exact h5
  have h2 : ‖weight (atSite e) (∑ i, exp (-s) * V i (exp s) - ∑ i, exp (-s') * V i (exp s'))‖ ≤
      n * (2 * v * Real.exp 1 * (k * y)) + (4 * v * Real.exp 1 * (k * y) * (n * (1 / (2 * k))) +
        2 * v * Real.exp 1 * (n * y)) := by
    rw [← sum_sub_distrib, map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add (h.sum_ite_mem_le e (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_
      (by positivity)))
    · exact (sum_norm_weight_atSite_touches_le h.card_filter_le e s).trans
        (mul_le_mul_of_nonneg_left (hs.siteNorm_le e) (Nat.cast_nonneg n))
    · exact (sum_norm_weight_atSite_touches_le h.card_filter_le e _).trans
        (mul_le_mul_of_nonneg_left (hy e) (Nat.cast_nonneg n))
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hΔ.le)).trans (le_of_eq ?_)
  field_simp
  ring

theorem continuous_clusterMap (_h : IsClusterSystem ν V S Q v Δ n k) :
    Continuous (clusterMap ν V) := by
  refine (LinearMap.continuous_of_finiteDimensional _).comp (continuous_finsetSum _ fun i _ ↦ ?_)
  exact (exp_continuous.comp continuous_neg).mul
    ((V i).continuous_of_finiteDimensional.comp exp_continuous)

theorem isSmall_zero (_h : IsClusterSystem ν V S Q v Δ n k) :
    IsSmall Q (1 / (2 * k)) (0 : ClusterAlgebra E B) :=
  ⟨fun _ hl ↦ absurd rfl hl, rfl, fun e ↦ by
    have h1 : siteNorm e (0 : ClusterAlgebra E B) = 0 := by simp [siteNorm]
    rw [h1]
    positivity⟩

/-- **The equation of the connected amplitudes has a solution**, small at every site. -/
theorem exists_clusterMap_eq (h : IsClusterSystem ν V S Q v Δ n k) :
    ∃ s : ClusterAlgebra E B, IsSmall Q (1 / (2 * k)) s ∧ clusterMap ν V s = s := by
  have hv := h.zero_le
  have hΔ := h.gap_pos
  set F := clusterMap ν V with hF
  set r : ℝ := 1 / (2 * k) with hr
  set q : ℝ := 2 * (k + 2) * Real.exp 1 * n * v / Δ with hq
  have hr0 : 0 ≤ r := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hΔ).2 h.small
  set u : ℕ → ClusterAlgebra E B := fun m ↦ F^[m] 0 with hu
  have hus : ∀ m, u (m + 1) = F (u m) := fun m ↦ Function.iterate_succ_apply' F m 0
  have h1 : ∀ m, IsSmall Q r (u m) := fun m ↦ by
    induction m with
    | zero => exact h.isSmall_zero
    | succ m ih =>
      rw [hus]
      exact h.isSmall_clusterMap ih
  have h2 : ∀ m e, siteNorm e (u (m + 1) - u m) ≤ q ^ m * r := fun m ↦ by
    induction m with
    | zero =>
      intro e
      rw [pow_zero, one_mul, show u 0 = 0 from rfl, sub_zero]
      exact (h1 1).siteNorm_le e
    | succ m ih =>
      intro e
      rw [hus (m + 1), hus m]
      refine (h.siteNorm_clusterMap_sub_le (y := q ^ m * r) (hus m ▸ h1 (m + 1)) (h1 m)
        (by positivity) (fun e ↦ by rw [← hus m]; exact ih e) e).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  have h3 : ∀ m, dist (u m) (u (m + 1)) ≤ Fintype.card E * r * q ^ m := fun m ↦ by
    rw [dist_comm, dist_eq_norm]
    refine (norm_le_sum_siteNorm (by rw [sub_apply, (h1 _).apply_zero, (h1 _).apply_zero,
      sub_zero])).trans ((sum_le_sum fun e _ ↦ h2 m e).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq1 h3)
  refine ⟨s, ⟨?_, ?_, fun e ↦ ?_⟩, ?_⟩
  · exact h.isClosed_neutral.mem_of_tendsto hs (.of_forall fun m ↦ (h1 m).neutral)
  · exact tendsto_nhds_unique (((continuous_apply' 0).tendsto s).comp hs)
      (tendsto_const_nhds.congr fun m ↦ ((h1 m).apply_zero).symm)
  · exact le_of_tendsto (((continuous_siteNorm e).tendsto s).comp hs)
      (.of_forall fun m ↦ (h1 m).siteNorm_le e)
  · refine tendsto_nhds_unique (((h.continuous_clusterMap).tendsto s).comp hs) ?_
    exact ((Filter.tendsto_add_atTop_iff_nat 1).2 hs).congr hus

/-! ### The ground state and the gap -/

theorem apply_zero (h : IsClusterSystem ν V S Q v Δ n k) : ν 0 = 0 := by
  have h1 := h.add 0 ∅ (empty_subset _)
  have h2 : restrict (∅ᶜ : Finset E) (0 : E → B) = 0 := by
    funext e
    simp [restrict_apply]
  rw [restrict_empty, h2] at h1
  linarith

/-- The equation without the division by `ν`. -/
theorem weight_add_sum_eq (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (hF : clusterMap ν V s = s) :
    weight ν s + ∑ i, exp (-s) * V i (exp s) =
      ((∑ i, exp (-s) * V i (exp s)) 0) • (1 : ClusterAlgebra E B) := by
  have hΔ := h.gap_pos
  ext l
  rw [add_apply, weight_apply, smul_apply, one_apply]
  by_cases hl : l = 0
  · rw [hl, h.apply_zero, Complex.ofReal_zero, zero_mul, zero_add, ite_eq_left rfl, mul_one]
  rw [ite_eq_right hl, mul_zero]
  have h1 := congrFun hF l
  rw [clusterMap, weight_apply, ite_eq_right hl] at h1
  by_cases h2 : (∑ i, exp (-s) * V i (exp s)) l = 0
  · rw [h2, mul_zero] at h1
    rw [← h1, h2, mul_zero, add_zero]
  · have h3 := h.mul_size_le l (h.sum_mem_neutral hs.neutral l h2)
    have h4 : (ν l : ℂ) ≠ 0 := by
      have h5 := one_le_size hl
      exact Complex.ofReal_ne_zero.2 (by nlinarith)
    rw [← h1]
    push_cast
    field_simp
    ring

/-- **The transformed operator**: `H (exp s ⋆ χ) = exp s ⋆ (ν χ + W χ + E χ)`. -/
theorem weight_add_sum_exp_mul (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (hF : clusterMap ν V s = s) (χ : ClusterAlgebra E B) :
    weight ν (exp s * χ) + ∑ i, V i (exp s * χ) = exp s * (weight ν χ +
      ∑ i, (exp (-s) * V i (exp s * χ) - exp (-s) * V i (exp s) * χ) +
      ((∑ i, exp (-s) * V i (exp s)) 0) • χ) := by
  have h1 := h.weight_add_sum_eq hs hF
  have h2 : ∀ φ : ClusterAlgebra E B, exp s * (exp (-s) * φ) = φ := fun φ ↦ by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h3 : ((∑ i, exp (-s) * V i (exp s)) 0) • χ =
      (weight ν s + ∑ i, exp (-s) * V i (exp s)) * χ := by
    rw [h1, smul_mul_assoc, one_mul]
  have h4 : exp s * ∑ i, exp (-s) * V i (exp s * χ) = ∑ i, V i (exp s * χ) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ h2 _
  rw [h3, weight_mul h.add, weight_exp h.add, sum_sub_distrib, ← sum_mul, ← h4]
  ring

/-- **The ground state equation.** -/
theorem weight_add_sum_exp (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (hF : clusterMap ν V s = s) :
    weight ν (exp s) + ∑ i, V i (exp s) =
      ((∑ i, exp (-s) * V i (exp s)) 0) • exp s := by
  have h1 := h.weight_add_sum_exp_mul hs hF 1
  have h2 : weight ν (1 : ClusterAlgebra E B) = 0 := by
    ext l
    rw [weight_apply, one_apply, zero_apply]
    split_ifs with hl
    · rw [hl, h.apply_zero, Complex.ofReal_zero, zero_mul]
    · exact mul_zero _
  simp only [mul_one, sub_self, sum_const_zero, h2, add_zero, zero_add] at h1
  rw [h1, mul_smul_comm, mul_one]

/-- **The rest of the transformed operator is relatively bounded** by the number of excitations. -/
theorem norm_sum_sub_le (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (χ : ClusterAlgebra E B) :
    ‖∑ i, (exp (-s) * V i (exp s * χ) - exp (-s) * V i (exp s) * χ)‖ ≤
      2 * Real.exp 1 * n * v * ‖weight size χ‖ := by
  have hv := h.zero_le
  have h1 : ∀ i, ‖exp (-s) * V i (exp s * χ) - exp (-s) * V i (exp s) * χ‖ ≤
      2 * v * Real.exp 1 * ‖weight (touches (S i)) χ‖ := fun i ↦ by
    set χ' := weight (touches (S i)) χ with hχ'
    have hr : ∀ l, (χ - χ') l ≠ 0 → ∀ e ∈ S i, l e = 0 := fun l hl e he ↦ by
      by_contra h2
      refine hl ?_
      rw [sub_apply, hχ', weight_apply, touches, ite_eq_left ⟨e, he, h2⟩, Complex.ofReal_one,
        one_mul, sub_self]
    have h2 : V i (exp s * (χ - χ')) = (χ - χ') * V i (exp s) := by
      rw [mul_comm, (h.isLocalTerm i).mul _ _ hr]
    have h3 : exp (-s) * V i (exp s * χ) - exp (-s) * V i (exp s) * χ =
        exp (-s) * V i (exp s * χ') - exp (-s) * V i (exp s) * χ' := by
      have h4 : exp s * χ = exp s * (χ - χ') + exp s * χ' := by ring
      rw [h4, map_add, h2]
      ring
    have ht := h.norm_touches_le hs i
    have h5 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h6 := (h.isLocalTerm i).norm_exp_neg_mul_map_le ht χ'
    have h7 := (h.isLocalTerm i).norm_exp_neg_mul_map_le ht 1
    rw [h5] at h6 h7
    rw [mul_one, norm_one, mul_one, ← h.term_eq] at h7
    rw [← (h.isLocalTerm i).exp_neg_mul_map] at h6
    rw [h3]
    calc _ ≤ v * Real.exp 1 * ‖χ'‖ + v * Real.exp 1 * ‖χ'‖ :=
          (norm_sub_le _ _).trans (add_le_add h6 ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))))
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_norm_weight_touches_le h.card_filter_le χ)
    (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The gap.** An eigenvector `φ` of `ν + Σ_i V_i` with eigenvalue `z` is a multiple of the ground
state `exp s`, or `exp(-s) ⋆ φ` has a component `l ≠ 0` with
`ν(l) - θ |l| ≤ Re (z - E)`, `θ = 2 e n v`, `|l|` the number of excited sites of `l`. -/
theorem eq_smul_or_exists (h : IsClusterSystem ν V S Q v Δ n k) {s : ClusterAlgebra E B}
    (hs : IsSmall Q (1 / (2 * k)) s) (hF : clusterMap ν V s = s) {φ : ClusterAlgebra E B} {z : ℂ}
    (hφ : weight ν φ + ∑ i, V i φ = z • φ) :
    (∃ c : ℂ, φ = c • exp s) ∨ ∃ l ≠ 0, (exp (-s) * φ) l ≠ 0 ∧
      ν l - 2 * Real.exp 1 * n * v * size l ≤
        (z - (∑ i, exp (-s) * V i (exp s)) 0).re := by
  have hv := h.zero_le
  set E₀ := (∑ i, exp (-s) * V i (exp s)) 0 with hE₀
  set χ := exp (-s) * φ with hχ
  set θ := 2 * Real.exp 1 * n * v with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have h1 : ∀ φ : ClusterAlgebra E B, exp (-s) * (exp s * φ) = φ := fun φ ↦ by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have h2 : φ = exp s * χ := by
    rw [hχ, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  by_cases h3 : ∀ l ≠ 0, χ l = 0
  · refine Or.inl ⟨χ 0, ?_⟩
    have h4 : χ = χ 0 • (1 : ClusterAlgebra E B) := by
      ext l
      rw [smul_apply, one_apply]
      by_cases hl : l = 0
      · rw [hl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hl, mul_zero, h3 l hl]
    rw [h2]
    conv_lhs => rw [h4]
    rw [mul_smul_comm, mul_one]
  refine Or.inr ?_
  by_contra h4
  push Not at h4 h3
  set W := ∑ i, (exp (-s) * V i (exp s * χ) - exp (-s) * V i (exp s) * χ) with hW
  have h5 : weight ν χ + W + E₀ • χ = z • χ := by
    have h6 := h.weight_add_sum_exp_mul hs hF χ
    rw [← h2, hφ, h2, ← mul_smul_comm] at h6
    have h7 := congrArg (exp (-s) * ·) h6
    simp only [h1] at h7
    rw [h7, ← hE₀]
  -- the part of `χ` off the vacuum
  set χ' := χ - χ 0 • (1 : ClusterAlgebra E B) with hχ'
  have hχ'0 : χ' 0 = 0 := by
    rw [hχ', sub_apply, smul_apply, one_apply, ite_eq_left rfl, mul_one, sub_self]
  have hχ'l : ∀ l ≠ 0, χ' l = χ l := fun l hl ↦ by
    rw [hχ', sub_apply, smul_apply, one_apply, ite_eq_right hl, mul_zero, sub_zero]
  have h6 : W = ∑ i, (exp (-s) * V i (exp s * χ') - exp (-s) * V i (exp s) * χ') := by
    rw [hW]
    refine sum_congr rfl fun i _ ↦ ?_
    have h7 : χ = χ' + χ 0 • 1 := by rw [hχ', sub_add_cancel]
    conv_lhs => rw [h7]
    rw [mul_add, map_add, mul_add, mul_smul_comm, map_smul, mul_smul_comm, mul_one, mul_add,
      mul_smul_comm, mul_one]
    abel
  have h7 : ‖W‖ ≤ θ * ‖weight size χ'‖ := by
    rw [h6]
    exact h.norm_sum_sub_le hs χ'
  rw [norm_def, norm_weight size_nonneg, mul_sum] at h7
  have h8 : ∀ l, (z - E₀).re * ‖χ' l‖ ≥ ν l * ‖χ' l‖ - ‖W l‖ := fun l ↦ by
    by_cases hl : l = 0
    · rw [hl, hχ'0, norm_zero, mul_zero, mul_zero, zero_sub]
      exact neg_nonpos.2 (norm_nonneg _)
    have h9 := congrFun h5 l
    rw [add_apply, add_apply, weight_apply, smul_apply, smul_apply] at h9
    have h10 : W l = -(((ν l : ℂ) - (z - E₀)) * χ l) := by linear_combination h9
    rw [h10, norm_neg, norm_mul, hχ'l l hl]
    have h11 : ν l - (z - E₀).re ≤ ‖(ν l : ℂ) - (z - E₀)‖ := by
      refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
      rw [Complex.sub_re (ν l : ℂ), Complex.ofReal_re]
    nlinarith [norm_nonneg (χ l)]
  obtain ⟨l₀, hl₀, hχl₀⟩ := h3
  have h9 : ∑ l, (ν l - θ * size l - (z - E₀).re) * ‖χ' l‖ ≤ 0 := by
    have h10 : ∑ l, (ν l - θ * size l - (z - E₀).re) * ‖χ' l‖ ≤
        ∑ l, (‖W l‖ - θ * (size l * ‖χ' l‖)) :=
      sum_le_sum fun l _ ↦ by linarith [h8 l]
    rw [sum_sub_distrib] at h10
    linarith
  refine absurd h9 (not_le.2 ?_)
  refine sum_pos' (fun l _ ↦ ?_) ⟨l₀, mem_univ _, ?_⟩
  · by_cases hl : l = 0
    · rw [hl, hχ'0, norm_zero, mul_zero]
    · by_cases h10 : χ l = 0
      · rw [hχ'l l hl, h10, norm_zero, mul_zero]
      · exact mul_nonneg (by linarith [h4 l hl h10]) (norm_nonneg _)
  · rw [hχ'l l₀ hl₀]
    exact mul_pos (by linarith [h4 l₀ hl₀ hχl₀]) (norm_pos_iff.2 hχl₀)

end IsClusterSystem

end ClusterAlgebra

end LGT
