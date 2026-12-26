/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantConstraints
import LGTLean.Net.LocalNetPropagation
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Hamiltonian.NegativeFrequency

/-!
# Exponential clustering in a gapped ground state, with on-site terms of any size

Let `H = ∑_x D_x + ∑_k h_k` on finitely many sites with finitely many states, `D_x` on the site `x`
and `h_k` on the sites in `S k`, and let `v` bound the sum of `‖h_k‖` over the terms whose supports
meet that of a given term. Distances are measured by a function `d` of the sites that changes by at
most one within the support of a term. Let `B` be an operator on sites with `d = 0`, and `X` an
operator on the sites in `Z`, where `d ≥ r ≥ 1`.

* **Propagation** (`ManyBody.norm_lie_flow_le_exp_sub_one`): with `w = 2 e v`,
  `‖[X, e^{itH} B e^{-itH}]‖ ≤ 2 ‖X‖ ‖B‖ |Z| e^{-r} (e^{w |t|} - 1)`.
  The same with `X` that is not local, if it commutes with the terms near `B`
  (`ManyBody.norm_lie_flow_le_of_commute`).
* **Clustering** (`ManyBody.exists_clustering_onsite`): if `H` has a unique ground state `Φ`, with a
  gap `Δ`, then `|⟨B X⟩ - ⟨B⟩ ⟨X⟩| ≤ C (|Z| + 1) ‖X‖ ‖B‖ e^{-κ r}`, with `C` and `κ > 0` that
  depend on `Δ` and `v` only.
* **Clustering with a gap on a sector** (`ManyBody.exists_clustering_onsite_of_commute`): the same
  if only `H + Q` has the gap, for a matrix `Q` that commutes with `H` and with `B`, such as a
  penalty for the vectors outside of an invariant subspace. `Q` need not be local.

**The norms of the on-site terms, the numbers of sites and of states and the dimension do not
enter.** The first is the bound of `LGTLean/Net/GraphLiebRobinson.lean`, in the form that is needed
for the integral over all times; the second is QICLean's
`ManyBody.norm_centered_ground_correlation_le_gaussian`, the argument of Hastings and Koma. A
version without on-site terms is TNLean's `exists_open_square_connected_clustering`.

The file mentions no gauge theory and belongs in QICLean.

*Source.* Hastings and Koma, *Spectral gap and exponential decay of correlations*,
arXiv:math-ph/0507008, as formalized in QICLean.
-/

open Finset Matrix GaussianFilter
open LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Propagation -/

section Propagation

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V 𝒜} {D : V → 𝒜} {K : Type*} [Fintype K] {S : K → Finset V}
  {h : K → 𝒜} {v : ℝ} {d : V → ℕ}

/-- The distance of a term: the smallest value of `d` on its support. -/
def termDist (S : K → Finset V) (d : V → ℕ) (r : ℕ) (k : K) : ℕ :=
  if hk : (S k).Nonempty then (S k).inf' hk d else r

omit [Fintype V] [DecidableEq V] [Fintype K] in
theorem termDist_le {r : ℕ} {k : K} {x : V} (hx : x ∈ S k) : termDist S d r k ≤ d x := by
  rw [termDist, dite_eq_left ⟨x, hx⟩]
  exact Finset.inf'_le d hx

omit [Fintype V] [DecidableEq V] [Fintype K] in
theorem le_termDist_add_one (hd : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) {r : ℕ} {k : K} {x : V}
    (hx : x ∈ S k) : d x ≤ termDist S d r k + 1 := by
  rw [termDist, dite_eq_left ⟨x, hx⟩]
  obtain ⟨y, hy, h1⟩ := Finset.exists_mem_eq_inf' ⟨x, hx⟩ d
  rw [h1]
  exact hd k x hx y hy

omit [Fintype V] in
/-- The sum over the terms that meet a region is at most the sum over its sites of the sums over the
terms at a site. -/
theorem sum_filter_not_disjoint_le {f : K → ℝ} (hf : ∀ k, 0 ≤ f k) (Z : Finset V) :
    ∑ k with ¬Disjoint (S k) Z, f k ≤ ∑ z ∈ Z, ∑ k with z ∈ S k, f k := by
  classical
  rw [Finset.sum_comm' (t' := univ.filter fun k ↦ ¬Disjoint (S k) Z)
    (s' := fun k ↦ Z.filter fun z ↦ z ∈ S k) fun z k ↦ by
      simp only [mem_filter, mem_univ, true_and, not_disjoint_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, z, h2, h1⟩, fun ⟨h1, _⟩ ↦ h1⟩]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨z, h2, h3⟩ := not_disjoint_iff.1 (mem_filter.1 hk).2
  rw [sum_const, nsmul_eq_mul]
  refine le_mul_of_one_le_left (hf k) ?_
  exact_mod_cast card_pos.2 ⟨z, mem_filter.2 ⟨h3, h2⟩⟩

omit [Fintype V] in
/-- The same for the terms that meet a given one. -/
theorem sum_near_le_sum_sites {f : K → ℝ} (hf : ∀ k, 0 ≤ f k) (j : K) :
    ∑ k ∈ near S j, f k ≤ ∑ z ∈ S j, ∑ k with z ∈ S k, f k := by
  refine le_trans (le_of_eq (sum_congr (filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl))
    (sum_filter_not_disjoint_le hf (S j))
  rw [disjoint_comm]

private theorem norm_lie_flow_le_of_commute_aux (hD : ∀ x, D x ∈ 𝔄.region {x})
    (hDs : ∀ x, IsSelfAdjoint (D x)) (hh : ∀ k, h k ∈ 𝔄.region (S k))
    (hhs : ∀ k, IsSelfAdjoint (h k)) (hv0 : 0 < v) (hv : ∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v)
    (hd : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) {Y : Finset V} (hY : ∀ y ∈ Y, d y = 0) {r : ℕ}
    {N : Finset K} {m : ℝ} (hN : ∀ k ∈ N, ∃ x ∈ S k, r ≤ d x) (hNm : ∑ k ∈ N, ‖h k‖ ≤ m)
    {B X : 𝒜} (hB : B ∈ 𝔄.region Y) (hXB : ∀ t, Commute (flow (∑ x, D x) t X) B)
    (hXh : ∀ k ∉ N, ∀ t, Commute (h k) (flow (∑ x, D x) t X)) {t : ℝ} (ht : 0 ≤ t) :
    ‖⁅X, flow (∑ x, D x + ∑ k, h k) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * (m / v) * Real.exp (-r) * (Real.exp (2 * Real.exp 1 * v * t) - 1) := by
  classical
  set w : ℝ := 2 * Real.exp 1 * v with hw
  have hw0 : 0 < w := by positivity
  have hsum : ∑ x, D x + ∑ k, h k = ∑ x, D x + ∑ k ∈ Nᶜ, h k + ∑ k ∈ N, h k := by
    rw [add_assoc, Finset.sum_compl_add_sum]
  have hdisj {k : K} (hk : 1 ≤ termDist S d r k) : Disjoint (S k) Y :=
    disjoint_left.2 fun x h1 h2 ↦ by
      have h3 := termDist_le (d := d) (r := r) h1
      have h4 := hY x h2
      omega
  -- the commutator with one of these terms
  have hterm : ∀ k ∈ N, ∀ s, 0 ≤ s → ‖⁅h k, flow (∑ x, D x + ∑ k, h k) s B⁆‖ ≤
      2 * ‖h k‖ * ‖B‖ * (Real.exp (1 - r) * Real.exp (w * s)) := fun k hk s hs ↦ by
    have h1 := norm_lie_flow_le_of_graph (N := near S) (ρ := termDist S d r) (B := B) (v := v)
      (isSelfAdjoint_sum _ fun x _ ↦ hDs x) hhs
      (fun j k hk s ↦ 𝔄.commute_flow hD (by
        rw [mem_near, not_not] at hk
        exact hk.symm) (hh j) (hh k) s)
      (fun j k hk ↦ by
        obtain ⟨x, h2, h3⟩ := not_disjoint_iff.1 (mem_near.1 hk)
        exact (termDist_le h2).trans (le_termDist_add_one hd h3))
      (fun j hj s ↦ (𝔄.commute_flow hD (hdisj hj).symm (hh j) hB s).symm) hv k s
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    set m := termDist S d r k with hm
    have h2 : r ≤ m + 1 := by
      obtain ⟨z, h2, h3⟩ := hN k hk
      exact h3.trans (le_termDist_add_one hd h2)
    have h3 : 0 ≤ w * s := by positivity
    rw [abs_of_nonneg hs]
    calc (2 * v * s) ^ m / m.factorial = Real.exp (-m) * ((w * s) ^ m / m.factorial) := by
          have h4 : w * s = Real.exp 1 * (2 * v * s) := by rw [hw]; ring
          have h5 : Real.exp (-m) * Real.exp 1 ^ m = 1 := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            simp
          rw [h4, mul_pow (Real.exp 1), mul_div_assoc (Real.exp 1 ^ m), ← mul_assoc, h5, one_mul]
      _ ≤ _ := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.pow_div_factorial_le_exp _ h3 m)
            (by positivity) (Real.exp_pos _).le
          have : (r : ℝ) ≤ m + 1 := by exact_mod_cast h2
          linarith
  set A : ℝ := 2 * ‖B‖ * m * Real.exp (1 - r) with hA
  have hφ : ∀ s, HasDerivAt (fun s ↦ A / w * Real.exp (w * s)) (A * Real.exp (w * s)) s :=
    fun s ↦ by
      refine ((((hasDerivAt_id s).const_mul w).exp).const_mul (A / w)).congr_deriv ?_
      simp only [id, mul_one]
      field_simp
  have key := norm_lie_flow_le_add (D := ∑ x, D x) (R := ∑ k ∈ N, h k) (R' := ∑ k ∈ Nᶜ, h k)
    (A := X) (B := B) ((isSelfAdjoint_sum _ fun x _ ↦ hDs x).add
      (isSelfAdjoint_sum _ fun k _ ↦ hhs k)) (fun s ↦ Commute.sum_left _ _ _ fun k hk ↦
        hXh k (Finset.mem_compl.1 hk) s) hφ ht fun s hs ↦ by
    rw [← hsum]
    have h2 : ⁅∑ k ∈ N, h k, flow (∑ x, D x + ∑ k, h k) s B⁆ =
        ∑ k ∈ N, ⁅h k, flow (∑ x, D x + ∑ k, h k) s B⁆ := by
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ hterm k hk s hs.1).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hA]
    have h3 := mul_le_mul_of_nonneg_left hNm (by positivity :
      0 ≤ 2 * ‖B‖ * (Real.exp (1 - r) * Real.exp (w * s)))
    linarith
  rw [← hsum] at key
  refine key.trans (le_of_eq ?_)
  have h4 : ⁅flow (∑ x, D x) (-t) X, B⁆ = 0 := by
    rw [Ring.lie_def, (hXB (-t)).eq, sub_self]
  have h5 : Real.exp (1 - r) = Real.exp 1 * Real.exp (-r) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h4, norm_zero, zero_add, mul_zero, Real.exp_zero, hA, h5, hw]
  field_simp

/-- **Propagation for an observable that commutes with the terms near the source.** Let
`H = ∑_x D_x + ∑_k h_k` as in `ManyBody.norm_lie_flow_le_exp_sub_one`, with `d = 0` on the sites `Y`
of `B`. The operator `X` need **not** be local. Let its evolution under the on-site terms commute
with `B` and with every `h_k` for `k` not in `N`, and let every term in `N` have a site with
`d ≥ r`. If the sum of `‖h_k‖` over `N` is at most `m`, then
`‖[X, e^{itH} B e^{-itH}]‖ ≤ 2 ‖X‖ ‖B‖ (m / v) e^{-r} (e^{2 e v |t|} - 1)`. -/
theorem norm_lie_flow_le_of_commute (hD : ∀ x, D x ∈ 𝔄.region {x})
    (hDs : ∀ x, IsSelfAdjoint (D x)) (hh : ∀ k, h k ∈ 𝔄.region (S k))
    (hhs : ∀ k, IsSelfAdjoint (h k)) (hv0 : 0 < v) (hv : ∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v)
    (hd : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) {Y : Finset V} (hY : ∀ y ∈ Y, d y = 0) {r : ℕ}
    {N : Finset K} {m : ℝ} (hN : ∀ k ∈ N, ∃ x ∈ S k, r ≤ d x) (hNm : ∑ k ∈ N, ‖h k‖ ≤ m)
    {B X : 𝒜} (hB : B ∈ 𝔄.region Y) (hXB : ∀ t, Commute (flow (∑ x, D x) t X) B)
    (hXh : ∀ k ∉ N, ∀ t, Commute (h k) (flow (∑ x, D x) t X)) (t : ℝ) :
    ‖⁅X, flow (∑ x, D x + ∑ k, h k) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * (m / v) * Real.exp (-r) *
        (Real.exp (2 * Real.exp 1 * v * |t|) - 1) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact norm_lie_flow_le_of_commute_aux hD hDs hh hhs hv0 hv hd hY hN hNm hB hXB hXh ht
  · rw [abs_of_nonpos ht]
    have hf (s : ℝ) : flow (∑ x, -D x) s X = flow (∑ x, D x) (-s) X := by
      rw [Finset.sum_neg_distrib, ← flow_neg_generator]
    have h1 := norm_lie_flow_le_of_commute_aux (D := fun x ↦ -D x) (h := fun k ↦ -h k) (m := m)
      (X := X) (fun x ↦ neg_mem (hD x)) (fun x ↦ (hDs x).neg) (fun k ↦ neg_mem (hh k))
      (fun k ↦ (hhs k).neg) hv0 (fun j ↦ by simpa only [norm_neg] using hv j) hd hY hN
      (by simpa only [norm_neg] using hNm) hB (fun s ↦ by rw [hf]; exact hXB _)
      (fun k hk s ↦ by rw [hf]; exact (hXh k hk _).neg_left) (neg_nonneg.2 ht)
    rwa [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← neg_add, flow_neg_generator,
      neg_neg] at h1

/-- **Propagation with on-site terms of any size, for all times.** Let `H = ∑_x D_x + ∑_k h_k` with
self-adjoint terms, `D_x` on the site `x` and `h_k` on `S k`, let `v > 0` be at least the sum of
`‖h_k‖` over the terms that meet a given one, and let `d` change by at most one within the support
of a term. For `B` on sites with `d = 0` and `X` on sites `Z` with `d ≥ r ≥ 1`,
`‖[X, e^{itH} B e^{-itH}]‖ ≤ 2 ‖X‖ ‖B‖ |Z| e^{-r} (e^{2 e v |t|} - 1)`. -/
theorem norm_lie_flow_le_exp_sub_one (hD : ∀ x, D x ∈ 𝔄.region {x})
    (hDs : ∀ x, IsSelfAdjoint (D x)) (hh : ∀ k, h k ∈ 𝔄.region (S k))
    (hhs : ∀ k, IsSelfAdjoint (h k)) (hv0 : 0 < v) (hv : ∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v)
    (hd : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) {Y Z : Finset V} (hY : ∀ y ∈ Y, d y = 0) {r : ℕ}
    (hr : 1 ≤ r) (hZ : ∀ z ∈ Z, r ≤ d z) {B X : 𝒜} (hB : B ∈ 𝔄.region Y) (hX : X ∈ 𝔄.region Z)
    (t : ℝ) :
    ‖⁅X, flow (∑ x, D x + ∑ k, h k) t B⁆‖ ≤
      2 * ‖X‖ * ‖B‖ * Z.card * Real.exp (-r) * (Real.exp (2 * Real.exp 1 * v * |t|) - 1) := by
  classical
  have hZY : Disjoint Z Y := disjoint_left.2 fun x h1 h2 ↦ by
    have h3 := hZ x h1
    have h4 := hY x h2
    omega
  -- the terms that touch `Z`
  have hNv : ∑ k with ¬Disjoint (S k) Z, ‖h k‖ ≤ Z.card * v := by
    refine (sum_filter_not_disjoint_le (fun k ↦ norm_nonneg (h k)) Z).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z _ ↦ ?_
    rcases (univ.filter fun k ↦ z ∈ S k).eq_empty_or_nonempty with h2 | ⟨j, hj⟩
    · rw [h2, sum_empty]
      exact hv0.le
    · refine (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ norm_nonneg _).trans (hv j)
      exact mem_near.2 (not_disjoint_iff.2 ⟨z, (mem_filter.1 hj).2, (mem_filter.1 hk).2⟩)
  refine (norm_lie_flow_le_of_commute hD hDs hh hhs hv0 hv hd hY (r := r) (fun k hk ↦ ?_) hNv hB
    (fun s ↦ (𝔄.commute_flow hD hZY.symm hX hB s).symm) (fun k hk s ↦ 𝔄.commute_flow hD
      (by simpa using hk) hX (hh k) s) t).trans (le_of_eq ?_)
  · obtain ⟨z, h2, h3⟩ := not_disjoint_iff.1 (mem_filter.1 hk).2
    exact ⟨z, h2, hZ z h3⟩
  · rw [mul_div_assoc, div_self hv0.ne', mul_one]

end Propagation

/-! ### Clustering -/

/-- The numbers of the Gaussian filter, optimized: the bound of the correlation in
`ManyBody.norm_centered_ground_correlation_le_gaussian` for a commutator bounded by
`2 a e^{-ℓ} (e^{v |t|} - 1)`. The choice is that of TNLean's `SquareClustering.lean`. -/
theorem exists_gaussian_cost_le (Δ v : ℝ) (hΔ : 0 < Δ) (hv : 0 < v) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ a : ℝ, 0 ≤ a → ∀ ℓ : ℝ, 1 ≤ ℓ → ∃ p T : ℝ, 0 < p ∧ 0 < T ∧
      2 * Real.exp (-p / 2) + kernel (p / Δ ^ 2).toNNReal⁻¹ 0 *
        (2 * a * Real.exp (-ℓ) * v * Real.exp (v * T) +
          (2 / T) * Real.exp (-T ^ 2 / (2 * ((p / Δ ^ 2).toNNReal : ℝ)))) ≤
        C * (a + 1) * Real.exp (-κ * ℓ) := by
  obtain ⟨C, κ, hC, hκ, hrate⟩ := exists_gaussianFrequencyClusteringRate Δ v hΔ hv
  refine ⟨C, κ, hC, hκ, fun a ha ℓ hℓ ↦ ?_⟩
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  set T := ℓ / (2 * v) with hT
  have hT0 : 0 < T := by positivity
  have hs : (((T * Δ) / Δ ^ 2).toNNReal : ℝ) = T / Δ := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
  have ht : v * T = ℓ / 2 := by rw [hT]; field_simp
  have he : -(T * Δ) / 2 = -ℓ * Δ / (4 * v) := by rw [hT]; field_simp; ring
  have htail : -T ^ 2 / (2 * (T / Δ)) = -ℓ * Δ / (4 * v) := by rw [hT]; field_simp; ring
  have hk : kernel ((T * Δ) / Δ ^ 2).toNNReal⁻¹ 0 = Real.sqrt (ℓ / (4 * Real.pi * v * Δ)) := by
    rw [kernel_inv_zero_eq_sqrt, hs]
    congr 1
    rw [hT]
    field_simp
    ring
  have hi : 2 / T = 4 * v / ℓ := by rw [hT]; field_simp; ring
  have hex : 2 * a * Real.exp (-ℓ) * v * Real.exp (v * T) = 2 * a * v * Real.exp (-ℓ / 2) := by
    rw [ht, show -ℓ / 2 = -ℓ + ℓ / 2 by ring, Real.exp_add]
    ring
  refine ⟨T * Δ, T, by positivity, hT0, ?_⟩
  rw [hs, htail, he, hk, hex, hi]
  exact hrate a ha ℓ hℓ

section Matrices

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] {𝒳 : V → Type*}
  [∀ x, Fintype (𝒳 x)] [∀ x, DecidableEq (𝒳 x)] {S : K → Finset V}
  {D : V → Matrix (Config 𝒳) (Config 𝒳) ℂ} {h : K → Matrix (Config 𝒳) (Config 𝒳) ℂ}

/-- The bound of the propagation for matrices. -/
theorem norm_heisenberg_commutator_le_onsite (hD : ∀ x, D x ∈ supportedOperators 𝒳 {x})
    (hDs : ∀ x, (D x).IsHermitian) (hh : ∀ k, h k ∈ supportedOperators 𝒳 (S k))
    (hhs : ∀ k, (h k).IsHermitian) {v : ℝ} (hv0 : 0 < v) (hv : ∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v)
    {d : V → ℕ} (hd : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) {Y Z : Finset V}
    (hY : ∀ y ∈ Y, d y = 0) {r : ℕ} (hr : 1 ≤ r) (hZ : ∀ z ∈ Z, r ≤ d z)
    {B X : Matrix (Config 𝒳) (Config 𝒳) ℂ} (hB : B ∈ supportedOperators 𝒳 Y)
    (hX : X ∈ supportedOperators 𝒳 Z) (t : ℝ) :
    ‖heisenbergEvolution (∑ x, D x + ∑ k, h k) t B * X -
      X * heisenbergEvolution (∑ x, D x + ∑ k, h k) t B‖ ≤
        2 * ‖X‖ * ‖B‖ * Z.card * Real.exp (-r) *
          (Real.exp (2 * Real.exp 1 * v * |t|) - 1) := by
  have h1 := norm_lie_flow_le_exp_sub_one (𝔄 := matrixNet 𝒳) (D := D) (h := h) (S := S)
    (fun x ↦ mem_matrixNet_region.2 (hD x)) (fun x ↦ (hDs x).isSelfAdjoint)
    (fun k ↦ mem_matrixNet_region.2 (hh k)) (fun k ↦ (hhs k).isSelfAdjoint) hv0 hv hd hY hr hZ
    (mem_matrixNet_region.2 hB) (mem_matrixNet_region.2 hX) t
  have h2 : flow (∑ x, D x + ∑ k, h k) t B = heisenbergEvolution (∑ x, D x + ∑ k, h k) t B := rfl
  rwa [h2, Ring.lie_def, norm_sub_rev] at h1

end Matrices

/-- The covariance from a bound of the commutators, with the constants of
`ManyBody.exists_gaussian_cost_le`. -/
private theorem norm_covariance_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {E₀ Δ v a ℓ c : ℝ} (hΔ : 0 < Δ) (hv : 0 < v) (ha : 0 ≤ a) {p T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hc : 0 ≤ c)
    (hcost : 2 * Real.exp (-p / 2) + kernel (p / Δ ^ 2).toNNReal⁻¹ 0 *
        (2 * a * Real.exp (-ℓ) * v * Real.exp (v * T) +
          (2 / T) * Real.exp (-T ^ 2 / (2 * ((p / Δ ^ 2).toNNReal : ℝ)))) ≤ c)
    (hgap : IsGapped H E₀ Δ) {Φ : EuclideanSpace ℂ n}
    (hline : groundSpace H E₀ = Submodule.span ℂ {Φ}) (hΦ : ‖Φ‖ = 1) {B X : Matrix n n ℂ}
    (hLR : ∀ t, ‖heisenbergEvolution H t (centeredObservable Φ B) * X -
      X * heisenbergEvolution H t (centeredObservable Φ B)‖ ≤
        2 * ‖X‖ * ‖centeredObservable Φ B‖ * a * Real.exp (-ℓ) * (Real.exp (v * |t|) - 1)) :
    ‖⟪Φ, toEuclideanCLM (𝕜 := ℂ) (B * X) Φ⟫_ℂ -
      ⟪Φ, toEuclideanCLM (𝕜 := ℂ) B Φ⟫_ℂ * ⟪Φ, toEuclideanCLM (𝕜 := ℂ) X Φ⟫_ℂ‖ ≤
        2 * c * ‖B‖ * ‖X‖ := by
  have hΦ0 : Φ ≠ 0 := fun h ↦ by simp [h] at hΦ
  have h1 := norm_centered_ground_correlation_le_gaussian hp hΔ hT (by positivity) hv.le hH hgap
    hline (centeredObservable Φ B) X (inner_centeredObservable_eq_zero hΦ0 B) hLR
  have hcov := inner_centeredObservable_mul Φ B X
  simp only [hΦ, one_pow, Complex.ofReal_one, div_one] at hcov
  rw [← hcov]
  have hn := norm_centeredObservable_le hΦ0 B
  have h2 : ‖⟪Φ, toEuclideanCLM (𝕜 := ℂ) (centeredObservable Φ B * X) Φ⟫_ℂ‖ ≤
      ‖centeredObservable Φ B‖ * ‖X‖ * c := by
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcost (by positivity)))
    simp only [hΦ, one_pow, mul_one]
    ring
  refine h2.trans ?_
  calc _ ≤ (2 * ‖B‖) * ‖X‖ * c := by gcongr
    _ = _ := by ring

/-- **Exponential clustering with a further part of the Hamiltonian that commutes with the rest.**
For every `Δ > 0` and `v > 0` there are `C` and `κ > 0` such that: let `H = ∑_x D_x + ∑_k h_k` be a
Hermitian matrix of a system with finitely many sites and states, `D_x` on the site `x` and `h_k` on
`S k`, with `v` at least the sum of `‖h_k‖` over the terms that meet a given one. Let `Q` be a
Hermitian matrix that commutes with `H`, and let `H + Q` have a unique ground state `Φ`, `‖Φ‖ = 1`,
with the gap `Δ`. Let `d` change by at most one within the support of a term. For `B` on sites with
`d = 0` **that commutes with `Q`**, and `X` on sites `Z` with `d ≥ r ≥ 1`,
`|⟨B X⟩ - ⟨B⟩ ⟨X⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ r}` in the state `Φ`. Neither the locality nor the
norm of `Q` enters, and nothing else is asked of `X`. -/
theorem exists_clustering_onsite_of_commute {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
      {𝒳 : V → Type*} [∀ x, Fintype (𝒳 x)] [∀ x, DecidableEq (𝒳 x)]
      {S : K → Finset V} {D : V → Matrix (Config 𝒳) (Config 𝒳) ℂ}
      {h : K → Matrix (Config 𝒳) (Config 𝒳) ℂ} {Q : Matrix (Config 𝒳) (Config 𝒳) ℂ},
      (∀ x, D x ∈ supportedOperators 𝒳 {x}) →
      (∀ x, (D x).IsHermitian) → (∀ k, h k ∈ supportedOperators 𝒳 (S k)) →
      (∀ k, (h k).IsHermitian) → (∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v) → Q.IsHermitian →
      Commute (∑ x, D x + ∑ k, h k) Q →
      ∀ {E₀ : ℝ} {Φ : EuclideanSpace ℂ (Config 𝒳)}, IsGapped (∑ x, D x + ∑ k, h k + Q) E₀ Δ →
      groundSpace (∑ x, D x + ∑ k, h k + Q) E₀ = Submodule.span ℂ {Φ} → ‖Φ‖ = 1 →
      ∀ {d : V → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) →
      ∀ {Y Z : Finset V}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : Matrix (Config 𝒳) (Config 𝒳) ℂ}, B ∈ supportedOperators 𝒳 Y → Commute B Q →
        X ∈ supportedOperators 𝒳 Z →
        ‖⟪Φ, toEuclideanCLM (𝕜 := ℂ) (B * X) Φ⟫_ℂ -
          ⟪Φ, toEuclideanCLM (𝕜 := ℂ) B Φ⟫_ℂ * ⟪Φ, toEuclideanCLM (𝕜 := ℂ) X Φ⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ * r) := by
  have hw : 0 < 2 * Real.exp 1 * v := by positivity
  obtain ⟨C, κ, hC, hκ, hrate⟩ := exists_gaussian_cost_le Δ (2 * Real.exp 1 * v) hΔ hw
  refine ⟨2 * C, κ, by positivity, hκ, ?_⟩
  intro V K _ _ _ 𝒳 _ _ S D h Q hD hDs hh hhs hv hQ hHQ E₀ Φ hgap hline hΦ d hd Y Z hY r hr hZ B X
    hB hBQ hX
  obtain ⟨p, T, hp, hT, hcost⟩ := hrate Z.card (by positivity) r (by exact_mod_cast hr)
  have hB₀ : centeredObservable Φ B ∈ supportedOperators 𝒳 Y :=
    centeredObservable_mem Φ (S := (supportedOperators 𝒳 Y).toSubalgebra.toSubmodule)
      (one_mem (supportedOperators 𝒳 Y)) hB
  have hB₀Q : Commute (centeredObservable Φ B) Q :=
    hBQ.sub_left ((Commute.one_left Q).smul_left _)
  have hH : (∑ x, D x + ∑ k, h k).IsHermitian :=
    IsHermitian.add (isSelfAdjoint_sum _ fun x _ ↦ hDs x) (isSelfAdjoint_sum _ fun k _ ↦ hhs k)
  have hflow (t : ℝ) : heisenbergEvolution (∑ x, D x + ∑ k, h k + Q) t (centeredObservable Φ B) =
      heisenbergEvolution (∑ x, D x + ∑ k, h k) t (centeredObservable Φ B) :=
    SpectralFilter.hermitianUnitaryPath_add_conj hHQ hB₀Q t
  refine (norm_covariance_le (hH.add hQ) hΔ hw (by positivity) hp hT (by positivity) hcost hgap
    hline hΦ fun t ↦ ?_).trans (le_of_eq (by ring))
  rw [hflow]
  exact norm_heisenberg_commutator_le_onsite hD hDs hh hhs hv0 hv hd hY hr hZ hB₀ hX t

/-- **Exponential clustering with on-site terms of any size**: the case `Q = 0` of
`ManyBody.exists_clustering_onsite_of_commute`, for all operators. -/
theorem exists_clustering_onsite {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
      {𝒳 : V → Type*} [∀ x, Fintype (𝒳 x)] [∀ x, DecidableEq (𝒳 x)]
      {S : K → Finset V} {D : V → Matrix (Config 𝒳) (Config 𝒳) ℂ}
      {h : K → Matrix (Config 𝒳) (Config 𝒳) ℂ}, (∀ x, D x ∈ supportedOperators 𝒳 {x}) →
      (∀ x, (D x).IsHermitian) → (∀ k, h k ∈ supportedOperators 𝒳 (S k)) →
      (∀ k, (h k).IsHermitian) → (∀ j, ∑ k ∈ near S j, ‖h k‖ ≤ v) →
      ∀ {E₀ : ℝ} {Φ : EuclideanSpace ℂ (Config 𝒳)}, IsGapped (∑ x, D x + ∑ k, h k) E₀ Δ →
      groundSpace (∑ x, D x + ∑ k, h k) E₀ = Submodule.span ℂ {Φ} → ‖Φ‖ = 1 →
      ∀ {d : V → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) →
      ∀ {Y Z : Finset V}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : Matrix (Config 𝒳) (Config 𝒳) ℂ}, B ∈ supportedOperators 𝒳 Y →
        X ∈ supportedOperators 𝒳 Z →
        ‖⟪Φ, toEuclideanCLM (𝕜 := ℂ) (B * X) Φ⟫_ℂ -
          ⟪Φ, toEuclideanCLM (𝕜 := ℂ) B Φ⟫_ℂ * ⟪Φ, toEuclideanCLM (𝕜 := ℂ) X Φ⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ * r) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := exists_clustering_onsite_of_commute hΔ hv0
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro V K _ _ _ 𝒳 _ _ S D h hD hDs hh hhs hv E₀ Φ hgap hline hΦ d hd Y Z hY r hr hZ B X hB hX
  rw [← add_zero (∑ x, D x + ∑ k, h k)] at hgap hline
  exact H hD hDs hh hhs hv isHermitian_zero (Commute.zero_right _) hgap hline hΦ hd hY hr hZ hB
    (Commute.zero_right _) hX

end ManyBody
