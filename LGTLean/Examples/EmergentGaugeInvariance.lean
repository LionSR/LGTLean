/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDScreening
import LGTLean.Reduction.DiagonalPenalty

/-!
# Gauge invariance from a local penalty, uniformly in the volume

On a simulator in which gauge invariance is not fundamental the Hamiltonian contains errors that
violate Gauss' law, and a penalty for these violations. On the open hypercubic lattice in `d`
dimensions, with an integer charge `n_x` at every vertex and an integer flux `l_e` on every link,
let

`H_Γ = Σ_v D_v + Σ_k h_k + Σ_k η_k + Γ Σ_x w(G_x)`,  `G_x = div_x l - n_x - s_x`,

with arbitrary bounded on-site energies `D_v` of the charges and fluxes, gauge-invariant local terms
`h_k`, local errors `η_k`, static charges `s_x` and a bounded function `w ≥ 0` with integer values
and the only zero `w(0) = 0`, such as `min(n², K)`. Let `ψ` be a normalized state that obeys Gauss'
law. Then at every time `t ≥ 0`:

* **Gauss' law holds approximately**: the probability of `G_x ≠ 0` at a given vertex is at most
  `C (1 + t)^{2d+1}/Γ`, for arbitrary errors
  (`LGT.EmergentGauge.Simulator.IsBounded.norm_inner_violation_le`);
* **the local observables are those of the gauge theory**: if the errors have no matrix elements
  between configurations that obey Gauss' law, the mean value of a bounded operator `B` on at most
  `n` vertices and links differs from that for `Σ_v D_v + Σ_k h_k` by at most
  `C ‖B‖ (1 + t)^{2d+1}/Γ` (`LGT.EmergentGauge.Simulator.IsBounded.norm_inner_sub_ideal_le`).

The constants `C` (`LGT.EmergentGauge.Simulator.errorConst`) are explicit and **do not contain the
size of the lattice**. They contain the range and the norms of the terms, the number of terms at a
vertex or link, `n`, and a bound `δ` of the commutators of the errors with the on-site energies.

If the errors have matrix elements within Gauss' law, the effective theory contains them, in the
average over the evolution of the penalty, which commutes with `Σ_x w(G_x)`
(`ManyBody.LocalNet.IsPenaltySystem.norm_inner_sub_effective_le`).

The penalty `Σ_x G_x²` is that of E. Zohar, J. I. Cirac and B. Reznik, arXiv:1503.02312, `eq:HG`
(lines 1749–1760), where the effective theory is derived in perturbation theory. For the penalty
`Σ_x c_x G_x` with suitable coefficients J. C. Halimeh, H. Lang, J. Mildenberger, Z. Jiang and
P. Hauke, arXiv:2007.00668, obtain from the theorem of arXiv:1509.05386 that violations of Gauss'
law are of the order `1/Γ` for times exponentially long in `Γ` and independently of the volume. Here
the penalty is that of arXiv:1503.02312, the proof is elementary and formal, and the constants are
explicit, but only the first order in `1/Γ` is done and the times are bounded by `Γ^{1/(2d+1)}`. The
plaquettes that arise from `η_k` in second order, of the size `ε²/Γ`, act on longer times than that
and are not seen by these statements; see `LGTLean/Reduction/GaussPenaltyBound.lean`. The constants
are not optimized.

A concrete theory is in `LGTLean/Examples/EmergentLatticeQED.lean`.

## Main definitions

* `LGT.EmergentGauge.gaussDefect` — the violation `G_x` of Gauss' law.
* `LGT.EmergentGauge.Simulator` — **a lattice gauge theory on an imperfect simulator**.
* `LGT.EmergentGauge.Simulator.noisy`, `LGT.EmergentGauge.Simulator.ideal` — the Hamiltonians.

## Main results

* `LGT.EmergentGauge.Simulator.IsBounded.norm_inner_sub_ideal_le` — **gauge invariance from a local
  penalty, uniformly in the volume**.
* `LGT.EmergentGauge.Simulator.IsBounded.norm_inner_violation_le` — **Gauss' law under a local
  penalty**.
-/

open Finset ManyBody
open scoped lp Real InnerProductSpace

noncomputable section

namespace LGT

namespace EmergentGauge

open FluxTail

/-! ### The geometry -/

section Geometry

variable {L d : ℕ}

/-- The sites of the net: the vertices and the links of the open hypercubic lattice. -/
abbrev Site (L d : ℕ) : Type := (Fin d → Fin L) ⊕ HypercubicOpenLink L d

/-- The position of a vertex, and the base point of a link. -/
def pos : Site L d → Fin d → Fin L :=
  Sum.elim id (hypercubicOpen L d).src

/-- The distance `Σ_i |x_i - y_i|` of the positions. -/
def siteDist (u v : Site L d) : ℕ := sumDist (pos u) (pos v)

theorem siteDist_self (u : Site L d) : siteDist u u = 0 := sumDist_self _

theorem siteDist_comm (u v : Site L d) : siteDist u v = siteDist v u := sumDist_comm _ _

theorem siteDist_triangle (u v w : Site L d) : siteDist u w ≤ siteDist u v + siteDist v w := by
  rw [siteDist, siteDist, siteDist, sumDist, sumDist, sumDist, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by omega

/-- The number of vertices and links at a distance of at most `R`. -/
theorem card_filter_siteDist_le (u : Site L d) (R : ℕ) :
    (univ.filter fun v ↦ siteDist u v ≤ R).card ≤ (d + 1) * (2 * R + 1) ^ d := by
  have h1 : (univ.filter fun v : Site L d ↦ siteDist u v ≤ R) ⊆
      (univ.filter fun y ↦ sumDist (pos u) y ≤ R).disjSum
        (univ.filter fun e : HypercubicOpenLink L d ↦
          sumDist (pos u) ((hypercubicOpen L d).src e) ≤ R) := fun v hv ↦ by
    have h2 := (mem_filter.1 hv).2
    rcases v with v | e
    · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h2⟩)
    · exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h2⟩)
  have h3 : (univ.filter fun e : HypercubicOpenLink L d ↦
      sumDist (pos u) ((hypercubicOpen L d).src e) ≤ R).card ≤ (2 * R + 1) ^ d * d := by
    refine (card_le_card_of_injOn (fun e ↦ e.1)
      (t := (univ.filter fun y ↦ sumDist (pos u) y ≤ R) ×ˢ (univ : Finset (Fin d)))
        (fun e he ↦ ?_) Subtype.val_injective.injOn).trans ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 he)).2⟩,
        mem_univ _⟩)
    · rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right d (card_filter_sumDist_le _ _)
  refine (card_le_card h1).trans ?_
  rw [card_disjSum]
  have h4 := card_filter_sumDist_le (pos u) R
  linarith

/-- The vertices and links at a distance of at most `R` from a set. -/
def thicken (R : ℕ) (Y : Finset (Site L d)) : Finset (Site L d) :=
  univ.filter fun v ↦ ∃ u ∈ Y, siteDist u v ≤ R

theorem mem_thicken {R : ℕ} {Y : Finset (Site L d)} {v : Site L d} :
    v ∈ thicken R Y ↔ ∃ u ∈ Y, siteDist u v ≤ R := by simp [thicken]

theorem subset_thicken (R : ℕ) (Y : Finset (Site L d)) : Y ⊆ thicken R Y := fun v hv ↦
  mem_thicken.2 ⟨v, hv, by rw [siteDist_self]; exact Nat.zero_le _⟩

theorem card_thicken_le (R : ℕ) (Y : Finset (Site L d)) :
    (thicken R Y).card ≤ Y.card * ((d + 1) * (2 * R + 1) ^ d) := by
  classical
  have h1 : thicken R Y ⊆ Y.biUnion fun u ↦ univ.filter fun v ↦ siteDist u v ≤ R := fun v hv ↦ by
    obtain ⟨u, hu, h⟩ := mem_thicken.1 hv
    exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, h⟩⟩
  exact (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun u _ ↦
    card_filter_siteDist_le u R)

/-- The vertex `x` and the links that end at `x`: the support of Gauss' law at `x`. -/
def star (x : Fin d → Fin L) : Finset (Site L d) :=
  univ.filter fun v ↦ v = Sum.inl x ∨
    ∃ e, v = Sum.inr e ∧ ((hypercubicOpen L d).src e = x ∨ (hypercubicOpen L d).dst e = x)

theorem siteDist_le_of_mem_star {x : Fin d → Fin L} {v : Site L d} (hv : v ∈ star x) :
    siteDist v (Sum.inl x) ≤ 1 := by
  rcases (mem_filter.1 hv).2 with rfl | ⟨e, rfl, he | he⟩
  · rw [siteDist_self]
    exact Nat.zero_le _
  · change sumDist ((hypercubicOpen L d).src e) x ≤ 1
    rw [he, sumDist_self]
    exact Nat.zero_le _
  · have h1 := (sumDist_step x e).1
    rw [he, sumDist_self] at h1
    exact h1

/-- The support of Gauss' law at a vertex that meets a region is contained in its
neighbourhood. -/
theorem star_subset_thicken {x : Fin d → Fin L} {Y : Finset (Site L d)}
    (h : ¬Disjoint (star x) Y) : star x ⊆ thicken 2 Y := fun v hv ↦ by
  obtain ⟨u, hu, huY⟩ := not_disjoint_iff.1 h
  refine mem_thicken.2 ⟨u, huY, (siteDist_triangle u (Sum.inl x) v).trans ?_⟩
  have h1 := siteDist_le_of_mem_star hu
  have h2 := siteDist_le_of_mem_star hv
  rw [siteDist_comm] at h2
  omega

variable {K : Type*} [Fintype K] {S₀ : K → Finset (Site L d)} {ρ m : ℕ}

/-- The number of supports that come close to a region. -/
theorem card_filter_near_le (hm : ∀ v, (univ.filter fun k ↦ v ∈ S₀ k).card ≤ m) (R : ℕ)
    (Y : Finset (Site L d)) :
    (univ.filter fun k ↦ ∃ v ∈ S₀ k, ∃ u ∈ Y, siteDist u v ≤ R).card ≤
      Y.card * ((d + 1) * (2 * R + 1) ^ d) * m := by
  classical
  have h1 : (univ.filter fun k ↦ ∃ v ∈ S₀ k, ∃ u ∈ Y, siteDist u v ≤ R) ⊆
      (thicken R Y).biUnion fun v ↦ univ.filter fun k ↦ v ∈ S₀ k := fun k hk ↦ by
    obtain ⟨v, hv, h⟩ := (mem_filter.1 hk).2
    exact mem_biUnion.2 ⟨v, mem_thicken.2 h, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  exact (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun v _ ↦ hm v).trans
    (Nat.mul_le_mul_right m (card_thicken_le R Y)))

/-- The diameter of a neighbourhood. -/
theorem siteDist_le_of_mem_thicken {Y : Finset (Site L d)}
    (hρ : ∀ u ∈ Y, ∀ v ∈ Y, siteDist u v ≤ ρ) {u v : Site L d} (hu : u ∈ thicken 2 Y)
    (hv : v ∈ thicken 2 Y) : siteDist u v ≤ ρ + 4 := by
  obtain ⟨u', hu', h1⟩ := mem_thicken.1 hu
  obtain ⟨v', hv', h2⟩ := mem_thicken.1 hv
  have h3 := siteDist_triangle u u' v
  have h4 := siteDist_triangle u' v' v
  have h5 := hρ u' hu' v' hv'
  rw [siteDist_comm] at h1
  omega

/-- The number of supports that meet the neighbourhood of a support. -/
theorem card_near_thicken_le (hρ : ∀ k, ∀ u ∈ S₀ k, ∀ v ∈ S₀ k, siteDist u v ≤ ρ)
    (hm : ∀ v, (univ.filter fun k ↦ v ∈ S₀ k).card ≤ m) (k : K) :
    (near (fun k ↦ thicken 2 (S₀ k)) k).card ≤
      (d + 1) * (2 * ρ + 1) ^ d * ((d + 1) * 9 ^ d) * m := by
  have h1 : near (fun k ↦ thicken 2 (S₀ k)) k ⊆
      univ.filter fun j ↦ ∃ v ∈ S₀ j, ∃ u ∈ S₀ k, siteDist u v ≤ 4 := fun j hj ↦ by
    obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 (mem_near.1 hj)
    obtain ⟨u, hu, h1⟩ := mem_thicken.1 hw
    obtain ⟨v, hv, h2⟩ := mem_thicken.1 hw'
    refine mem_filter.2 ⟨mem_univ _, v, hv, u, hu, (siteDist_triangle u w v).trans ?_⟩
    rw [siteDist_comm] at h2
    omega
  refine (card_le_card h1).trans ((card_filter_near_le hm 4 (S₀ k)).trans ?_)
  refine Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ ?_)
  rcases (S₀ k).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  · exact (card_le_card fun v hv ↦ mem_filter.2 ⟨mem_univ _, hρ k u hu v hv⟩).trans
      (card_filter_siteDist_le u ρ)

/-- **The polynomial growth**: the number of terms reached from a region in fewer than `r` steps. -/
theorem card_ball_thicken_le [DecidableEq K]
    (hρ : ∀ k, ∀ u ∈ S₀ k, ∀ v ∈ S₀ k, siteDist u v ≤ ρ)
    (hm : ∀ v, (univ.filter fun k ↦ v ∈ S₀ k).card ≤ m) (Z : Finset (Site L d)) (r : ℕ) :
    ((ball (fun k ↦ thicken 2 (S₀ k)) Z r).card : ℝ) ≤
      Z.card * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m * (1 + r) ^ d := by
  classical
  -- the empty supports are never reached
  have h1 : ball (fun k ↦ thicken 2 (S₀ k)) Z r ⊆
      univ.filter fun k ↦ ∃ v ∈ S₀ k, ∃ u ∈ Z, siteDist u v ≤ (ρ + 4) * r := fun k hk ↦ by
    have h2 : (thicken 2 (S₀ k)).Nonempty := by
      obtain ⟨r', -, h3⟩ := mem_ball.1 hk
      cases r' with
      | zero => exact (not_disjoint_iff.1 (mem_reach_zero.1 h3)).imp fun _ h ↦ h.1
      | succ r' =>
        obtain ⟨j, -, h4⟩ := mem_reach_succ.1 h3
        exact (not_disjoint_iff.1 (mem_near.1 h4)).imp fun _ h ↦ h.2
    obtain ⟨w, hw⟩ := h2
    obtain ⟨v, hv, -⟩ := mem_thicken.1 hw
    obtain ⟨u, hu, hle⟩ := exists_le_of_mem_ball siteDist_triangle (c := ρ + 4)
      (fun k v hv w hw ↦ siteDist_le_of_mem_thicken (hρ k) hv hw) hk (subset_thicken 2 _ hv)
    exact mem_filter.2 ⟨mem_univ _, v, hv, u, hu, by rwa [siteDist_comm]⟩
  have h2 := (card_le_card h1).trans (card_filter_near_le hm _ Z)
  have h3 : 2 * ((ρ + 4) * r) + 1 ≤ (2 * (ρ + 4) + 1) * (1 + r) := by nlinarith
  have h4 : (ball (fun k ↦ thicken 2 (S₀ k)) Z r).card ≤
      Z.card * ((d + 1) * ((2 * (ρ + 4) + 1) * (1 + r)) ^ d) * m :=
    h2.trans (Nat.mul_le_mul_right m (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h3 d))))
  have h5 : ((ball (fun k ↦ thicken 2 (S₀ k)) Z r).card : ℝ) ≤
      Z.card * ((d + 1) * ((2 * (ρ + 4) + 1) * (1 + r)) ^ d) * m := by exact_mod_cast h4
  refine h5.trans_eq ?_
  rw [mul_pow]
  ring

end Geometry

/-! ### Gauss' law and the penalty -/

section Theory

variable {L d : ℕ}

/-- **The net of the bounded operators on the vertices and links**, on `ℓ²` of the configurations of
an integer charge at every vertex and an integer flux on every link. -/
abbrev net (L d : ℕ) : LocalNet ℂ (Site L d)
    (ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ)) :=
  linkNet (Site L d) ℤ

/-- **The violation of Gauss' law** at the vertex `x`: `div_x l - n_x - s_x`, with the static
charges `s`. -/
def gaussDefect (s : (Fin d → Fin L) → ℤ) (l : Site L d → ℤ) (x : Fin d → Fin L) : ℤ :=
  (hypercubicOpen L d).divergence (fun e ↦ l (.inr e)) x - l (.inl x) - s x

theorem gaussDefect_congr (s : (Fin d → Fin L) → ℤ) {l l' : Site L d → ℤ} {x : Fin d → Fin L}
    (h : ∀ v ∈ star x, l v = l' v) : gaussDefect s l x = gaussDefect s l' x := by
  have h1 : ∀ e : HypercubicOpenLink L d, (hypercubicOpen L d).src e = x →
      l (.inr e) = l' (.inr e) := fun e he ↦
    h _ (mem_filter.2 ⟨mem_univ _, Or.inr ⟨e, rfl, Or.inl he⟩⟩)
  have h2 : ∀ e : HypercubicOpenLink L d, (hypercubicOpen L d).dst e = x →
      l (.inr e) = l' (.inr e) := fun e he ↦
    h _ (mem_filter.2 ⟨mem_univ _, Or.inr ⟨e, rfl, Or.inr he⟩⟩)
  rw [gaussDefect, gaussDefect, h (.inl x) (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩),
    Lattice.divergence, Lattice.divergence]
  congr 3
  · exact sum_congr rfl fun e _ ↦ by
      split_ifs with he
      exacts [h1 e he, rfl]
  · exact sum_congr rfl fun e _ ↦ by
      split_ifs with he
      exacts [h2 e he, rfl]

/-- **A penalty for the violation of Gauss' law**: a bounded function with integer values that is
positive except at zero, such as `min(n², K)`. On a simulator with finitely many levels `n²` is of
this kind. -/
structure Penalty where
  /-- the penalty for the violation `n` -/
  toFun : ℤ → ℤ
  /-- a bound -/
  bound : ℝ
  abs_le : ∀ n, |(toFun n : ℝ)| ≤ bound
  nonneg : ∀ n, 0 ≤ toFun n
  eq_zero_iff : ∀ n, toFun n = 0 ↔ n = 0

/-- The penalty `min(n², K)`. -/
def Penalty.sq (K : ℕ) (hK : 0 < K) : Penalty where
  toFun n := min (n ^ 2) K
  bound := K
  abs_le n := by
    have h1 : 0 ≤ min (n ^ 2) (K : ℤ) := le_min (sq_nonneg n) (Int.natCast_nonneg K)
    rw [abs_of_nonneg (by exact_mod_cast h1)]
    have h2 : min (n ^ 2) (K : ℤ) ≤ K := min_le_right _ _
    exact_mod_cast h2
  nonneg n := le_min (sq_nonneg n) (Int.natCast_nonneg K)
  eq_zero_iff n := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rcases min_choice (n ^ 2) (K : ℤ) with h1 | h1
    · rw [h1] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 h
    · omega

/-- The penalty term `w(G_x)` at the vertex `x`. -/
def Penalty.term (w : Penalty) (s : (Fin d → Fin L) → ℤ) (x : Fin d → Fin L) :
    ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ) :=
  mulOp (fun l ↦ (w.toFun (gaussDefect s l x) : ℝ)) w.bound fun _ ↦ w.abs_le _

/-- **The projection onto the violation of Gauss' law** at the vertex `x`. -/
def violation (s : (Fin d → Fin L) → ℤ) (x : Fin d → Fin L) :
    ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ) :=
  mulOp (fun l ↦ if gaussDefect s l x = 0 then 0 else 1) 1 fun l ↦ by split_ifs <;> simp

variable (L d) in
/-- **A lattice gauge theory on an imperfect simulator**, on the open hypercubic lattice: on-site
energies of the charges and fluxes, gauge-invariant local terms, and local errors that violate
Gauss' law. The matter is given by an integer charge at every vertex; hard-core particles and links
with finitely many fluxes are contained as terms that do not leave the corresponding levels. -/
structure Simulator (K : Type*) where
  /-- the static charges -/
  charge : (Fin d → Fin L) → ℤ
  /-- the energy of a charge or of a flux -/
  onSite : Site L d → ℤ → ℝ
  /-- bounds of the on-site energies, which do not enter the results -/
  onSiteBound : Site L d → ℝ
  abs_onSite_le : ∀ v n, |onSite v n| ≤ onSiteBound v
  /-- the vertices and links of a term and its error -/
  support : K → Finset (Site L d)
  /-- the terms of the gauge theory -/
  term : (net L d).Interaction support
  /-- the errors -/
  error : (net L d).Interaction support
  isSelfAdjoint_term : ∀ k, IsSelfAdjoint (term.term k)
  isSelfAdjoint_error : ∀ k, IsSelfAdjoint (error.term k)
  /-- the terms of the gauge theory do not change the violation of Gauss' law -/
  gaugeInvariant : ∀ k l l', kernel (term.term k) l l' ≠ 0 →
    gaussDefect charge l = gaussDefect charge l'

namespace Simulator

variable {K : Type*} [Fintype K] (𝒮 : Simulator L d K)

/-- The on-site energy. -/
def onSiteEnergy : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ) :=
  ∑ v, mulOp (fun l ↦ 𝒮.onSite v (l v)) (𝒮.onSiteBound v) fun _ ↦ 𝒮.abs_onSite_le v _

/-- **The Hamiltonian of the gauge theory**, without errors. -/
def ideal : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ) :=
  𝒮.onSiteEnergy + 𝒮.term.hamiltonian

/-- **The Hamiltonian of the simulator**, with the errors and the penalty `Γ Σ_x w(G_x)`. -/
def noisy (w : Penalty) (Γ : ℝ) : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ) :=
  𝒮.onSiteEnergy + 𝒮.term.hamiltonian + 𝒮.error.hamiltonian + (Γ : ℂ) • ∑ x, w.term 𝒮.charge x

/-- **The states that obey Gauss' law** with the static charges. -/
def IsPhysical (ψ : ℓ²(Site L d → ℤ, ℂ)) : Prop :=
  ∀ l, (∃ x, gaussDefect 𝒮.charge l x ≠ 0) → ψ l = 0

/-- **Uniform bounds of a simulator**: the range `ρ` of the terms, the number `m` of terms at a
vertex or link, the norms `J` and `ε` of the terms and of the errors, and the energy `δ` that an
error transfers to the on-site terms. -/
structure IsBounded (ρ m : ℕ) (J ε δ : ℝ) : Prop where
  siteDist_le : ∀ k, ∀ u ∈ 𝒮.support k, ∀ v ∈ 𝒮.support k, siteDist u v ≤ ρ
  card_le : ∀ v, (univ.filter fun k ↦ v ∈ 𝒮.support k).card ≤ m
  nonneg_term : 0 ≤ J
  nonneg_error : 0 ≤ ε
  nonneg_transfer : 0 ≤ δ
  norm_term_le : ∀ k, ‖𝒮.term.term k‖ ≤ J
  norm_error_le : ∀ k, ‖𝒮.error.term k‖ ≤ ε
  norm_lie_onSite_le : ∀ k, ‖⁅𝒮.onSiteEnergy, 𝒮.error.term k⁆‖ ≤ δ

/-- The terms with the neighbourhood of their supports. -/
def wideTerm : (net L d).Interaction fun k ↦ thicken 2 (𝒮.support k) where
  term := 𝒮.term.term
  mem k := (net L d).mono (subset_thicken 2 _) (𝒮.term.mem k)

/-- The errors with the neighbourhood of their supports. -/
def wideError : (net L d).Interaction fun k ↦ thicken 2 (𝒮.support k) where
  term := 𝒮.error.term
  mem k := (net L d).mono (subset_thicken 2 _) (𝒮.error.mem k)

variable {𝒮} {ρ m : ℕ} {J ε δ : ℝ}

theorem IsBounded.isPenaltySystem (h𝒮 : 𝒮.IsBounded ρ m J ε δ) (w : Penalty) :
    LocalNet.IsPenaltySystem (net L d)
      (fun v ↦ mulOp (fun l ↦ 𝒮.onSite v (l v)) (𝒮.onSiteBound v) fun _ ↦ 𝒮.abs_onSite_le v _)
      𝒮.wideTerm 𝒮.wideError (w.term 𝒮.charge) star 𝒮.support J ε δ
      ((d + 1) * (2 * ρ + 1) ^ d * ((d + 1) * 9 ^ d) * m) :=
  FluxTail.isPenaltySystem (c := FluxConfig.pi (Site L d) ℤ) (D := fun v l ↦ 𝒮.onSite v (l v))
    (w := fun x l ↦ w.toFun (gaussDefect 𝒮.charge l x)) (CW := fun _ ↦ w.bound)
    (hw := fun _ _ ↦ w.abs_le _)
    (fun v l l' h ↦ congrArg (𝒮.onSite v) h)
    (fun x l l' h ↦ congrArg w.toFun (gaussDefect_congr 𝒮.charge h))
    𝒮.isSelfAdjoint_term 𝒮.isSelfAdjoint_error
    (fun k x ↦ (commute_mulOp_of_kernel _ fun l l' hl ↦ by
      rw [𝒮.gaugeInvariant k l l' hl]).symm)
    𝒮.error.mem (fun k ↦ subset_thicken 2 _) (fun k x hx ↦ star_subset_thicken hx)
    h𝒮.norm_term_le h𝒮.norm_error_le h𝒮.norm_lie_onSite_le
    (card_near_thicken_le h𝒮.siteDist_le h𝒮.card_le)

omit [Fintype K] in
/-- A configuration that obeys Gauss' law is a state that obeys Gauss' law. -/
theorem isPhysical_single {l : Site L d → ℤ} (hl : gaussDefect 𝒮.charge l = 0) (a : ℂ) :
    𝒮.IsPhysical (lp.single 2 l a) := fun l' ⟨x, hx⟩ ↦
  lp.single_apply_ne _ _ _ fun h ↦ hx (by rw [h, hl]; rfl)

omit [Fintype K] in
theorem isPhysical_iff (w : Penalty) {ψ : ℓ²(Site L d → ℤ, ℂ)} :
    𝒮.IsPhysical ψ ↔ (∑ x, w.term 𝒮.charge x) ψ = 0 := by
  rw [IsPhysical]
  refine Iff.trans ?_ (sum_penalty_apply_eq_zero_iff
    (w := fun x l ↦ w.toFun (gaussDefect 𝒮.charge l x)) (CW := fun _ ↦ w.bound)
      (hw := fun _ _ ↦ w.abs_le _) fun _ _ ↦ w.nonneg _).symm
  simp only [ne_eq, w.eq_zero_iff]

omit [Fintype K] in
theorem IsPhysical.penalty_apply (w : Penalty) {ψ : ℓ²(Site L d → ℤ, ℂ)} (hψ : 𝒮.IsPhysical ψ)
    (x : Fin d → Fin L) : w.term 𝒮.charge x ψ = 0 :=
  (mulOp_apply_eq_zero_iff _).2 fun l hl ↦ hψ l ⟨x, fun h ↦ hl (by
    rw [(w.eq_zero_iff _).2 h, Int.cast_zero])⟩

variable (d) in
/-- **The constant of the error.** It depends on the dimension `d`, the range `ρ` of the terms, the
number `m` of terms at a vertex or link, the number `n` of vertices and links of the observable, and
the bounds `J`, `ε` and `δ`. It vanishes for `ε = δ = 0`. -/
def errorConst (ρ m n : ℕ) (J ε δ : ℝ) : ℝ :=
  LocalNet.IsPenaltySystem.errorConst J ε δ ((d + 1) * (2 * ρ + 1) ^ d * ((d + 1) * 9 ^ d) * m) d
    (n * ((d + 1) * 5 ^ d) * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m)

omit [Fintype K] in
private theorem growth [Fintype K] [DecidableEq K] (h𝒮 : 𝒮.IsBounded ρ m J ε δ)
    {Y : Finset (Site L d)} {n : ℕ} (hY : Y.card ≤ n) (r : ℕ) :
    ((ball (fun k ↦ thicken 2 (𝒮.support k)) (thicken 2 Y) r).card : ℝ) ≤
      n * ((d + 1) * 5 ^ d) * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m * (1 + r) ^ d := by
  refine (card_ball_thicken_le h𝒮.siteDist_le h𝒮.card_le (thicken 2 Y) r).trans ?_
  have h1 : ((thicken 2 Y).card : ℝ) ≤ n * ((d + 1) * 5 ^ d) := by
    exact_mod_cast (card_thicken_le 2 Y).trans (Nat.mul_le_mul_right _ hY)
  gcongr

/-- **Gauge invariance from a local penalty, uniformly in the volume.** Let the errors of the
simulator have no matrix elements between configurations that obey Gauss' law, and let `ψ` be a
normalized state that obeys Gauss' law. For every bounded operator `B` on at most `n` vertices and
links and every time `t ≥ 0` the mean value in the state of the simulator with the penalty
`Γ Σ_x w(G_x)` differs from the mean value in the gauge theory without errors by at most
`errorConst ‖B‖ (1 + t)^{2 d + 1}/Γ`. The constant does not contain the size `L` of the lattice, the
static charges and the function `w`, and the on-site energies enter only through `δ`. -/
theorem IsBounded.norm_inner_sub_ideal_le (h𝒮 : 𝒮.IsBounded ρ m J ε δ)
    (herr : ∀ k l l', gaussDefect 𝒮.charge l = 0 → gaussDefect 𝒮.charge l' = 0 →
      kernel (𝒮.error.term k) l l' = 0) (w : Penalty) {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t)
    {Y : Finset (Site L d)} {n : ℕ} (hY : Y.card ≤ n)
    {B : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ)} (hB : B ∈ (net L d).region Y)
    {ψ : ℓ²(Site L d → ℤ, ℂ)} (hψ : 𝒮.IsPhysical ψ) (hψ1 : ‖ψ‖ = 1) :
    ‖⟪stateEvolution (𝒮.noisy w Γ) t ψ, B (stateEvolution (𝒮.noisy w Γ) t ψ)⟫_ℂ -
        ⟪stateEvolution 𝒮.ideal t ψ, B (stateEvolution 𝒮.ideal t ψ)⟫_ℂ‖ ≤
      errorConst d ρ m n J ε δ * ‖B‖ * (1 + t) ^ (2 * d + 1) / Γ := by
  classical
  have h1 := (h𝒮.isPenaltySystem w).norm_inner_sub_le hΓ ht h𝒮.nonneg_term h𝒮.nonneg_error
    h𝒮.nonneg_transfer (c := n * ((d + 1) * 5 ^ d) * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m)
    (by positivity) hB (subset_thicken 2 Y) (fun x hx ↦ star_subset_thicken hx)
    (growth h𝒮 hY) (fun k φ φ' hφ hφ' ↦ inner_eq_zero_of_kernel
      (B := {l | ¬∃ x, gaussDefect 𝒮.charge l x ≠ 0}) (fun l hl l' hl' ↦ herr k l l' ?_ ?_)
        (fun l hl ↦ (isPhysical_iff w).2 hφ l (not_not.1 hl))
          fun l hl ↦ (isPhysical_iff w).2 hφ' l (not_not.1 hl))
    (fun x ↦ hψ.penalty_apply w x)
  · refine h1.trans_eq ?_
    rw [hψ1, errorConst]
    ring
  · exact funext fun x ↦ by_contra fun h ↦ hl ⟨x, h⟩
  · exact funext fun x ↦ by_contra fun h ↦ hl' ⟨x, h⟩

theorem violation_mem (s : (Fin d → Fin L) → ℤ) (x : Fin d → Fin L) :
    violation s x ∈ (net L d).region (star x) :=
  mulOp_mem_linkRegion (c := FluxConfig.pi (Site L d) ℤ) _ fun l l' h ↦ by
    rw [gaussDefect_congr s (l := l) (l' := l') h]

/-- **Gauss' law under a local penalty.** For arbitrary errors of the simulator, in a normalized
state that obeys Gauss' law at the time zero, the probability of a violation of Gauss' law at a
given vertex at the time `t` is at most `errorConst (1 + t)^{2 d + 1}/Γ`, uniformly in the size of
the lattice. -/
theorem IsBounded.norm_inner_violation_le (h𝒮 : 𝒮.IsBounded ρ m J ε δ) (w : Penalty) {Γ t : ℝ} (hΓ :
0 < Γ) (ht : 0 ≤ t) {ψ : ℓ²(Site L d → ℤ, ℂ)} (hψ : 𝒮.IsPhysical ψ) (hψ1 : ‖ψ‖ = 1)
    (x : Fin d → Fin L) :
    ‖⟪stateEvolution (𝒮.noisy w Γ) t ψ,
        violation 𝒮.charge x (stateEvolution (𝒮.noisy w Γ) t ψ)⟫_ℂ‖ ≤
      errorConst d ρ m ((d + 1) * 3 ^ d) J ε δ * (1 + t) ^ (2 * d + 1) / Γ := by
  classical
  have hcard : (star x : Finset (Site L d)).card ≤ (d + 1) * 3 ^ d :=
    (card_le_card fun v hv ↦ mem_filter.2 ⟨mem_univ _, by
      rw [siteDist_comm]
      exact siteDist_le_of_mem_star hv⟩).trans (card_filter_siteDist_le (Sum.inl x) 1)
  have h1 := (h𝒮.isPenaltySystem w).norm_inner_violation_le hΓ ht h𝒮.nonneg_term h𝒮.nonneg_error
    h𝒮.nonneg_transfer
    (c := ((d + 1) * 3 ^ d : ℕ) * ((d + 1) * 5 ^ d) * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m)
    (by positivity) (violation_mem 𝒮.charge x) (subset_thicken 2 _)
    (fun y hy ↦ star_subset_thicken hy) (growth h𝒮 hcard) (fun φ hφ ↦ ?_)
    (fun x ↦ hψ.penalty_apply w x)
  · have h2 : ‖violation 𝒮.charge x‖ ≤ 1 := norm_mulOp_le _ _ _ zero_le_one
    have h3 := norm_nonneg (violation 𝒮.charge x)
    refine h1.trans ?_
    rw [hψ1, errorConst, one_pow, mul_one]
    refine div_le_div_of_nonneg_right ?_ hΓ.le
    refine (mul_le_mul_of_nonneg_right h2 ?_).trans_eq ?_
    · have h4 : 0 ≤ LocalNet.IsPenaltySystem.errorConst J ε δ
          ((d + 1) * (2 * ρ + 1) ^ d * ((d + 1) * 9 ^ d) * m) d
          (((d + 1) * 3 ^ d : ℕ) * ((d + 1) * 5 ^ d) * ((d + 1) * (2 * (ρ + 4) + 1) ^ d) * m) :=
        LocalNet.IsPenaltySystem.errorConst_nonneg h𝒮.nonneg_term h𝒮.nonneg_error
          h𝒮.nonneg_transfer (by positivity)
      positivity
    · rw [one_mul]
  · have h2 := (isPhysical_iff (𝒮 := 𝒮) w).2 hφ
    exact (mulOp_apply_eq_zero_iff _).2 fun l hl ↦ h2 l ⟨x, fun h ↦ hl (by simp [h])⟩

end Simulator

end Theory

end EmergentGauge

end LGT
