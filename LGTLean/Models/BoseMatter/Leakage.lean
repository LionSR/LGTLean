/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.BoseMatter.Dynamics
import LGTLean.Net.Leakage.LatticeWeight
import LGTLean.Net.Leakage.LinearMonomial

/-!
# The truncation of abelian gauge theories with bosonic matter

The Hamiltonian `H` of `LGTLean/Models/BoseMatter/Defs.lean` has one bosonic mode of unbounded
occupation at every vertex of a finite lattice and a flux on every link. A hop along the link `e`
has the amplitude `t_e √(n_y (n_x + 1))`, which grows linearly with the occupations, and the closed
paths `p` shift the fluxes, with the couplings `β_p`. This file bounds the error of the dynamics
with at most `N` bosons at every vertex and with the fluxes of a set `K`, for all electric energies
and all on-site energies, with constants that do not depend on them.

*The weights.* The bosons at one vertex come from the neighbours, so that the occupation of a single
vertex has no closed bound. For weights `0 ≤ k ≤ 1` that change along every link at most by the
fraction `a` (`ManyBody.IsLinkGradualWeight`), the sum `∑_w k_w n_w` changes at the rate
`a T (∑_w k_w n_w + ½ ∑_w k_w)`, where `T` bounds the sum of the amplitudes `|t_e|` at every vertex.
The fraction `a` can be small, because a hop does not change the number of bosons. With the weights
`(1 + a)^{-|w - v|}` the sum `∑_w k_w` is at most `(1 + 2/a)^D` on a lattice of dimension `D`, and
the choice `a ~ 1 / (T |τ|)` gives cutoffs that grow like a power of the time.

* `LGT.BoseMatter.leakage_vertex`, `LGT.BoseMatter.leakage_vertex_cubic` — the probability of more
  than `N` bosons at one vertex at the time `τ`, without the volume:
  `N ≥ 3 ((k + 1/2) (1 + 2 ξ)^D + log (1/ε))`, `ξ ≥ T |τ|`, suffices for at most `k` bosons at every
  vertex in the initial state and a part of norm at most `ε`.
* `LGT.BoseMatter.truncation`, `LGT.BoseMatter.truncation_cubic` — the error of the truncated
  evolution in the norm of the state. The cutoffs contain the logarithm of the number of vertices
  and links; they grow like `|τ|^D` for the bosons and like `|τ|^{D+1}` for the fluxes.
* `LGT.BoseMatter.truncation_u1_torus` — integer fluxes on the torus `(ℤ/L)^D`.

*What is not shown.* The power `D` is that of the number of vertices within the distance `T |τ|`:
the bound allows that all their bosons gather at one vertex. Whether such states occur is not
decided here. There is no lower bound for the cutoff. For particles and antiparticles, where pairs
are created, see `LGTLean/Models/ChargedScalar/Leakage.lean`. The statements are not taken from a
source.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace BoseMatter

open AbelianFlux PureFlux

/-! ### Weighted occupations -/

section Weighted

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- **The occupation with weights** `∑_v k_v ∑_i n_{v,i}`. -/
def weightedOcc (k : V → ℝ) (n : V → ι → ℕ) : ℝ := ∑ v, k v * ∑ i, (n v i : ℝ)

variable {k : V → ℝ}

theorem weightedOcc_nonneg (hk : ∀ v, 0 ≤ k v) (n : V → ι → ℕ) : 0 ≤ weightedOcc k n :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hk v) (by positivity)

theorem mul_sum_le_weightedOcc (hk : ∀ v, 0 ≤ k v) (n : V → ι → ℕ) (v : V) :
    k v * ∑ i, (n v i : ℝ) ≤ weightedOcc k n :=
  Finset.single_le_sum (f := fun v ↦ k v * ∑ i, (n v i : ℝ))
    (fun v _ ↦ mul_nonneg (hk v) (by positivity)) (Finset.mem_univ v)

theorem add_le_weightedOcc (hk : ∀ v, 0 ≤ k v) (n : V → ι → ℕ) {v w : V} (hvw : v ≠ w) :
    k v * ∑ i, (n v i : ℝ) + k w * ∑ i, (n w i : ℝ) ≤ weightedOcc k n := by
  classical
  rw [← Finset.sum_pair (f := fun v ↦ k v * ∑ i, (n v i : ℝ)) hvw]
  exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ mul_nonneg (hk v) (by positivity)

/-- The weighted occupation after a change at one vertex. -/
theorem weightedOcc_update [DecidableEq V] (n : V → ι → ℕ) (v : V) (x : ι → ℕ) :
    weightedOcc k (Function.update n v x) =
      weightedOcc k n + k v * (∑ i, (x i : ℝ) - ∑ i, (n v i : ℝ)) := by
  have h1 : ∑ w ∈ Finset.univ.erase v, k w * ∑ i, (Function.update n v x w i : ℝ) =
      ∑ w ∈ Finset.univ.erase v, k w * ∑ i, (n w i : ℝ) := Finset.sum_congr rfl fun w hw ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [weightedOcc, weightedOcc, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun v ↦ k v * ∑ i, (n v i : ℝ)) (Finset.mem_univ v),
    Function.update_self, h1]
  ring

/-- At most `m` particles at every vertex. -/
theorem weightedOcc_le (hk : ∀ v, 0 ≤ k v) {n : V → ι → ℕ} {m S : ℝ} (hm : 0 ≤ m)
    (hn : ∀ v, ∑ i, (n v i : ℝ) ≤ m) (hS : ∑ v, k v ≤ S) : weightedOcc k n ≤ m * S := by
  refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hn v) (hk v)).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hS hm

end Weighted

/-- A function of the fluxes that changes at most by one under `u` changes at most by `|m|` under
`m u`. -/
theorem abs_apply_add_zsmul_sub_le {F : Type*} [AddCommGroup F] {u : F} {h : F → ℝ}
    (hh : ∀ l, |h (l + u) - h l| ≤ 1) (l : F) (m : ℤ) : |h (l + m • u) - h l| ≤ |(m : ℝ)| := by
  have h1 : ∀ (m : ℕ) (l : F), |h (l + (m : ℤ) • u) - h l| ≤ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      intro l
      have h2 : l + ((m + 1 : ℕ) : ℤ) • u = l + (m : ℤ) • u + u := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      rw [h2, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ)]
      exact (abs_sub_le _ (h (l + (m : ℤ) • u)) _).trans (add_le_add (hh _) (ih l))
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using h1 n l
  · have h2 := h1 n (l + (-(n : ℤ)) • u)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero, abs_sub_comm] at h2
    simpa using h2

/-! ### The rates -/

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (W : V → ℕ → ℝ) (t : E → ℂ)
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- A hop moves one boson from `y` to `x`. -/
theorem weightedOcc_hopCfg (k : V → ℝ) {x y : V} (hxy : x ≠ y) {n : V → Unit → ℕ}
    (hy : n y () ≠ 0) : weightedOcc k (hopCfg x y n) - weightedOcc k n = k x - k y := by
  have h1 : ((n y () - 1 : ℕ) : ℝ) = n y () - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hy), Nat.cast_one]
  rw [hopCfg, weightedOcc_update, weightedOcc_update, Function.update_of_ne hxy]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Pi.sub_apply,
    Pi.add_apply, Boson.e, Pi.single_eq_same, h1, Nat.cast_add, Nat.cast_one]
  ring

omit [Fintype V] in
/-- The coefficient of a hop that begins or ends with at most `N` bosons at both vertices. -/
theorem norm_hopAmp_le_of_le {x y : V} (hxy : x ≠ y) {n : V → Unit → ℕ} {N : ℕ}
    (h : (∀ v, n v () ≤ N) ∨ ∀ v, hopCfg x y n v () ≤ N) : ‖hopAmp x y n‖ ≤ N + 1 := by
  have h1 : n y () ≤ N + 1 ∧ n x () ≤ N := by
    rcases h with h | h
    · exact ⟨(h y).trans (Nat.le_succ N), h x⟩
    · have h2 := h y
      have h3 := h x
      simp only [hopCfg, Function.update_self, Function.update_of_ne hxy.symm,
        Pi.add_apply, Pi.sub_apply, Boson.e, Pi.single_eq_same] at h2 h3
      omega
  refine (norm_hopAmp_le x y n).trans ?_
  have h2 : (n y () : ℝ) ≤ N + 1 := by exact_mod_cast h1.1
  have h3 : (n x () : ℝ) ≤ N := by exact_mod_cast h1.2
  linarith

section Rate

variable {t β} {a T M S η : ℝ} {k : V → ℝ} {h : F → ℝ}

omit [Fintype E] [Fintype P] in
/-- The two hops along one link change the weighted occupation at the rate
`|t_e| a (k_x (n_x + 1/2) + k_y (n_y + 1/2))`. -/
private theorem hop_rate_le (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 ≤ a)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (e : E) (q : Config Unit F V E) :
    ‖flowAmp Λ β t (.inl e) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inl e) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β t (.inl e) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inl e) q).1 - weightedOcc k q.1| ≤
      a * (‖t e‖ * (k (Λ.src e) * (q.1 (Λ.src e) () + 1 / 2) +
        k (Λ.dst e) * (q.1 (Λ.dst e) () + 1 / 2))) := by
  set x := Λ.src e with hx
  set y := Λ.dst e with hy
  have key : ∀ x y : V, x ≠ y → ‖hopAmp x y q.1‖ *
      |weightedOcc k (hopCfg x y q.1) - weightedOcc k q.1| ≤
        ((q.1 y () : ℝ) + (q.1 x () + 1)) / 2 * |k x - k y| := fun x y hxy ↦ by
    by_cases h0 : q.1 y () = 0
    · rw [show hopAmp x y q.1 = 0 by simp [hopAmp, h0], norm_zero, zero_mul]
      positivity
    · rw [weightedOcc_hopCfg k hxy h0]
      exact mul_le_mul_of_nonneg_right (norm_hopAmp_le x y q.1) (abs_nonneg _)
  have h1 := key x y (hloop e)
  have h2 := key y x (hloop e).symm
  rw [abs_sub_comm (k y)] at h2
  have h3 := hk.abs_sub_mul_add_le ha e (m := q.1 x () + 1 / 2) (n := q.1 y () + 1 / 2)
    (by positivity) (by positivity)
  simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inl, norm_mul, norm_star]
  calc _ = ‖t e‖ * (‖hopAmp x y q.1‖ * |weightedOcc k (hopCfg x y q.1) - weightedOcc k q.1| +
        ‖hopAmp y x q.1‖ * |weightedOcc k (hopCfg y x q.1) - weightedOcc k q.1|) := by ring
    _ ≤ ‖t e‖ * (|k x - k y| * (q.1 x () + 1 / 2 + (q.1 y () + 1 / 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ ≤ ‖t e‖ * (a * (k x * (q.1 x () + 1 / 2) + k y * (q.1 y () + 1 / 2))) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring

/-- **The rate of the weighted occupation** is `a T (∑_v k_v n_v + S / 2)`. -/
theorem weightedOcc_rate_le (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 ≤ a)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 ≤ T) (hS : ∑ v, k v ≤ S)
    (q : Config Unit F V E) :
    ∑ j, (‖flowAmp Λ β t j q‖ * |weightedOcc k (flowCfg u Λ plaq j q).1 - weightedOcc k q.1| +
        ‖flowAmpAdj Λ β t j q‖ *
          |weightedOcc k (flowCfgAdj u Λ plaq j q).1 - weightedOcc k q.1|) ≤
      a * T * (weightedOcc k q.1 + S / 2) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∀ p : P, ‖flowAmp Λ β t (.inr p) q‖ *
      |weightedOcc k (flowCfg u Λ plaq (.inr p) q).1 - weightedOcc k q.1| +
        ‖flowAmpAdj Λ β t (.inr p) q‖ *
          |weightedOcc k (flowCfgAdj u Λ plaq (.inr p) q).1 - weightedOcc k q.1| = 0 := fun p ↦ by
    simp [flowCfg, flowCfgAdj]
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_le_sum fun e _ ↦ hop_rate_le u Λ plaq hk ha hloop e q).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  refine (sum_mul_ends_le hloop hT (g := fun v ↦ k v * (q.1 v () + 1 / 2))
    fun v ↦ mul_nonneg (hk.nonneg v) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hT0)
  have h2 : ∑ v, k v * ((q.1 v () : ℝ) + 1 / 2) = weightedOcc k q.1 + (∑ v, k v) / 2 := by
    rw [weightedOcc, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    ring
  linarith

omit [Fintype E] [Fintype P] in
/-- A term changes the weighted occupation at most by one. -/
theorem abs_weightedOcc_flowCfg_sub_le (hk : IsLinkGradualWeight Λ.src Λ.dst a k)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {j : E ⊕ P} {q : Config Unit F V E}
    (hj : flowAmp Λ β t j q ≠ 0) :
    |weightedOcc k (flowCfg u Λ plaq j q).1 - weightedOcc k q.1| ≤ 1 := by
  rcases j with e | p
  · have h1 : q.1 (Λ.dst e) () ≠ 0 := fun h ↦ hj (by simp [flowAmp, hopAmp, h])
    change |weightedOcc k (hopCfg _ _ q.1) - _| ≤ 1
    rw [weightedOcc_hopCfg k (hloop e) h1]
    exact hk.abs_sub_le_one e
  · simp [flowCfg]

omit [Fintype V] in
/-- **The rate of a function of the flux** on the link `e` is
`T (n_x + n_y + 1) + ∑_p 2 |β_p| |flow_p(e)|`. -/
theorem flux_rate_le (hh : ∀ l, |h (l + u) - h l| ≤ 1)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (e : E) (q : Config Unit F V E) :
    ∑ j, (‖flowAmp Λ β t j q‖ * |h ((flowCfg u Λ plaq j q).2 e) - h (q.2 e)| +
        ‖flowAmpAdj Λ β t j q‖ * |h ((flowCfgAdj u Λ plaq j q).2 e) - h (q.2 e)|) ≤
      ‖t e‖ * (q.1 (Λ.src e) () + q.1 (Λ.dst e) () + 1) + M := by
  have hh' : ∀ l, |h (l - u) - h l| ≤ 1 := fun l ↦ by
    have := hh (l - u)
    rwa [sub_add_cancel, abs_sub_comm] at this
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ((Finset.sum_le_sum fun p _ ↦ ?_).trans (hM e))
  · rw [Finset.sum_eq_single e (fun e' _ he ↦ ?_) (by simp)]
    · simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inl, norm_mul, norm_star,
        Function.update_self]
      have h1 := norm_hopAmp_le (Λ.src e) (Λ.dst e) q.1
      have h2 := norm_hopAmp_le (Λ.dst e) (Λ.src e) q.1
      have h3 := mul_le_mul h1 (hh (q.2 e)) (abs_nonneg _) (by positivity)
      have h4 := mul_le_mul h2 (hh' (q.2 e)) (abs_nonneg _) (by positivity)
      rw [mul_assoc, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    · simp [flowCfg, flowCfgAdj, Function.update_of_ne he.symm]
  · simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inr, mul_one, norm_star]
    have h1 := abs_apply_add_zsmul_sub_le hh (q.2 e) ((plaq p).2.flow e)
    have h2 := abs_apply_add_zsmul_sub_le hh (q.2 e) (-(plaq p).2.flow e)
    rw [neg_smul, ← sub_eq_add_neg, Int.cast_neg, abs_neg] at h2
    rw [← mul_add, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end Rate

/-! ### Leakage at one vertex -/

section Leakage

variable {f W β t} {a T S : ℝ} {k : V → ℝ}

/-- **The probability of a large occupation at one vertex**, without the volume. Let `T` bound the
sum of the amplitudes `|t_e|` at every vertex, and let `k` be weights with values in `[0, 1]` and
`k_v = 1` that change at most by the fraction `a` along every link and have a sum of at most `S`. If
`∑_w k_w n_w ≤ ℓ` in the state `x`, then the part of `e^{-iτH} x` with more than `N` bosons at the
vertex `v` has norm at most `ε ‖x‖` for
`N + 1 + S/2 ≥ (13/12) e^{a T |τ|} (ℓ + S/2 + log (1/ε))`. All electric and on-site energies and all
magnetic couplings are allowed. -/
theorem leakage_vertex (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 < a)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T)
    (hT0 : 0 < T) (hS : ∑ v, k v ≤ S) {v : V} (hk1 : k v = 1) {N : ℕ} {ℓ ε : ℝ}
    {x : ℓ²(Config Unit F V E, ℂ)} (hx : x ∈ cutoffSpace fun q ↦ weightedOcc k q.1 ≤ ℓ)
    (hε : 0 < ε) {τ : ℝ}
    (hN : 13 / 12 * Real.exp (a * T * |τ|) * (ℓ + S / 2 + Real.log (1 / ε)) ≤ N + 1 + S / 2) :
    ‖evolution χ u hc Λ s plaq β f W t hloop τ x -
        (cutoffSpace fun q ↦ q.1 v () ≤ N).starProjection
          (evolution χ u hc Λ s plaq β f W t hloop τ x)‖ ≤ ε * ‖x‖ := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun v _ ↦ hk.nonneg v).trans hS
  have hγ : 0 < a * T := mul_pos ha hT0
  have h1 := IsLinearRate.of_adjointPairs (ω := diagEnergy f W)
    (isAdjointPair_flowOp u χ hc Λ s plaq β t hloop)
    (F := fun q ↦ weightedOcc k q.1) (γ := a * T) (β := a * T * (S / 2))
    (fun q ↦ weightedOcc_nonneg hk.nonneg q.1)
    (fun j q ↦ abs_weightedOcc_flowCfg_sub_le u Λ plaq hk hloop)
    fun q ↦ by rw [← mul_add]; exact weightedOcc_rate_le u Λ plaq hk ha.le hloop hT hT0.le hS q
  rw [← hermitianHamiltonian_eq_flowOp] at h1
  have h2 : a * T * (S / 2) / (a * T) = S / 2 := mul_div_cancel_left₀ _ hγ.ne'
  refine h1.leakage_le_of_cutoff hγ.le (by positivity)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W t hloop)
    (isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop) hx
    (Λ := N + 1) (fun q hq ↦ ?_) hγ hε (by positivity) (by rwa [h2])
  have h3 := mul_sum_le_weightedOcc hk.nonneg q.1 v
  rw [hk1, one_mul, Finset.univ_unique, Finset.sum_singleton] at h3
  refine le_trans ?_ h3
  exact_mod_cast not_le.mp hq

variable {D : ℕ}

/-- **The probability of a large occupation at one vertex of a hypercubic lattice**, uniformly in
the volume. Let the vertices have different positions `φ_w ∈ ℤ^D`, `φ_v = 0`, and let every link
change `∑_i |φ_i|` by at most one. If every vertex has at most `k` bosons in the initial state, and
`ξ ≥ T |τ|`, then the part of `e^{-iτH} x` with more than `N` bosons at `v` has norm at most `ε ‖x‖`
for `N + 1 ≥ 3 ((k + 1/2) (1 + 2ξ)^D + log (1/ε))`. -/
theorem leakage_vertex_cubic {φ : V → Fin D → ℤ} (hφ : Function.Injective φ) {v : V}
    (hφ0 : φ v = 0) (hφ1 : ∀ e, |((∑ i, (φ (Λ.src e) i).natAbs : ℕ) : ℤ) -
      (∑ i, (φ (Λ.dst e) i).natAbs : ℕ)| ≤ 1)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T) {ξ : ℝ} (hξ : 0 < ξ)
    {N k : ℕ} {ε : ℝ} {x : ℓ²(Config Unit F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ ∀ v, q.1 v () ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hτ : T * |τ| ≤ ξ)
    (hN : 3 * ((k + 1 / 2) * (1 + 2 * ξ) ^ D + Real.log (1 / ε)) ≤ N + 1) :
    ‖evolution χ u hc Λ s plaq β f W t hloop τ x -
        (cutoffSpace fun q ↦ q.1 v () ≤ N).starProjection
          (evolution χ u hc Λ s plaq β f W t hloop τ x)‖ ≤ ε * ‖x‖ := by
  obtain ⟨w, hw, hw1, hwS⟩ := exists_isLinkGradualWeight_cubic hφ hφ1 hξ
  refine leakage_vertex χ u hc Λ s plaq hloop hw (by positivity) hT hT0 hwS (hw1 v hφ0)
    (ℓ := k * (1 + 2 * ξ) ^ D) (fun q hq ↦ hx q fun h ↦ hq ?_) hε ?_
  · exact weightedOcc_le hw.nonneg (Nat.cast_nonneg k)
      (fun v ↦ by simpa using (Nat.cast_le (α := ℝ)).mpr (h v)) hwS
  · have h1 : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hε).mpr hε1)
    have h2 : Real.exp (1 / ξ * T * |τ|) ≤ 2.7182818286 := by
      refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_d9.le
      rw [mul_assoc, one_div, inv_mul_le_iff₀ hξ, mul_one]
      exact hτ
    have h3 : 0 ≤ (1 + 2 * ξ) ^ D := by positivity
    have h4 : 0 ≤ k * (1 + 2 * ξ) ^ D + (1 + 2 * ξ) ^ D / 2 + Real.log (1 / ε) := by positivity
    have h5 := mul_le_mul_of_nonneg_right
      (show 13 / 12 * Real.exp (1 / ξ * T * |τ|) ≤ 3 by norm_num at h2 ⊢; linarith) h4
    linarith

end Leakage

/-! ### The error of the truncated evolution -/

section Truncation

variable {f W β t} {a T M S η : ℝ} {h : F → ℝ} {U' : UnitaryFlow ℓ²(Config Unit F V E, ℂ)}
  {N : ℕ} {K : Set F} {p : Config Unit F V E → Prop} [DecidablePred p]
  (hp : ∀ q, p q ↔ (∀ v, q.1 v () ≤ N) ∧ ∀ e, q.2 e ∈ K)
  (hU' : IsGeneratedBy (configBasis Unit F V E) U' (cutoffEnd (configBasis Unit F V E) p *
    hermitianHamiltonian χ u hc Λ s plaq β f W t * cutoffEnd (configBasis Unit F V E) p))
include hp hU'

/-- **The error of a truncation of the occupations and fluxes.** Consider the Hamiltonian `H` with
arbitrary electric and on-site energies on any finite lattice, and let `U'` be generated by
`p H p` for the projection `p` onto the configurations with at most `N` bosons at every vertex and
every flux in the set `K`. For `K` the set of all fluxes only the bosons are truncated. Let

* `T` bound the sum of the hopping amplitudes `|t_e|` at every vertex, and `M` the sum
  `∑_p 2 |β_p| |flow_p(e)|` for every link;
* `k_v`, for every vertex `v`, be weights with values in `[0, 1]` and `k_v(v) = 1` that change by at
  most the fraction `a` along every link and have a sum of at most `S`;
* `h ≥ 0` be a function of the fluxes with `|h(l + u) - h(l)| ≤ 1`, and `η ≥ 0` with
  `η (1 + a) ≤ 1`, `η |flow_p(e)| ≤ 1`, and `η h ≥ N + 1` outside `K`.

If the initial state `x` has `∑_w k_v(w) n_w ≤ ℓ` for every vertex and `η h(l_e) ≤ r` on every link,
then `‖e^{-iτH} x - e^{-iτpHp} x‖ ≤ ε ‖x‖` for
`N + 1 + B ≥ (13/6) e^{γ|τ|} (ℓ + r + B + γ|τ| + log (4 (|V| + |E|) (1 + (2T + M)|τ|) / (3ε)))`,
with the rate `γ = (a + η (1 + a)) T` and `B = ((a S / 2 + η) T + η M) / γ`. -/
theorem truncation [Nonempty V] {k : V → V → ℝ}
    (hk : ∀ v, IsLinkGradualWeight Λ.src Λ.dst a (k v)) (ha : 0 < a)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T)
    (hk1 : ∀ v, k v v = 1) (hS : ∀ v, ∑ w, k v w ≤ S) (hη : 0 ≤ η) (hη1 : η * (1 + a) ≤ 1)
    (hh0 : ∀ l, 0 ≤ h l) (hh1 : ∀ l, |h (l + u) - h l| ≤ 1)
    (hη2 : ∀ p e, η * |((plaq p).2.flow e : ℝ)| ≤ 1)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (hM0 : 0 ≤ M)
    (hK : ∀ l ∉ K, (N : ℝ) + 1 ≤ η * h l) {ℓ r ε : ℝ} {x : ℓ²(Config Unit F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (∀ v, weightedOcc (k v) q.1 ≤ ℓ) ∧ ∀ e, η * h (q.2 e) ≤ r)
    (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hN : 13 / 6 * Real.exp ((a + η * (1 + a)) * T * |τ|) *
      (ℓ + r + ((a * S / 2 + η) * T + η * M) / ((a + η * (1 + a)) * T) +
        (a + η * (1 + a)) * T * |τ| +
        Real.log (4 * (Fintype.card V + Fintype.card E) * (1 + (2 * T + M) * |τ|) / (3 * ε))) ≤
      N + 1 + ((a * S / 2 + η) * T + η * M) / ((a + η * (1 + a)) * T)) :
    ‖evolution χ u hc Λ s plaq β f W t hloop τ x - U' τ x‖ ≤ ε * ‖x‖ := by
  classical
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun w _ ↦ (hk (Classical.arbitrary V)).nonneg w).trans
    (hS _)
  have hγ : 0 < (a + η * (1 + a)) * T := by positivity
  -- one function for each vertex and one for each link
  let Fn : V ⊕ E → Config Unit F V E → ℝ := Sum.elim (fun v q ↦ weightedOcc (k v) q.1)
    fun e q ↦ weightedOcc (k (Λ.src e)) q.1 + η * h (q.2 e)
  let Pn : V ⊕ E → Config Unit F V E → Prop := Sum.elim (fun v q ↦ q.1 v () ≤ N)
    fun e q ↦ q.2 e ∈ K
  let Sn : E ⊕ P → Finset (V ⊕ E) := Sum.elim (fun e ↦ {.inl (Λ.src e), .inl (Λ.dst e), .inr e})
    fun p ↦ Finset.univ.filter fun i ↦ ∃ e, i = .inr e ∧ (plaq p).2.flow e ≠ 0
  have hocc := fun v q ↦ weightedOcc_nonneg (hk v).nonneg (q : Config Unit F V E).1
  have hgen := isGeneratedBy_evolution χ u hc Λ s plaq β f W t hloop
  have hsa := isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop
  rw [hermitianHamiltonian_eq_flowOp] at hgen hsa hU'
  refine IsGeneratedBy.truncation_of_adjointPairs (I := V ⊕ E)
    (isAdjointPair_flowOp u χ hc Λ s plaq β t hloop) (P := Pn) (fun q ↦ ?_) (S := Sn)
    (fun j q hj i hi ↦ ?_) (C := Sum.elim (fun e ↦ ‖t e‖ * (N + 1)) fun p ↦ ‖β p‖) ?_ ?_
    hgen hsa hU' (F := Fn) (γ := (a + η * (1 + a)) * T) (β := (a * S / 2 + η) * T + η * M)
    (ℓ := ℓ + r) (Λ := N + 1) (c := 2 * T + M) ?_ ?_ ?_ hγ (by positivity) ?_ (by positivity) ?_
    (fun i q hq ↦ hx q fun h1 ↦ hq ?_) (by positivity) (by positivity) hε hε1 (by
      rw [Fintype.card_sum, Nat.cast_add]
      exact hN)
  · rw [hp]
    exact ⟨fun h1 i ↦ by rcases i with v | e; exacts [h1.1 v, h1.2 e],
      fun h1 ↦ ⟨fun v ↦ h1 (.inl v), fun e ↦ h1 (.inr e)⟩⟩
  · -- a term changes only the conditions at its vertices and links
    rcases j with e | p'
    · simp only [Sn, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases i with v | e'
      · have h1 : v ≠ Λ.src e := fun h ↦ hi.1 (by rw [h])
        have h2 : v ≠ Λ.dst e := fun h ↦ hi.2.1 (by rw [h])
        simp [Pn, flowCfg, hopCfg, Function.update_of_ne h1, Function.update_of_ne h2]
      · have h1 : e' ≠ e := fun h ↦ hi.2.2 (by rw [h])
        simp [Pn, flowCfg, Function.update_of_ne h1]
    · rcases i with v | e'
      · exact Iff.rfl
      · have h1 : (plaq p').2.flow e' = 0 := by
          by_contra h2
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', rfl, h2⟩)
        simp [Pn, flowCfg, h1]
  · rintro (e | p')
    · exact mul_nonneg (norm_nonneg _) (by positivity)
    · exact norm_nonneg _
  · rintro (e | p') q hq
    · rw [hp, hp] at hq
      simp only [flowAmp, Sum.elim_inl, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_hopAmp_le_of_le (hloop e)
        (hq.imp (fun h1 ↦ h1.1) fun h1 ↦ h1.1)) (norm_nonneg _)
    · simp [flowAmp]
  · rintro (v | e) q
    · exact hocc v q
    · exact add_nonneg (hocc _ q) (mul_nonneg hη (hh0 _))
  · -- every term changes the functions at most by one
    rintro (v | e) j q hj
    · exact abs_weightedOcc_flowCfg_sub_le u Λ plaq (hk v) hloop hj
    have h1 : Fn (.inr e) (flowCfg u Λ plaq j q) - Fn (.inr e) q =
        (weightedOcc (k (Λ.src e)) (flowCfg u Λ plaq j q).1 - weightedOcc (k (Λ.src e)) q.1) +
          η * (h ((flowCfg u Λ plaq j q).2 e) - h (q.2 e)) := by
      simp only [Fn, Sum.elim_inr]
      ring
    rw [h1]
    rcases j with e' | p'
    · rcases eq_or_ne e' e with rfl | he
      · refine (abs_add_le _ _).trans ?_
        have h2 : q.1 (Λ.dst e') () ≠ 0 := fun h ↦ hj (by simp [flowAmp, hopAmp, h])
        simp only [flowCfg, Sum.elim_inl, Function.update_self]
        rw [weightedOcc_hopCfg _ (hloop e') h2, hk1, abs_mul, abs_of_nonneg hη,
          abs_of_nonneg (by linarith [(hk (Λ.src e')).le_one (Λ.dst e')])]
        have h3 := (hk (Λ.src e')).src_le e'
        rw [hk1] at h3
        have h4 : η ≤ k (Λ.src e') (Λ.dst e') :=
          le_of_mul_le_mul_right (by linarith) (by linarith : 0 < 1 + a)
        have h5 := mul_le_mul_of_nonneg_left (hh1 (q.2 e')) hη
        linarith
      · have h2 := abs_weightedOcc_flowCfg_sub_le u Λ plaq (hk (Λ.src e)) hloop hj
        simpa [flowCfg, Function.update_of_ne he.symm] using h2
    · have h2 := abs_apply_add_zsmul_sub_le hh1 (q.2 e) ((plaq p').2.flow e)
      simp only [flowCfg, Sum.elim_inr, sub_self, zero_add, abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left h2 hη).trans (hη2 p' e)
  · -- the rates
    rintro (v | e) q
    · refine (weightedOcc_rate_le u Λ plaq (hk v) ha.le hloop hT hT0.le (hS v) q).trans ?_
      have h1 : 0 ≤ η * (1 + a) * T * weightedOcc (k v) q.1 := by have := hocc v q; positivity
      have h2 : 0 ≤ η * T + η * M := by positivity
      simp only [Fn, Sum.elim_inl]
      linarith
    · have h1 := weightedOcc_rate_le u Λ plaq (β := β) (hk (Λ.src e)) ha.le hloop hT hT0.le
        (hS (Λ.src e)) q
      have h2 := mul_le_mul_of_nonneg_left (flux_rate_le u Λ plaq (t := t) hh1 hM e q) hη
      -- the bosons at the ends of the link
      have h3 : (q.1 (Λ.src e) () : ℝ) + q.1 (Λ.dst e) () ≤
          (1 + a) * weightedOcc (k (Λ.src e)) q.1 := by
        have h4 := add_le_weightedOcc (hk (Λ.src e)).nonneg q.1 (hloop e)
        have h5 := (hk (Λ.src e)).src_le e
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hk1,
          one_mul] at h4 h5
        have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (q.1 (Λ.dst e) ()))
        have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + a)
        have h8 : 0 ≤ a * (q.1 (Λ.src e) () : ℝ) := by positivity
        linarith
      have h4 : ‖t e‖ * (q.1 (Λ.src e) () + q.1 (Λ.dst e) () + 1) ≤
          T * ((1 + a) * weightedOcc (k (Λ.src e)) q.1 + 1) :=
        mul_le_mul (le_of_sum_ends_le (fun _ ↦ norm_nonneg _) hT e) (by linarith) (by positivity)
          hT0.le
      have h5 := mul_le_mul_of_nonneg_left h4 hη
      have h6 : 0 ≤ (a + η * (1 + a)) * T * (η * h (q.2 e)) := by have := hh0 (q.2 e); positivity
      refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h7 : ∀ q' : Config Unit F V E, |Fn (.inr e) q' - Fn (.inr e) q| ≤
            |weightedOcc (k (Λ.src e)) q'.1 - weightedOcc (k (Λ.src e)) q.1| +
              η * |h (q'.2 e) - h (q.2 e)| := fun q' ↦ by
          have h8 := abs_add_le (weightedOcc (k (Λ.src e)) q'.1 - weightedOcc (k (Λ.src e)) q.1)
            (η * (h (q'.2 e) - h (q.2 e)))
          rw [abs_mul, abs_of_nonneg hη] at h8
          refine le_trans (le_of_eq (congrArg _ ?_)) h8
          simp only [Fn, Sum.elim_inr]
          ring
        refine (add_le_add (mul_le_mul_of_nonneg_left (h7 _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (h7 _) (norm_nonneg _))).trans_eq ?_
        ring
      · simp only [Fn, Sum.elim_inr]
        linarith
  · rintro (v | e) q hq
    · have h1 := mul_sum_le_weightedOcc (hk v).nonneg q.1 v
      rw [hk1, one_mul, Finset.univ_unique, Finset.sum_singleton] at h1
      refine le_trans ?_ h1
      exact_mod_cast not_le.mp hq
    · exact (hK _ hq).trans (le_add_of_nonneg_left (hocc _ q))
  · -- the amplitudes at one vertex or link
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : 0 ≤ M * (N + 2) := by positivity
    have h2 : 0 ≤ 2 * T := by positivity
    rintro (v | e)
    · rw [Finset.sum_filter, Fintype.sum_sum_type]
      simp only [Sn, Sum.elim_inl, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, reduceCtorEq, or_false, Finset.mem_filter, Finset.mem_univ, true_and,
        false_and, exists_false, ite_false, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul]
      have h3 : ∑ e with v = Λ.src e ∨ v = Λ.dst e, ‖t e‖ ≤ T := by
        simpa only [eq_comm (a := v)] using hT v
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ N + 1)
      linarith
    · rw [Finset.sum_filter, Fintype.sum_sum_type]
      simp only [Sn, Sum.elim_inl, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, false_or, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.sum_ite_eq, ite_true, exists_eq_left']
      have h3 := mul_le_mul_of_nonneg_right (le_of_sum_ends_le (fun _ ↦ norm_nonneg _) hT e)
        (by positivity : (0 : ℝ) ≤ N + 1)
      have h4 : ∑ p', (if (plaq p').2.flow e ≠ 0 then 2 * ‖β p'‖ else 0) ≤ M :=
        (Finset.sum_le_sum fun p' _ ↦ by
          split_ifs with h5
          · refine le_mul_of_one_le_right (by positivity) ?_
            exact_mod_cast Int.one_le_abs h5
          · positivity).trans (hM e)
      have h5 : M ≤ M * (N + 2) := le_mul_of_one_le_right hM0 (by linarith)
      linarith
  · rcases i with v | e
    · exact (h1.1 v).trans (le_add_of_nonneg_right hr)
    · exact add_le_add (h1.1 _) (h1.2 e)

/-- **The cutoffs grow like a power of the time on a hypercubic lattice.** Let every vertex `v` see
the vertices at different displacements `φ_v(w) ∈ ℤ^D`, `φ_v(v) = 0`, and let every link change
`∑_i |φ_v(·)_i|` by at most one; this holds for every finite part of `ℤ^D` and for the torus
(`LGT.BoseMatter.truncation_u1_torus`). Let every vertex have at most `k` bosons in the initial
state `x`, and let `h(l_e) ≤ r` on every link. With `ξ ≥ 1` and `ξ ≥ 2 T |τ|`, the evolution with at
most `N` bosons at every vertex and the fluxes of `K` has an error of at most `ε ‖x‖` if
`N + 1 ≥ 6 ((k + 2) (1 + 2ξ)^D + r / (1 + ξ) + M / (2T) + R)`,
`R = log (4 (|V| + |E|) (1 + (2T + M)|τ|) / (3ε))`, and `h ≥ (1 + ξ) (N + 1)` outside `K`: the
cutoffs grow like `|τ|^D` for the bosons and `|τ|^{D+1}` for the fluxes, and like the logarithm of
the volume. All electric and on-site energies are allowed. -/
theorem truncation_cubic [Nonempty V] {D : ℕ} {φ : V → V → Fin D → ℤ}
    (hφ : ∀ v, Function.Injective (φ v)) (hφ0 : ∀ v, φ v v = 0)
    (hφ1 : ∀ v e, |((∑ i, (φ v (Λ.src e) i).natAbs : ℕ) : ℤ) -
      (∑ i, (φ v (Λ.dst e) i).natAbs : ℕ)| ≤ 1)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T) {ξ : ℝ} (hξ1 : 1 ≤ ξ)
    (hh0 : ∀ l, 0 ≤ h l) (hh1 : ∀ l, |h (l + u) - h l| ≤ 1)
    (hflow : ∀ p e, |((plaq p).2.flow e : ℝ)| ≤ 1 + ξ)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (hM0 : 0 ≤ M)
    (hK : ∀ l ∉ K, (1 + ξ) * (N + 1) ≤ h l) {k : ℕ} {r ε : ℝ} {x : ℓ²(Config Unit F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (∀ v, q.1 v () ≤ k) ∧ ∀ e, h (q.2 e) ≤ r) (hr : 0 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ} (hτ : 2 * T * |τ| ≤ ξ)
    (hN : 6 * ((k + 2) * (1 + 2 * ξ) ^ D + r / (1 + ξ) + M / (2 * T) +
      Real.log (4 * (Fintype.card V + Fintype.card E) * (1 + (2 * T + M) * |τ|) / (3 * ε))) ≤
        N + 1) :
    ‖evolution χ u hc Λ s plaq β f W t hloop τ x - U' τ x‖ ≤ ε * ‖x‖ := by
  have hξ : 0 < ξ := zero_lt_one.trans_le hξ1
  have h1ξ : 0 < 1 + ξ := by linarith
  choose w hw hw1 hwS using fun v ↦ exists_isLinkGradualWeight_cubic (hφ v) (hφ1 v) hξ
  set S := (1 + 2 * ξ) ^ D with hSdef
  have hS1 : 1 ≤ S := one_le_pow₀ (by linarith)
  set R := Real.log (4 * (Fintype.card V + Fintype.card E) * (1 + (2 * T + M) * |τ|) / (3 * ε))
    with hR
  have hR0 : 0 ≤ R := by
    have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hE : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
    have h1 : 0 ≤ (2 * T + M) * |τ| := by positivity
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    nlinarith
  have e1 : (1 / ξ + 1 / (1 + ξ) * (1 + 1 / ξ)) * T = 2 * T / ξ := by field_simp; ring
  have e2 : ((1 / ξ * S / 2 + 1 / (1 + ξ)) * T + 1 / (1 + ξ) * M) / (2 * T / ξ) =
      S / 4 + ξ / (1 + ξ) * (1 / 2 + M / (2 * T)) := by field_simp; ring
  refine truncation χ u hc Λ s plaq hloop hp hU' (a := 1 / ξ) (η := 1 / (1 + ξ)) (S := S) hw
    (by positivity) hT hT0 (fun v ↦ hw1 v v (hφ0 v)) hwS (by positivity) (by
      rw [one_div_mul_eq_div, div_le_one h1ξ]
      linarith [(div_le_one hξ).mpr hξ1]) hh0 hh1 (fun p e ↦ ?_) hM hM0 (fun l hl ↦ ?_) (ℓ := k * S)
    (r := r / (1 + ξ)) (fun q hq ↦ hx q fun h1 ↦ hq ⟨fun v ↦ ?_, fun e ↦ ?_⟩) (by positivity)
    (by positivity) hε hε1 ?_
  · rw [one_div, inv_mul_le_iff₀ h1ξ, mul_one]
    exact hflow p e
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1ξ, mul_comm]
    exact hK l hl
  · exact weightedOcc_le (hw v).nonneg (Nat.cast_nonneg k)
      (fun v ↦ by simpa using (Nat.cast_le (α := ℝ)).mpr (h1.1 v)) (hwS v)
  · rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (h1.2 e) h1ξ.le
  · rw [e1, e2, ← hR]
    have h1 : 2 * T / ξ * |τ| ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hξ]
      exact hτ
    have h2 : Real.exp (2 * T / ξ * |τ|) ≤ 2.7182818286 :=
      (Real.exp_le_exp.mpr h1).trans Real.exp_one_lt_d9.le
    have h3 : 0 ≤ M / (2 * T) := by positivity
    have h4 : ξ / (1 + ξ) * (1 / 2 + M / (2 * T)) ≤ 1 / 2 + M / (2 * T) :=
      mul_le_of_le_one_left (by positivity) ((div_le_one h1ξ).mpr (by linarith))
    have h5 : 0 ≤ ξ / (1 + ξ) * (1 / 2 + M / (2 * T)) := by positivity
    have h6 : 0 ≤ r / (1 + ξ) := by positivity
    have h7 : 0 ≤ k * S + r / (1 + ξ) + (S / 4 + ξ / (1 + ξ) * (1 / 2 + M / (2 * T))) +
        2 * T / ξ * |τ| + R := by positivity
    have h8 := mul_le_mul_of_nonneg_right
      (show 13 / 6 * Real.exp (2 * T / ξ * |τ|) ≤ 6 by norm_num at h2 ⊢; linarith) h7
    linarith

end Truncation

/-! ### Integer fluxes on the torus -/

/-- The sum of the amplitudes at a vertex of the torus. -/
theorem sum_norm_hypercubicTorus_le {L D : ℕ} [NeZero L] (hL : 1 < L)
    {t : (Fin D → ZMod L) × Fin D → ℂ} {J : ℝ} (ht : ∀ e, ‖t e‖ ≤ J) (v : Fin D → ZMod L) :
    ∑ e with (hypercubicTorus L D).src e = v ∨ (hypercubicTorus L D).dst e = v, ‖t e‖ ≤
      2 * D * J := by
  have : Fact (1 < L) := ⟨hL⟩
  refine (Finset.sum_le_card_nsmul _ _ J fun e _ ↦ ht e).trans_eq ?_
  rw [card_filter_hypercubic_ends, nsmul_eq_mul]
  push_cast
  rfl

/-- **Integer fluxes and bosons on the torus `(ℤ/L)^D`.** Let `|t_e| ≤ J`, and let every closed
path `p` pass at most once through every link, with `∑_{p ∋ e} 2 |β_p| ≤ M`. Let the initial state
have at most `k` bosons at every vertex and fluxes `|l_e| ≤ r`. With `ξ ≥ 1`, `ξ ≥ 4 D J |τ|`, the
theory with at most `N` bosons at every vertex and fluxes `|l_e| ≤ m` has an error of at most
`ε ‖x‖` at the time `τ` if `m + 1 ≥ (1 + ξ) (N + 1)` and
`N + 1 ≥ 6 ((k + 2) (1 + 2ξ)^D + r / (1 + ξ) + M / (4DJ) + R)`,
`R = log (4 (D + 1) L^D (1 + (4DJ + M)|τ|) / (3ε))`. -/
theorem truncation_u1_torus {G : Type*} [Group G] (χ : Multiplicative ℤ →* G →* ℂˣ) {c : G →* ℂˣ}
    (hc : χ (Multiplicative.ofAdd 1) = c) {L D : ℕ} [NeZero L] (s : (Fin D → ZMod L) → ℤ)
    {P : Type*} [Fintype P]
    (plaq : P → Σ x : Fin D → ZMod L, (hypercubicTorus L D).Path x x) {β : P → ℂ}
    {f : (Fin D → ZMod L) × Fin D → ℤ → ℝ} {W : (Fin D → ZMod L) → ℕ → ℝ}
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    (hloop : ∀ e, (hypercubicTorus L D).src e ≠ (hypercubicTorus L D).dst e)
    (hD : 0 < D) {J M ξ : ℝ} (ht : ∀ e, ‖t e‖ ≤ J) (hJ : 0 < J) (hξ1 : 1 ≤ ξ)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (hM0 : 0 ≤ M) {N m : ℕ}
    (hm : (1 + ξ) * (N + 1) ≤ m + 1) {k r : ℕ} {ε : ℝ}
    {x : ℓ²(Config Unit ℤ (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D), ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (∀ v, q.1 v () ≤ k) ∧ ∀ e, |q.2 e| ≤ (r : ℤ))
    (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ} (hτ : 4 * D * J * |τ| ≤ ξ)
    (hN : 6 * ((k + 2) * (1 + 2 * ξ) ^ D + r / (1 + ξ) + M / (4 * D * J) +
      Real.log (4 * ((D + 1) * L ^ D) * (1 + (4 * D * J + M) * |τ|) / (3 * ε))) ≤ N + 1) :
    ‖evolution χ 1 hc (hypercubicTorus L D) s plaq β f W t hloop τ x -
      truncatedFlow (isSelfAdjoint_closure_hermitianHamiltonian 1 χ hc (hypercubicTorus L D) s plaq
        β f W t hloop) (Finset.Icc (-m : ℤ) m) N τ x‖ ≤ ε * ‖x‖ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL : 1 < L := by
    by_contra! h1
    obtain rfl : L = 1 := by have := NeZero.ne L; omega
    exact hloop (0, ⟨0, hD⟩) (Subsingleton.elim _ _)
  have hcard : (Fintype.card (Fin D → ZMod L) : ℝ) +
      Fintype.card ((Fin D → ZMod L) × Fin D) = (D + 1) * L ^ D := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have e1 : 2 * (2 * D * J) = 4 * D * J := by ring
  refine truncation_cubic χ 1 hc (hypercubicTorus L D) s plaq hloop
    (p := IsTruncated (Finset.Icc (-m : ℤ) m) N) (K := (Finset.Icc (-m : ℤ) m : Set ℤ)) (N := N)
    (fun q ↦ ?_) (isGeneratedBy_cutoffFlow _ _ _ _) torusShift_injective torusShift_self
    (fun v e ↦ abs_sum_torusShift_sub_le v e.1 e.2)
    (sum_norm_hypercubicTorus_le hL ht) (by positivity) hξ1 (h := fun l ↦ |(l : ℝ)|)
    (fun _ ↦ abs_nonneg _) (fun l ↦ ?_) (fun p e ↦ ?_) hM hM0 (fun l hl ↦ ?_) (r := r)
    (fun q hq ↦ hx q fun h ↦ hq ⟨h.1, fun e ↦ by exact_mod_cast h.2 e⟩) (Nat.cast_nonneg r) hε hε1
    (by rwa [e1]) (by rwa [e1, hcard])
  · exact and_congr_left fun _ ↦ forall_congr' fun v ↦ Unique.forall_iff
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    push_cast
    simp
  · have h1 : |((plaq p).2.flow e : ℝ)| ≤ 1 := by exact_mod_cast hflow p e
    linarith
  · have h1 : (m : ℤ) + 1 ≤ |l| := by
      by_contra! h2
      refine hl ?_
      rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le]
      omega
    refine hm.trans ?_
    exact_mod_cast h1

end BoseMatter

end LGT

end
