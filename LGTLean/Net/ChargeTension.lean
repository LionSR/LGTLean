/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChargedBadCells
import LGTLean.Net.TwistTension

/-!
# The cost of two charges in the quantum Potts model

The quantum Potts model with spins in a finite abelian group on the torus `(ℤ/M)²`, with twists `c`
of the bonds in space that have a nontrivial flux at the square `x` and a trivial one at all squares
but `x` and `y` (`LGT.SpaceTime.squareFlux`). In the dual gauge theory these are two charges.

* `LGT.SpaceTime.mean_fitsTwist_le`: the open bonds fit the twists with a probability that is
  exponentially small in the product of the distance of `x` and `y` and the time, if bad chains are
  rare. In every slab a bad chain joins a corner of `x` to one of `y`
  (`LGT.SpaceTime.exists_bad_between`). It begins at a given place, so no power of `M` appears.
* `LGT.SpaceTime.BadDecays.exists_charge_tension`: **if bad chains decay with a free boundary, every
  eigenvalue with the twists is below the largest one without them by at least `σ |x - y| - C`**,
  for all `M` from some size on, with `σ > 0` and `C` independent of `M`, of the charges, and of the
  holonomies around the torus.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {M : ℕ} [NeZero M]

/-- **The distance of two sites** on the torus: the largest number of steps in one direction. -/
def siteDist {d : ℕ} (p q : Fin d → ZMod M) : ℕ := univ.sup fun i ↦ (p i - q i).valMinAbs.natAbs

theorem cellDist_eq_siteDist {d S : ℕ} [NeZero S] (p q : Fin d → ZMod M) (n : ZMod S) :
    cellDist (p, n) (q, n) = siteDist p q := cellDist_layer p q n

/-- The corners of a square. -/
theorem siteDist_corner_le {x u : Fin 2 → ZMod M} (hu : u ∈ corners x 0 1) : siteDist x u ≤ 1 := by
  rw [← cellDist_eq_siteDist x u (0 : ZMod 1)]
  exact (isSystem_cells 2 M 1 1).dist_adj _ _
    (Near.cellAdj ⟨x, 0, 1, by decide, by simp [corners], hu⟩ 0)

variable {S r : ℕ} [NeZero S] [NeZero r] {K : Type*} [CommGroup K]

/-- **A bad chain between the charges in every slab.** -/
theorem exists_chain_between {c : (Fin 2 → ZMod M) × Fin 2 → K} {x y : Fin 2 → ZMod M}
    (hx : squareFlux c x ≠ 1) (hxy : ∀ p, p ≠ x → p ≠ y → squareFlux c p = 1)
    {O : Finset (Bond 2 M (S * r))} (hO : FitsTwist c O) (n : ZMod S) :
    ∃ u ∈ corners x 0 1, ∃ z : Vertex 2 M S, siteDist x y ≤ cellDist (u, n) z + 2 ∧
      BadReach (fun z O ↦ z ∈ univ.filter (fun z : Vertex 2 M S ↦ z.2 = n) ∧ IsBadCell r z O)
        CellAdj O {(u, n)} z := by
  obtain ⟨f, hf⟩ := exists_slab_spins hO n
  obtain ⟨u, hu, w, hw, huB, -, h⟩ := exists_bad_between hx hxy
    (Bad := fun p ↦ IsBadCell r (p, n) O) hf
  refine ⟨u, hu, (w, n), ?_, badReach_of_reachable huB h⟩
  have H := isSystem_cells 2 M S 1
  have h1 := H.dist_triangle (x, n) (u, n) (y, n)
  have h2 := H.dist_triangle (u, n) (w, n) (y, n)
  have h3 := siteDist_corner_le hu
  have h4 := siteDist_corner_le hw
  rw [← cellDist_eq_siteDist _ _ n] at h3 h4 ⊢
  rw [H.dist_symm] at h4
  omega

variable [Finite K] {a : Bond 2 M (S * r) → ℝ}

open scoped Classical in
/-- **Two charges are improbable.** See the module docstring. -/
theorem mean_fitsTwist_le (ha : ∀ e, 0 < a e) {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Vertex 2 M S, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn K (ends e)) (constOn K ∅) a N y ≤ v)
    {c : (Fin 2 → ZMod M) × Fin 2 → K} {x y : Fin 2 → ZMod M}
    (hx : squareFlux c x ≠ 1) (hxy : ∀ p, p ≠ x → p ≠ y → squareFlux c p = 1) {m s : ℕ}
    (hm : m * (4 * N + 2) ≤ S) (hs : 2 * (4 * N + 2) * (s + 1) + 2 ≤ siteDist x y) :
    mean (clusterWeight K ends a ∅) (fun O ↦ if FitsTwist c O then 1 else 0) ≤
      (4 * (((4 * (4 * N + 2) + 1) ^ 2 : ℕ) : ℝ) * (((4 * (4 * N + 2) + 1) ^ 2 : ℕ) : ℝ) ^ s *
        v ^ (s + 1)) ^ m := by
  have H := isSystem_cells 2 M S r
  set R := 4 * N + 2 with hR
  set Δ := (4 * R + 1) ^ 2 with hΔ
  let t : Fin m → ZMod S := fun k ↦ ((k * R : ℕ) : ZMod S)
  let Z : Fin m → Finset (Vertex 2 M S) := fun k ↦ univ.filter fun z ↦ z.2 = t k
  let Q : Finset (Fin 2 → ZMod M) :=
    {x, x + Pi.single 0 1, x + Pi.single 1 1, x + Pi.single 0 1 + Pi.single 1 1}
  let W : Fin m → Finset (Vertex 2 M S) := fun k ↦
    Q.biUnion fun u ↦ (Z k).filter fun z ↦ cellDist (u, t k) z ≤ 2 * R
  have hball : ∀ k (z : Vertex 2 M S), ((Z k).filter fun w ↦ cellDist z w ≤ 2 * R).card ≤ Δ :=
    fun k z ↦ by
      have h2 := card_layer_ball_le (t k) (2 * R) z
      rwa [← mul_assoc] at h2
  have hW : ∀ k, (W k).card ≤ 4 * Δ := fun k ↦
    (card_biUnion_le_card_mul _ _ Δ fun u _ ↦ hball k _).trans
      (Nat.mul_le_mul_right _ card_le_four)
  have h1 := mean_layers_le (K := fun e ↦ constOn K (ends e)) (D := constOn K ∅) (a := a)
    (Bl := cellBlock r) (Bad := IsBadCell r) (Adj := CellAdj) (ρ := cellDist)
    H.bad_iff H.bad_anti H.dist_self H.dist_symm H.dist_triangle H.dist_adj H.adj_symm ha
    (N := N) (R := R) (s := s) (Δ := Δ) (by omega) (by omega)
    (fun y z h ↦ disjoint_ball h) hv0 hv (Z := Z) (W := W)
    (A := fun k ↦ Q.image fun u ↦ (u, t k))
    (fun k u hu z hz h ↦ by
      obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      exact mem_biUnion.2 ⟨u', hu', mem_filter.2 ⟨hz, h.le.trans (by omega)⟩⟩)
    (fun k k' hk y hy z hz ↦ le_cellDist_of_layers hm hk (mem_filter.1 hy).2 (mem_filter.1 hz).2)
    fun k x _ ↦ hball k x
  refine le_trans (mean_mono (clusterWeight_pos ha ∅) fun O ↦ ?_) (h1.trans ?_)
  · by_cases hO : FitsTwist c O
    · rw [ite_eq_left hO, ite_eq_left fun k ↦ ?_]
      obtain ⟨u, hu, z, h2, h3⟩ := exists_chain_between hx hxy hO (t k)
      refine ⟨(u, t k), mem_image_of_mem _ ?_, z, by omega, h3⟩
      simpa [Q, corners] using hu
    · rw [ite_eq_right hO]
      split_ifs <;> norm_num
  · have h2 : ∀ B : ℝ, B ^ m = ∏ _k : Fin m, B := fun B ↦ by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [h2]
    refine prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    exact_mod_cast hW k

/-- **Two charges cost an energy that is proportional to their distance.** See the module
docstring. -/
theorem BadDecays.exists_charge_tension {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (H : BadDecays K 2 (Fintype.card K) α β t) :
    ∃ σ C : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (M : ℕ) [NeZero M], L₀ ≤ M →
      ∀ (c : (Fin 2 → ZMod M) × Fin 2 → K) (x y : Fin 2 → ZMod M), squareFlux c x ≠ 1 →
        (∀ p, p ≠ x → p ≠ y → squareFlux c p = 1) → ∀ lam : ℝ,
          (∀ i, (isHermitian_pottsMatrix (M := M) (1 : Fin 2 → K) (α * Real.exp t)
            (β * Real.exp (-t))).eigenvalues i ≤ lam) →
          ∀ i, (isHermitian_linkMatrix c (α * Real.exp t) (β * Real.exp (-t))).eigenvalues i ≤
            lam - σ * siteDist x y + C := by
  classical
  obtain ⟨C₀, c₀, hc₀, R₀, H⟩ := H
  obtain ⟨n, hn⟩ := exists_small_bound 2 hc₀ C₀
  set v : ℝ := max C₀ 1 * Real.exp (-(c₀ * n)) with hv
  have hv0 : 0 < v := by positivity
  set R := 4 * n + 2 with hR
  set Δ : ℝ := (((4 * R + 1) ^ 2 : ℕ) : ℝ) with hΔ
  have hΔ1 : 1 ≤ Δ := by
    rw [hΔ]
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hv1 : v ≤ 1 := (le_mul_of_one_le_left hv0.le hΔ1).trans
    (hn.trans (Real.exp_le_one_iff.2 (by norm_num)))
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hα' : 0 < α * Real.exp t := mul_pos hα (Real.exp_pos t)
  have hβ' : 0 < β * Real.exp (-t) := mul_pos hβ (Real.exp_pos (-t))
  have hl0 : 0 ≤ Real.log (4 * Δ) := Real.log_nonneg (by linarith)
  set σ : ℝ := 1 / (2 * R ^ 2) with hσ
  have hσ0 : 0 < σ := by positivity
  refine ⟨σ, (Real.log (4 * Δ) + 3) / R + σ * (2 * R + 2), hσ0, R₀,
    fun M _ hM c x y hx hxy lam hlam i ↦ ?_⟩
  have hCpos : 0 ≤ (Real.log (4 * Δ) + 3) / R := by positivity
  rcases Nat.eq_zero_or_pos ((siteDist x y - 2) / (2 * R)) with h0 | h0
  · -- small distances
    have h1 : siteDist x y < 2 * R + 2 := by
      have := (Nat.div_eq_zero_iff_lt (by omega : 0 < 2 * R)).1 h0
      omega
    have h2 : (siteDist x y : ℝ) ≤ 2 * R + 2 := by exact_mod_cast h1.le
    have h3 := eigenvalue_link_le c hα' hβ' hlam i
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ0.le]
  · obtain ⟨s, hs⟩ : ∃ s, (siteDist x y - 2) / (2 * R) = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hs1 : 2 * R * (s + 1) + 2 ≤ siteDist x y := by
      have h1 := Nat.div_mul_le_self (siteDist x y - 2) (2 * R)
      rw [hs] at h1
      have h2 : 0 < (s + 1) * (2 * R) := by positivity
      have h3 : 2 * R * (s + 1) = (s + 1) * (2 * R) := mul_comm _ _
      omega
    have hs2 : (siteDist x y : ℝ) / (2 * R) - 3 ≤ s := by
      have h1 := Nat.lt_div_mul_add (a := siteDist x y - 2) (by omega : 0 < 2 * R)
      rw [hs] at h1
      have h2 : siteDist x y < (s + 1) * (2 * R) + 2 * R + 2 := by omega
      have h2' : (siteDist x y : ℝ) < (s + 1) * (2 * R) + 2 * R + 2 := by exact_mod_cast h2
      have h3 : (siteDist x y : ℝ) / (2 * R) < s + 3 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ R := by rw [hR]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      linarith
    have h1 := eigenvalue_le_of_prob (c := c) (α := α * Real.exp t) hβ' (R := R) (by omega)
      (B := 4 * Δ * Δ ^ s * v ^ (s + 1)) (by positivity)
      ((eventually_ge_atTop (R₀ + 1)).mono fun k hk _ ↦ H.mono fun m hm ↦ by
        have h2 := mean_fitsTwist_le (K := K) (M := M) (S := k * R) (r := m + 1)
          (a := odds (Fintype.card K) (α * Real.exp t) (β * Real.exp (-t)) ((m : ℝ) + 1))
          (odds_pos hq hα' hβ' (by positivity)) (N := n) hv0.le (fun y ↦
            (hm M (k * R) hM ((by omega : R₀ ≤ k).trans (Nat.le_mul_of_pos_right _ (by omega)))
              n y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
          hx hxy (m := k) (s := s) le_rfl hs1
        exact h2) hlam i
    -- the logarithm of the bound
    have h2 : Real.log (4 * Δ * Δ ^ s * v ^ (s + 1)) ≤ Real.log (4 * Δ) - s := by
      have h3 : 4 * Δ * Δ ^ s * v ^ (s + 1) ≤ 4 * Δ * Real.exp (-s) := by
        rw [mul_assoc, pow_succ, ← mul_assoc _ _ v, ← mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ Real.exp (-1) ^ s * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hn s)
              hv1 hv0.le (by positivity)
          _ = _ := by rw [mul_one, ← Real.exp_natCast_mul, mul_neg_one]
      refine (Real.log_le_log (by positivity) h3).trans_eq ?_
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h3 : (R : ℝ) * ((isHermitian_linkMatrix c (α * Real.exp t)
        (β * Real.exp (-t))).eigenvalues i - lam) ≤
          R * ((Real.log (4 * Δ) + 3) / R - σ * siteDist x y) := by
      refine (h1.trans h2).trans ?_
      have h5 : (R : ℝ) * ((Real.log (4 * Δ) + 3) / R - σ * siteDist x y) =
          Real.log (4 * Δ) + 3 - siteDist x y / (2 * R) := by
        rw [hσ]
        field_simp
      rw [h5]
      linarith
    have h4 := le_of_mul_le_mul_left h3 hR0
    have h5 : 0 ≤ σ * (2 * R + 2) := by positivity
    linarith

end LGT.SpaceTime

end
