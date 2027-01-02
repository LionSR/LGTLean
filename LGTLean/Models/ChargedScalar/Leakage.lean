/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.Leakage
import LGTLean.Models.ChargedScalar.Dynamics

/-!
# The truncation of abelian gauge theories with a charged scalar field

The Hamiltonian `H` of `LGTLean/Models/ChargedScalar/Defs.lean` has particles and antiparticles of
unbounded occupation at the vertices of a finite lattice. Its hopping term moves them and creates
and annihilates pairs on the links, with amplitudes `t_e`, a mass term `M φ†φ` creates and
annihilates pairs at the vertices, with amplitudes `r_v`, and closed paths shift the fluxes, with
couplings `β_p`. The coefficients grow linearly with the occupations. This file bounds the error of
the dynamics with at most `N` particles and `N` antiparticles at every vertex and with the fluxes of
a set `K`, for all electric energies and all on-site energies that are functions of the occupations,
with constants that do not depend on them.

*The rate.* Let `n_v` be the number of particles and antiparticles at `v`, and let `0 ≤ k ≤ 1` be
weights that change along every link at most by the fraction `a`. With `T` a bound for the sum of
the amplitudes `|t_e|` at every vertex and `R` a bound for `|r_v|`, the sum `∑_w k_w n_w` changes
at the rate `γ (∑_w k_w n_w + ∑_w k_w)`, `γ = 2 (1 + a) T + 2 R`
(`LGT.ChargedScalar.weightedOcc_rate_le`). For bosons that only hop the rate is proportional to `a`
(`LGTLean/Models/BoseMatter/Leakage.lean`). Here pairs are created, `γ` does not become small for
small `a`, and the cutoffs grow exponentially with the time.

* `LGT.ChargedScalar.leakage_vertex` — the probability of more than `N` particles and antiparticles
  at one vertex, without the volume.
* `LGT.ChargedScalar.truncation`, `LGT.ChargedScalar.truncation_cubic` — the error of the truncated
  evolution in the norm of the state, with cutoffs that contain the logarithm of the number of
  vertices and links.

*What is not shown.* The exponential growth with the time is that of the bound. With
`W_v(m, n) = M (m + n + 1)`, `r_v = M > 0` and small `|t_e|` the energy bounds the occupations for
all times; this is not used here. A term `λ (φ†φ)²`, whose matrix elements grow quadratically, is
not covered. The statements are not taken from a source.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x)

/-! ### The change of the occupations -/

theorem sum_eq_level (n : Bool → ℕ) : ∑ i, (n i : ℝ) = Boson.level n := by
  rw [Fintype.sum_bool, Boson.level]

omit [Fintype E] in
/-- A monomial of a link changes the weighted occupation by `± k_x ± k_y`. -/
theorem weightedOcc_hopCfg (k : V → ℝ) {e : E} (he : Λ.src e ≠ Λ.dst e) {j : Bool × Bool × Bool}
    {q : Config Bool F V E} (h : hopAmp Λ e j q ≠ 0) :
    weightedOcc k (hopCfg u Λ e j q).1 - weightedOcc k q.1 =
      sgn j.2.1 * k (headVertex Λ e j.1) - sgn j.2.2 * k (headVertex Λ e !j.1) := by
  rw [hopCfg, weightedOcc_update, weightedOcc_update,
    Function.update_of_ne (headVertex_ne Λ he j.1), sum_eq_level, sum_eq_level, sum_eq_level,
    sum_eq_level, occ_up (right_ne_zero_of_mul h), occ_down (left_ne_zero_of_mul h)]
  ring

/-- The creation of a pair. -/
theorem weightedOcc_create (k : V → ℝ) (v : V) (n : V → Bool → ℕ) :
    weightedOcc k (Function.update n v (n v + e false + e true)) - weightedOcc k n = 2 * k v := by
  rw [weightedOcc_update, Fintype.sum_bool, Fintype.sum_bool]
  simp [Boson.e]
  ring

/-- The annihilation of a pair. -/
theorem weightedOcc_annihilate (k : V → ℝ) (v : V) {n : V → Bool → ℕ} (h1 : n v true ≠ 0)
    (h2 : n v false ≠ 0) :
    weightedOcc k (Function.update n v (n v - e true - e false)) - weightedOcc k n =
      -(2 * k v) := by
  have h3 := Nat.one_le_iff_ne_zero.mpr h1
  have h4 := Nat.one_le_iff_ne_zero.mpr h2
  rw [weightedOcc_update, Fintype.sum_bool, Fintype.sum_bool]
  simp [Boson.e, Nat.cast_sub h3, Nat.cast_sub h4]
  ring

/-! ### The coefficients -/

omit [Fintype V] [Fintype E] in
/-- The coefficient of a monomial of a link that begins or ends with at most `N` particles and `N`
antiparticles at every vertex. -/
theorem norm_hopAmp_le_of_le {e : E} (he : Λ.src e ≠ Λ.dst e) {j : Bool × Bool × Bool}
    {q : Config Bool F V E} {N : ℕ}
    (h : (∀ v i, q.1 v i ≤ N) ∨ ∀ v i, (hopCfg u Λ e j q).1 v i ≤ N) :
    ‖hopAmp Λ e j q‖ ≤ N + 1 := by
  have hxy := headVertex_ne Λ he j.1
  have h1 : upSq j.2.1 (q.1 (headVertex Λ e j.1)) ≤ N + 1 ∧
      downSq j.2.2 (q.1 (headVertex Λ e !j.1)) ≤ N + 1 := by
    rcases h with h | h
    · refine ⟨?_, ?_⟩
      · have h2 := h (headVertex Λ e j.1) j.2.1
        generalize j.2.1 = σ at h2 ⊢
        have h3 : (q.1 (headVertex Λ e j.1) σ : ℝ) ≤ N := by exact_mod_cast h2
        cases σ <;> simp only [upSq] <;> linarith
      · have h2 := h (headVertex Λ e !j.1) j.2.2
        generalize j.2.2 = σ at h2 ⊢
        have h3 : (q.1 (headVertex Λ e !j.1) σ : ℝ) ≤ N := by exact_mod_cast h2
        cases σ <;> simp only [downSq] <;> linarith
    · refine ⟨?_, ?_⟩
      · have h2 := h (headVertex Λ e j.1) j.2.1
        simp only [hopCfg, Function.update_self] at h2
        generalize j.2.1 = σ at h2 ⊢
        have h3 : q.1 (headVertex Λ e j.1) σ ≤ N + 1 ∧
            (σ = true → q.1 (headVertex Λ e j.1) σ + 1 ≤ N + 1) := by
          cases σ <;> simp [up, Boson.e] at h2 ⊢ <;> omega
        cases σ
        · simp only [upSq]; exact_mod_cast h3.1
        · simp only [upSq]; exact_mod_cast h3.2 rfl
      · have h2 := h (headVertex Λ e !j.1) j.2.2
        simp only [hopCfg, Function.update_self, Function.update_of_ne hxy.symm] at h2
        generalize j.2.2 = σ at h2 ⊢
        have h3 : q.1 (headVertex Λ e !j.1) σ ≤ N + 1 ∧
            (σ = false → q.1 (headVertex Λ e !j.1) σ + 1 ≤ N + 1) := by
          cases σ <;> simp [down, Boson.e] at h2 ⊢ <;> omega
        cases σ
        · simp only [downSq]; exact_mod_cast h3.2 rfl
        · simp only [downSq]; exact_mod_cast h3.1
  exact (norm_hopAmp_le Λ e j q).trans (by linarith [h1.1, h1.2])

/-- The coefficient of the creation of a pair. -/
theorem norm_pairAmp_le (m n : ℕ) : ‖Boson.sq m * Boson.sq n‖ ≤ ((m : ℝ) + n) / 2 := by
  rw [norm_mul, norm_bosonSq, norm_bosonSq]
  nlinarith [sq_nonneg (√(m : ℝ) - √(n : ℝ)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

theorem norm_orient (z : ℂ) (d : Bool) : ‖orient z d‖ = ‖z‖ := by
  cases d <;> simp [orient]

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The coefficients of the terms that begin or end with at most `N` particles and `N` antiparticles
at every vertex. -/
theorem norm_flowAmp_le_of_le {β : P → ℂ} {r : V → ℝ} {t : E → ℂ} (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    {j : (E × Bool × Bool) ⊕ (V ⊕ P)} {q : Config Bool F V E} {N : ℕ}
    (h : (∀ v i, q.1 v i ≤ N) ∨ ∀ v i, (flowCfg u Λ plaq j q).1 v i ≤ N) :
    ‖flowAmp Λ β r t j q‖ ≤ Sum.elim (fun j ↦ ‖t j.1‖ * (N + 1))
      (Sum.elim (fun v ↦ |r v| * (N + 1)) fun p ↦ ‖β p‖) j := by
  rcases j with ⟨e, j⟩ | v | p
  · simp only [flowAmp, Sum.elim_inl, norm_mul, norm_orient]
    exact mul_le_mul_of_nonneg_left (norm_hopAmp_le_of_le u Λ (hloop e) h) (norm_nonneg _)
  · simp only [flowAmp, Sum.elim_inl, Sum.elim_inr]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_pairAmp_le _ _).trans ?_) (abs_nonneg _)
    have h1 : q.1 v false ≤ N ∧ q.1 v true ≤ N := by
      rcases h with h1 | h1
      · exact ⟨h1 v false, h1 v true⟩
      · have h2 := h1 v false
        have h3 := h1 v true
        simp [flowCfg, Boson.e] at h2 h3
        omega
    have h2 : (q.1 v false : ℝ) ≤ N := by exact_mod_cast h1.1
    have h3 : (q.1 v true : ℝ) ≤ N := by exact_mod_cast h1.2
    push_cast
    linarith
  · simp [flowAmp]

/-! ### The rates -/

section Rate

variable {β : P → ℂ} {r : V → ℝ} {t : E → ℂ} {a T M R S : ℝ} {k : V → ℝ} {h : F → ℝ}

omit [Fintype E] [Fintype P] in
/-- The eight monomials of one link change the weighted occupation at most at the rate
`2 (1 + a) |t_e| (k_x (n_x + 1) + k_y (n_y + 1))`. -/
private theorem hop_rate_le (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 ≤ a)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (e : E) (q : Config Bool F V E) :
    ∑ j : Bool × Bool, (‖flowAmp Λ β r t (.inl (e, j)) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inl (e, j)) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β r t (.inl (e, j)) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inl (e, j)) q).1 - weightedOcc k q.1|) ≤
      2 * (1 + a) * (‖t e‖ * (k (Λ.src e) * (Boson.level (q.1 (Λ.src e)) + 1) +
        k (Λ.dst e) * (Boson.level (q.1 (Λ.dst e)) + 1))) := by
  have hx := hk.nonneg (Λ.src e)
  have hy := hk.nonneg (Λ.dst e)
  have hnx := Boson.level_nonneg (q.1 (Λ.src e))
  have hny := Boson.level_nonneg (q.1 (Λ.dst e))
  -- the sum of the two terms of an adjoint pair
  have key : ∀ j : Bool × Bool × Bool, ‖hopAmp Λ e j q‖ *
      |weightedOcc k (hopCfg u Λ e j q).1 - weightedOcc k q.1| ≤
        (upSq j.2.1 (q.1 (headVertex Λ e j.1)) + downSq j.2.2 (q.1 (headVertex Λ e !j.1))) / 2 *
          |sgn j.2.1 * k (headVertex Λ e j.1) - sgn j.2.2 * k (headVertex Λ e !j.1)| := fun j ↦ by
    by_cases h0 : hopAmp Λ e j q = 0
    · rw [h0, norm_zero, zero_mul]
      have := upSq_nonneg j.2.1 (q.1 (headVertex Λ e j.1))
      have := downSq_nonneg j.2.2 (q.1 (headVertex Λ e !j.1))
      positivity
    · rw [weightedOcc_hopCfg u Λ k (hloop e) h0]
      exact mul_le_mul_of_nonneg_right (norm_hopAmp_le Λ e j q) (abs_nonneg _)
  -- `|k_x - k_y| + k_x + k_y` is twice the larger weight
  have h1 : (|k (Λ.src e) - k (Λ.dst e)| + (k (Λ.src e) + k (Λ.dst e))) *
      (Boson.level (q.1 (Λ.src e)) + 1 + (Boson.level (q.1 (Λ.dst e)) + 1)) ≤
        2 * (1 + a) * (k (Λ.src e) * (Boson.level (q.1 (Λ.src e)) + 1) +
          k (Λ.dst e) * (Boson.level (q.1 (Λ.dst e)) + 1)) := by
    have h2 : |k (Λ.src e) - k (Λ.dst e)| + (k (Λ.src e) + k (Λ.dst e)) ≤
        2 * (1 + a) * k (Λ.src e) ∧
        |k (Λ.src e) - k (Λ.dst e)| + (k (Λ.src e) + k (Λ.dst e)) ≤
          2 * (1 + a) * k (Λ.dst e) := by
      have h3 := hk.src_le e
      have h4 := hk.dst_le e
      have h6 := mul_nonneg ha hx
      have h7 := mul_nonneg ha hy
      rcases le_total (k (Λ.src e)) (k (Λ.dst e)) with h5 | h5
      · rw [abs_of_nonpos (by linarith)]
        constructor <;> linarith
      · rw [abs_of_nonneg (by linarith)]
        constructor <;> linarith
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right h2.1 (by linarith))
      (mul_le_mul_of_nonneg_right h2.2 (by linarith))).trans_eq (by ring)
  calc _ = ‖t e‖ * ∑ j : Bool × Bool × Bool, ‖hopAmp Λ e j q‖ *
        |weightedOcc k (hopCfg u Λ e j q).1 - weightedOcc k q.1| := by
        simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inl, norm_mul, norm_orient,
          Fintype.sum_prod_type, Fintype.sum_bool]
        ring
    _ ≤ ‖t e‖ * ((|k (Λ.src e) - k (Λ.dst e)| + (k (Λ.src e) + k (Λ.dst e))) *
        (Boson.level (q.1 (Λ.src e)) + 1 + (Boson.level (q.1 (Λ.dst e)) + 1))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ key j).trans_eq ?_)
          (norm_nonneg _)
        have e1 : |(-1 : ℝ) * k (Λ.src e) - -1 * k (Λ.dst e)| = |k (Λ.src e) - k (Λ.dst e)| := by
          rw [← abs_neg]; congr 1; ring
        have e2 : |(1 : ℝ) * k (Λ.src e) - 1 * k (Λ.dst e)| = |k (Λ.src e) - k (Λ.dst e)| := by
          rw [one_mul, one_mul]
        have e3 : |(-1 : ℝ) * k (Λ.dst e) - -1 * k (Λ.src e)| = |k (Λ.src e) - k (Λ.dst e)| := by
          congr 1; ring
        have e4 : |(1 : ℝ) * k (Λ.dst e) - 1 * k (Λ.src e)| = |k (Λ.src e) - k (Λ.dst e)| := by
          rw [one_mul, one_mul, abs_sub_comm]
        have e5 : |(1 : ℝ) * k (Λ.src e) - -1 * k (Λ.dst e)| = k (Λ.src e) + k (Λ.dst e) := by
          rw [abs_of_nonneg (by linarith)]; ring
        have e6 : |(1 : ℝ) * k (Λ.dst e) - -1 * k (Λ.src e)| = k (Λ.src e) + k (Λ.dst e) := by
          rw [abs_of_nonneg (by linarith)]; ring
        have e7 : |(-1 : ℝ) * k (Λ.src e) - 1 * k (Λ.dst e)| = k (Λ.src e) + k (Λ.dst e) := by
          rw [abs_of_nonpos (by linarith)]; ring
        have e8 : |(-1 : ℝ) * k (Λ.dst e) - 1 * k (Λ.src e)| = k (Λ.src e) + k (Λ.dst e) := by
          rw [abs_of_nonpos (by linarith)]; ring
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, headVertex, Bool.not_true,
          Bool.not_false, sgn, upSq, downSq, e1, e2, e3, e4, e5, e6, e7, e8, Boson.level]
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)

omit [Fintype E] [Fintype P] in
/-- The creation and annihilation of pairs at one vertex change the weighted occupation at most at
the rate `2 |r_v| k_v (n_v + 1)`. -/
private theorem pair_rate_le (hk : ∀ v, 0 ≤ k v) (v : V) (q : Config Bool F V E) :
    ‖flowAmp Λ β r t (.inr (.inl v)) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inr (.inl v)) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β r t (.inr (.inl v)) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inr (.inl v)) q).1 - weightedOcc k q.1| ≤
      2 * (|r v| * (k v * (Boson.level (q.1 v) + 1))) := by
  have h1 : ‖Boson.sq (q.1 v false + 1) * Boson.sq (q.1 v true + 1)‖ *
      |weightedOcc k (Function.update q.1 v (q.1 v + e false + e true)) - weightedOcc k q.1| ≤
        ((q.1 v false : ℝ) + 1 + (q.1 v true + 1)) / 2 * (2 * k v) := by
    rw [weightedOcc_create, abs_of_nonneg (mul_nonneg two_pos.le (hk v))]
    have h2 := norm_pairAmp_le (q.1 v false + 1) (q.1 v true + 1)
    push_cast at h2
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg two_pos.le (hk v))
  have h2 : ‖Boson.sq (q.1 v true) * Boson.sq (q.1 v false)‖ *
      |weightedOcc k (Function.update q.1 v (q.1 v - e true - e false)) - weightedOcc k q.1| ≤
        ((q.1 v true : ℝ) + q.1 v false) / 2 * (2 * k v) := by
    by_cases h3 : q.1 v true = 0 ∨ q.1 v false = 0
    · have h4 : Boson.sq (q.1 v true) * Boson.sq (q.1 v false) = 0 := by
        rcases h3 with h3 | h3 <;> simp [h3]
      rw [h4, norm_zero, zero_mul]
      have := hk v
      positivity
    · rw [not_or] at h3
      rw [weightedOcc_annihilate k v h3.1 h3.2, abs_neg,
        abs_of_nonneg (mul_nonneg two_pos.le (hk v))]
      exact mul_le_mul_of_nonneg_right (norm_pairAmp_le _ _) (mul_nonneg two_pos.le (hk v))
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg (r v))
  simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inl, Sum.elim_inr,
    norm_mul (r v : ℂ), norm_mul (star (r v : ℂ)), norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_assoc, mul_assoc, ← mul_add]
  refine h3.trans_eq ?_
  rw [Boson.level]
  ring

/-- **The rate of the weighted occupation** is `(2 (1 + a) T + 2 R) (∑_v k_v n_v + S)`. -/
theorem weightedOcc_rate_le (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 ≤ a)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 ≤ T)
    (hR : ∀ v, |r v| ≤ R) (hR0 : 0 ≤ R) (hS : ∑ v, k v ≤ S) (q : Config Bool F V E) :
    ∑ j, (‖flowAmp Λ β r t j q‖ * |weightedOcc k (flowCfg u Λ plaq j q).1 - weightedOcc k q.1| +
        ‖flowAmpAdj Λ β r t j q‖ *
          |weightedOcc k (flowCfgAdj u Λ plaq j q).1 - weightedOcc k q.1|) ≤
      (2 * (1 + a) * T + 2 * R) * (weightedOcc k q.1 + S) := by
  set g : V → ℝ := fun v ↦ k v * (Boson.level (q.1 v) + 1) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v ↦
    mul_nonneg (hk.nonneg v) (by linarith [Boson.level_nonneg (q.1 v)])
  have h1 : ∑ v, g v ≤ weightedOcc k q.1 + S := by
    refine le_trans (le_of_eq ?_) (add_le_add_right hS _)
    rw [weightedOcc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hg, sum_eq_level]; ring
  have h2 : ∑ e, ∑ j : Bool × Bool, (‖flowAmp Λ β r t (.inl (e, j)) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inl (e, j)) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β r t (.inl (e, j)) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inl (e, j)) q).1 - weightedOcc k q.1|) ≤
      2 * (1 + a) * (T * ∑ v, g v) := by
    refine (Finset.sum_le_sum fun e _ ↦ hop_rate_le u Λ plaq hk ha hloop e q).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_mul_ends_le hloop hT hg0) (by positivity)
  have h3 : ∑ v, (‖flowAmp Λ β r t (.inr (.inl v)) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inr (.inl v)) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β r t (.inr (.inl v)) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inr (.inl v)) q).1 - weightedOcc k q.1|) ≤
      2 * (R * ∑ v, g v) := by
    refine (Finset.sum_le_sum fun v _ ↦ pair_rate_le u Λ plaq hk.nonneg v q).trans ?_
    rw [← Finset.mul_sum, Finset.mul_sum (a := R)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hR v) (hg0 v)) two_pos.le
  have h4 : ∀ p : P, ‖flowAmp Λ β r t (.inr (.inr p)) q‖ *
        |weightedOcc k (flowCfg u Λ plaq (.inr (.inr p)) q).1 - weightedOcc k q.1| +
      ‖flowAmpAdj Λ β r t (.inr (.inr p)) q‖ *
        |weightedOcc k (flowCfgAdj u Λ plaq (.inr (.inr p)) q).1 - weightedOcc k q.1| = 0 :=
    fun p ↦ by simp [flowCfg, flowCfgAdj]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun p _ ↦ h4 p, Finset.sum_const_zero, add_zero]
  refine (add_le_add h2 h3).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (1 + a) * T + 2 * R)))

omit [Fintype E] [Fintype P] in
/-- A term changes the weighted occupation at most by two. -/
theorem abs_weightedOcc_flowCfg_sub_le (hk : ∀ v, 0 ≤ k v) (hk1 : ∀ v, k v ≤ 1)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {j : (E × Bool × Bool) ⊕ (V ⊕ P)} {q : Config Bool F V E}
    (hj : flowAmp Λ β r t j q ≠ 0) :
    |weightedOcc k (flowCfg u Λ plaq j q).1 - weightedOcc k q.1| ≤ 2 := by
  rcases j with ⟨e, σ, τ⟩ | v | p
  · change |weightedOcc k (hopCfg u Λ e (true, σ, τ) q).1 - _| ≤ 2
    rw [weightedOcc_hopCfg u Λ k (hloop e) (right_ne_zero_of_mul hj), abs_le]
    have h1 := hk (headVertex Λ e true)
    have h2 := hk1 (headVertex Λ e true)
    have h3 := hk (headVertex Λ e !true)
    have h4 := hk1 (headVertex Λ e !true)
    cases σ <;> cases τ <;> simp only [sgn] <;> constructor <;> linarith
  · change |weightedOcc k (Function.update q.1 v _) - _| ≤ 2
    rw [weightedOcc_create, abs_of_nonneg (mul_nonneg two_pos.le (hk v))]
    linarith [hk1 v]
  · simp [flowCfg]

omit [DecidableEq V] [DecidableEq E] [AddCommGroup F] [Fintype E] in
/-- The occupations at the ends of a link, for weights with the value `1` at its beginning. -/
theorem linkOcc_le_weightedOcc (hk : IsLinkGradualWeight Λ.src Λ.dst a k) (ha : 0 ≤ a) {e : E}
    (he : Λ.src e ≠ Λ.dst e) (hk1 : k (Λ.src e) = 1) (q : Config Bool F V E) :
    linkOcc Λ e q ≤ (1 + a) * weightedOcc k q.1 := by
  have h4 := add_le_weightedOcc hk.nonneg q.1 he
  have h5 := hk.src_le e
  rw [sum_eq_level, sum_eq_level, hk1, one_mul] at h4
  rw [hk1] at h5
  have h6 := mul_le_mul_of_nonneg_right h5 (Boson.level_nonneg (q.1 (Λ.dst e)))
  have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + a)
  have h8 : 0 ≤ a * Boson.level (q.1 (Λ.src e)) := mul_nonneg ha (Boson.level_nonneg _)
  rw [linkOcc]
  linarith

/-- **The rate of a function of the flux** on the link `e` is
`|t_e| (2 (n_x + n_y) + 4) + ∑_p 2 |β_p| |flow_p(e)|`. -/
theorem flux_rate_le (hh : ∀ l, |h (l + u) - h l| ≤ 1)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (e : E) (q : Config Bool F V E) :
    ∑ j, (‖flowAmp Λ β r t j q‖ * |h ((flowCfg u Λ plaq j q).2 e) - h (q.2 e)| +
        ‖flowAmpAdj Λ β r t j q‖ * |h ((flowCfgAdj u Λ plaq j q).2 e) - h (q.2 e)|) ≤
      ‖t e‖ * (2 * linkOcc Λ e q + 4) + M := by
  have hh' : ∀ l, |h (l - u) - h l| ≤ 1 := fun l ↦ by
    have := hh (l - u)
    rwa [sub_add_cancel, abs_sub_comm] at this
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_eq_single e (fun e' _ he ↦ ?_) (by simp)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_norm_hopAmp_le Λ e q) (norm_nonneg _))
      have h1 : ∀ j : Bool × Bool × Bool, ‖hopAmp Λ e j q‖ *
          |h (step u j.1 (q.2 e)) - h (q.2 e)| ≤ ‖hopAmp Λ e j q‖ := fun j ↦
        mul_le_of_le_one_right (norm_nonneg _) (by
          obtain ⟨d, j⟩ := j
          cases d
          exacts [hh' _, hh _])
      calc _ = ‖t e‖ * ∑ j : Bool × Bool × Bool, ‖hopAmp Λ e j q‖ *
            |h (step u j.1 (q.2 e)) - h (q.2 e)| := by
            simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, hopCfg, Sum.elim_inl, norm_mul,
              norm_orient, Fintype.sum_prod_type, Fintype.sum_bool, Function.update_self]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h1 j) (norm_nonneg _)
    · simp [flowCfg, flowCfgAdj, hopCfg, Function.update_of_ne he.symm]
  · have h0 : ∀ v : V, ‖flowAmp Λ β r t (.inr (.inl v)) q‖ *
          |h ((flowCfg u Λ plaq (.inr (.inl v)) q).2 e) - h (q.2 e)| +
        ‖flowAmpAdj Λ β r t (.inr (.inl v)) q‖ *
          |h ((flowCfgAdj u Λ plaq (.inr (.inl v)) q).2 e) - h (q.2 e)| = 0 :=
      fun v ↦ by simp [flowCfg, flowCfgAdj]
    rw [Finset.sum_congr rfl fun v _ ↦ h0 v, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hM e)
    simp only [flowAmp, flowAmpAdj, flowCfg, flowCfgAdj, Sum.elim_inr, mul_one, norm_star]
    have h1 := abs_apply_add_zsmul_sub_le hh (q.2 e) ((plaq p).2.flow e)
    have h2 := abs_apply_add_zsmul_sub_le hh (q.2 e) (-(plaq p).2.flow e)
    rw [neg_smul, ← sub_eq_add_neg, Int.cast_neg, abs_neg] at h2
    rw [← mul_add, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end Rate

/-! ### Leakage at one vertex -/

variable {β : P → ℂ} {f : E → F → ℝ} {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ}
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- **The probability of a large occupation at one vertex**, without the volume. Let `T` bound the
sum of the hopping amplitudes `|t_e|` at every vertex and `R` the pair amplitudes `|r_v|`, and let
`k` be weights with values in `[0, 1]` and `k_v = 1` that change at most by the fraction `a` along
every link and have a sum of at most `S`. If `∑_w k_w n_w ≤ ℓ` in the state `x`, where `n_w` counts
particles and antiparticles, then the part of `e^{-iτH} x` with more than `N` particles and
antiparticles at the vertex `v` has norm at most `ε ‖x‖` for
`N + 1 + S ≥ (13/12) e^{(2 (1 + a) T + 2 R) |τ|} (ℓ + S + 2 log (1/ε))`. All electric and on-site
energies and all magnetic couplings are allowed. -/
theorem leakage_vertex {a T R S : ℝ} {k : V → ℝ} (hk : IsLinkGradualWeight Λ.src Λ.dst a k)
    (ha : 0 ≤ a) (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T)
    (hR : ∀ v, |r v| ≤ R) (hS : ∑ v, k v ≤ S) {v : V} (hk1 : k v = 1) {N : ℕ}
    {ℓ ε : ℝ} {x : ℓ²(Config Bool F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ weightedOcc k q.1 ≤ ℓ) (hε : 0 < ε) {τ : ℝ}
    (hN : 13 / 12 * Real.exp ((2 * (1 + a) * T + 2 * R) * |τ|) *
      (ℓ + S + 2 * Real.log (1 / ε)) ≤ N + 1 + S) :
    ‖evolution χ u hc Λ s plaq β f W r t hloop τ x -
        (cutoffSpace fun q ↦ q.1 v true + q.1 v false ≤ N).starProjection
          (evolution χ u hc Λ s plaq β f W r t hloop τ x)‖ ≤ ε * ‖x‖ := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun v _ ↦ hk.nonneg v).trans hS
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR v)
  have hγ : 0 < 2 * (1 + a) * T + 2 * R := by positivity
  have h1 := IsLinearRate.of_adjointPairs (ω := diagEnergy f W)
    (isAdjointPair_flowOp χ u hc Λ s plaq β r t hloop)
    (F := fun q ↦ weightedOcc k q.1 / 2) (γ := 2 * (1 + a) * T + 2 * R)
    (β := (2 * (1 + a) * T + 2 * R) * (S / 2))
    (fun q ↦ div_nonneg (weightedOcc_nonneg hk.nonneg q.1) two_pos.le)
    (fun j q hj ↦ by
      rw [← sub_div, abs_div, abs_two, div_le_one two_pos]
      exact abs_weightedOcc_flowCfg_sub_le u Λ plaq hk.nonneg hk.le_one hloop hj)
    fun q ↦ by
      have h2 := weightedOcc_rate_le u Λ plaq (β := β) hk ha hloop hT hT0.le hR hR0 hS q
      simp only [← sub_div, abs_div, abs_two, mul_div_assoc', ← add_div, ← Finset.sum_div]
      rw [div_le_div_iff_of_pos_right two_pos]
      linarith
  rw [← hermitianHamiltonian_eq_flowOp] at h1
  have h2 := mul_div_cancel_left₀ (S / 2) hγ.ne'
  refine h1.leakage_le_of_cutoff hγ.le (by positivity)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W r t hloop)
    (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop) (ℓ := ℓ / 2)
    (fun q hq ↦ hx q fun h ↦ hq (div_le_div_of_nonneg_right h two_pos.le))
    (Λ := (N + 1) / 2) (fun q hq ↦ ?_) hγ hε (by positivity) (by rw [h2]; linarith)
  have h3 := mul_sum_le_weightedOcc hk.nonneg q.1 v
  rw [hk1, one_mul, Fintype.sum_bool] at h3
  refine div_le_div_of_nonneg_right (le_trans ?_ h3) two_pos.le
  exact_mod_cast not_le.mp hq

/-! ### The error of the truncated evolution -/

section Truncation

variable {a T M R S η : ℝ} {h : F → ℝ} {U' : UnitaryFlow ℓ²(Config Bool F V E, ℂ)}
  {N : ℕ} {K : Set F} {p : Config Bool F V E → Prop} [DecidablePred p]
  (hp : ∀ q, p q ↔ (∀ v i, q.1 v i ≤ N) ∧ ∀ e, q.2 e ∈ K)
  (hU' : IsGeneratedBy (configBasis Bool F V E) U' (cutoffEnd (configBasis Bool F V E) p *
    hermitianHamiltonian χ u hc Λ s plaq β f W r t * cutoffEnd (configBasis Bool F V E) p))
include hp hU'

/-- **The error of a truncation of the occupations and fluxes.** Consider the Hamiltonian `H` with
arbitrary electric and on-site energies on any finite lattice, and let `U'` be generated by
`p H p` for the projection `p` onto the configurations with at most `N` particles and `N`
antiparticles at every vertex and every flux in the set `K`. For `K` the set of all fluxes only the
matter is truncated. Let

* `T` bound the sum of the hopping amplitudes `|t_e|` at every vertex, `R` the pair amplitudes
  `|r_v|`, and `M` the sum `∑_p 2 |β_p| |flow_p(e)|` for every link;
* `k_v`, for every vertex `v`, be weights with values in `[0, 1]` and `k_v(v) = 1` that change by at
  most the fraction `a` along every link and have a sum of at most `S`;
* `h ≥ 0` be a function of the fluxes with `|h(l + u) - h(l)| ≤ 1`, and `0 ≤ η ≤ 1` with
  `η |flow_p(e)| ≤ 3`, and `η h ≥ N + 1` outside `K`.

If the initial state `x` has `∑_w k_v(w) n_w ≤ ℓ` for every vertex, where `n_w` counts particles and
antiparticles, and `η h(l_e) ≤ r₀` on every link, then `‖e^{-iτH} x - e^{-iτpHp} x‖ ≤ ε ‖x‖` for
`N + 1 + B ≥ (13/6) e^{γ|τ|} (ℓ + r₀ + B + 3 (γ|τ| + Q))`,
`Q = log (4 (|V| + |E|) (1 + (24T + 6R + M)|τ|) / (3ε))`, with the rate
`γ = 2 (1 + a) (1 + η) T + 2 R` and `B = ((2 (1 + a) T + 2 R) S + η (4T + M)) / γ`. -/
theorem truncation [Nonempty V] {k : V → V → ℝ}
    (hk : ∀ v, IsLinkGradualWeight Λ.src Λ.dst a (k v)) (ha : 0 ≤ a)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T)
    (hR : ∀ v, |r v| ≤ R) (hk1 : ∀ v, k v v = 1) (hS : ∀ v, ∑ w, k v w ≤ S) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hh0 : ∀ l, 0 ≤ h l) (hh1 : ∀ l, |h (l + u) - h l| ≤ 1)
    (hη2 : ∀ p e, η * |((plaq p).2.flow e : ℝ)| ≤ 3)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (hM0 : 0 ≤ M)
    (hK : ∀ l ∉ K, (N : ℝ) + 1 ≤ η * h l) {ℓ r₀ ε : ℝ} {x : ℓ²(Config Bool F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (∀ v, weightedOcc (k v) q.1 ≤ ℓ) ∧ ∀ e, η * h (q.2 e) ≤ r₀)
    (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r₀) (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hN : 13 / 6 * Real.exp ((2 * (1 + a) * (1 + η) * T + 2 * R) * |τ|) *
      (ℓ + r₀ + ((2 * (1 + a) * T + 2 * R) * S + η * (4 * T + M)) /
          (2 * (1 + a) * (1 + η) * T + 2 * R) +
        3 * ((2 * (1 + a) * (1 + η) * T + 2 * R) * |τ| +
          Real.log (4 * (Fintype.card V + Fintype.card E) * (1 + (24 * T + 6 * R + M) * |τ|) /
            (3 * ε)))) ≤
      N + 1 + ((2 * (1 + a) * T + 2 * R) * S + η * (4 * T + M)) /
        (2 * (1 + a) * (1 + η) * T + 2 * R)) :
    ‖evolution χ u hc Λ s plaq β f W r t hloop τ x - U' τ x‖ ≤ ε * ‖x‖ := by
  classical
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun w _ ↦ (hk (Classical.arbitrary V)).nonneg w).trans
    (hS _)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (Classical.arbitrary V))
  set γ := 2 * (1 + a) * (1 + η) * T + 2 * R with hγdef
  have hγ : 0 < γ := by positivity
  set B₀ := (2 * (1 + a) * T + 2 * R) * S + η * (4 * T + M) with hB₀
  have hB0 : 0 ≤ B₀ := by positivity
  -- one function for each vertex and one for each link
  let Fn : V ⊕ E → Config Bool F V E → ℝ := Sum.elim (fun v q ↦ weightedOcc (k v) q.1 / 3)
    fun e q ↦ (weightedOcc (k (Λ.src e)) q.1 + η * h (q.2 e)) / 3
  let Pn : V ⊕ E → Config Bool F V E → Prop := Sum.elim (fun v q ↦ ∀ i, q.1 v i ≤ N)
    fun e q ↦ q.2 e ∈ K
  let Sn : (E × Bool × Bool) ⊕ (V ⊕ P) → Finset (V ⊕ E) :=
    Sum.elim (fun j ↦ {.inl (Λ.src j.1), .inl (Λ.dst j.1), .inr j.1})
      (Sum.elim (fun v ↦ {.inl v})
        fun p ↦ Finset.univ.filter fun i ↦ ∃ e, i = .inr e ∧ (plaq p).2.flow e ≠ 0)
  have hocc := fun v q ↦ weightedOcc_nonneg (hk v).nonneg (q : Config Bool F V E).1
  have hgen := isGeneratedBy_evolution χ u hc Λ s plaq β f W r t hloop
  have hsa := isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop
  rw [hermitianHamiltonian_eq_flowOp] at hgen hsa hU'
  refine IsGeneratedBy.truncation_of_adjointPairs (I := V ⊕ E)
    (isAdjointPair_flowOp χ u hc Λ s plaq β r t hloop) (P := Pn) (fun q ↦ ?_) (S := Sn)
    (fun j q hj i hi ↦ ?_) (C := Sum.elim (fun j ↦ ‖t j.1‖ * (N + 1))
      (Sum.elim (fun v ↦ |r v| * (N + 1)) fun p ↦ ‖β p‖)) ?_ ?_
    hgen hsa hU' (F := Fn) (γ := γ) (β := B₀ / 3)
    (ℓ := (ℓ + r₀) / 3) (Λ := (N + 1) / 3) (c := 24 * T + 6 * R + M) ?_ ?_ ?_ hγ (by positivity)
    ?_ (by positivity) ?_ (fun i q hq ↦ hx q fun h1 ↦ hq ?_) (by positivity) (by positivity) hε
    hε1 (by
      rw [Fintype.card_sum, Nat.cast_add, div_right_comm B₀]
      linarith)
  · rw [hp]
    exact ⟨fun h1 i ↦ by rcases i with v | e; exacts [h1.1 v, h1.2 e],
      fun h1 ↦ ⟨fun v ↦ h1 (.inl v), fun e ↦ h1 (.inr e)⟩⟩
  · -- a term changes only the conditions at its vertices and links
    rcases j with ⟨e, σ, σ'⟩ | v' | p'
    · simp only [Sn, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases i with v | e'
      · have h1 : v ≠ Λ.src e := fun h ↦ hi.1 (by rw [h])
        have h2 : v ≠ Λ.dst e := fun h ↦ hi.2.1 (by rw [h])
        simp [Pn, flowCfg, hopCfg, headVertex, Function.update_of_ne h1, Function.update_of_ne h2]
      · have h1 : e' ≠ e := fun h ↦ hi.2.2 (by rw [h])
        simp [Pn, flowCfg, hopCfg, Function.update_of_ne h1]
    · rcases i with v | e'
      · have h1 : v ≠ v' := fun h ↦ hi (by simp [Sn, h])
        simp [Pn, flowCfg, Function.update_of_ne h1]
      · exact Iff.rfl
    · rcases i with v | e'
      · exact Iff.rfl
      · have h1 : (plaq p').2.flow e' = 0 := by
          by_contra h2
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', rfl, h2⟩)
        simp [Pn, flowCfg, h1]
  · rintro (e | v | p')
    · exact mul_nonneg (norm_nonneg _) (by positivity)
    · exact mul_nonneg (abs_nonneg _) (by positivity)
    · exact norm_nonneg _
  · intro j q hq
    rw [hp, hp] at hq
    exact norm_flowAmp_le_of_le u Λ plaq hloop (hq.imp (fun h1 ↦ h1.1) fun h1 ↦ h1.1)
  · rintro (v | e) q
    · exact div_nonneg (hocc v q) three_pos.le
    · exact div_nonneg (add_nonneg (hocc _ q) (mul_nonneg hη (hh0 _))) three_pos.le
  · -- every term changes the functions at most by one
    rintro (v | e) j q hj
    · simp only [Fn, Sum.elim_inl]
      rw [← sub_div, abs_div, abs_of_pos (three_pos (α := ℝ)), div_le_one three_pos]
      exact (abs_weightedOcc_flowCfg_sub_le u Λ plaq (hk v).nonneg (hk v).le_one hloop hj).trans
        (by norm_num)
    · have h1 : (weightedOcc (k (Λ.src e)) (flowCfg u Λ plaq j q).1 +
            η * h ((flowCfg u Λ plaq j q).2 e)) -
          (weightedOcc (k (Λ.src e)) q.1 + η * h (q.2 e)) =
          (weightedOcc (k (Λ.src e)) (flowCfg u Λ plaq j q).1 - weightedOcc (k (Λ.src e)) q.1) +
            η * (h ((flowCfg u Λ plaq j q).2 e) - h (q.2 e)) := by ring
      simp only [Fn, Sum.elim_inr]
      rw [← sub_div, abs_div, abs_of_pos (three_pos (α := ℝ)), div_le_one three_pos, h1]
      have h2 := abs_weightedOcc_flowCfg_sub_le u Λ plaq (hk (Λ.src e)).nonneg
        (hk (Λ.src e)).le_one hloop hj
      rcases j with ⟨e', j⟩ | v | p'
      · refine (abs_add_le _ _).trans ?_
        have h3 : |h ((flowCfg u Λ plaq (.inl (e', j)) q).2 e) - h (q.2 e)| ≤ 1 := by
          rcases eq_or_ne e' e with rfl | he
          · simpa [flowCfg, hopCfg, step] using hh1 (q.2 e')
          · simp [flowCfg, hopCfg, Function.update_of_ne he.symm]
        rw [abs_mul, abs_of_nonneg hη]
        have h4 := mul_le_mul hη1 h3 (abs_nonneg _) zero_le_one
        linarith
      · simp only [flowCfg, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, add_zero] at h2 ⊢
        linarith
      · have h3 := abs_apply_add_zsmul_sub_le hh1 (q.2 e) ((plaq p').2.flow e)
        simp only [flowCfg, Sum.elim_inr, sub_self, zero_add, abs_mul, abs_of_nonneg hη]
        exact (mul_le_mul_of_nonneg_left h3 hη).trans (hη2 p' e)
  · -- the rates
    rintro (v | e) q
    · have h1 := weightedOcc_rate_le u Λ plaq (β := β) (hk v) ha hloop hT hT0.le hR hR0 (hS v) q
      have h2 : 0 ≤ 2 * (1 + a) * η * T * weightedOcc (k v) q.1 := by
        have := hocc v q; positivity
      have h3 : 0 ≤ η * (4 * T + M) := by positivity
      simp only [Fn, Sum.elim_inl, ← sub_div, abs_div, abs_of_pos (three_pos (α := ℝ)),
        mul_div_assoc', ← add_div, ← Finset.sum_div]
      rw [div_le_div_iff_of_pos_right three_pos]
      refine h1.trans ?_
      rw [hγdef, hB₀]
      linarith
    · have h1 := weightedOcc_rate_le u Λ plaq (β := β) (hk (Λ.src e)) ha hloop hT hT0.le hR hR0
        (hS (Λ.src e)) q
      have h2 := mul_le_mul_of_nonneg_left (flux_rate_le u Λ plaq (r := r) (t := t) hh1 hM e q) hη
      -- the occupations at the ends of the link
      have h3 := linkOcc_le_weightedOcc Λ (hk (Λ.src e)) ha (hloop e) (hk1 (Λ.src e)) q
      have h4 : ‖t e‖ * (2 * linkOcc Λ e q + 4) ≤
          T * (2 * ((1 + a) * weightedOcc (k (Λ.src e)) q.1) + 4) :=
        mul_le_mul (le_of_sum_ends_le (fun _ ↦ norm_nonneg _) hT e) (by linarith)
          (by linarith [linkOcc_nonneg Λ e q]) hT0.le
      have h5 := mul_le_mul_of_nonneg_left h4 hη
      have h6 : 0 ≤ γ * (η * h (q.2 e)) := by have := hh0 (q.2 e); positivity
      simp only [Fn, Sum.elim_inr, ← sub_div, abs_div, abs_of_pos (three_pos (α := ℝ)),
        mul_div_assoc', ← add_div, ← Finset.sum_div]
      rw [div_le_div_iff_of_pos_right three_pos]
      refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (add_le_add (mul_le_mul_of_nonneg_left (abs_add_mul_sub_le hη) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_add_mul_sub_le hη) (norm_nonneg _))).trans_eq ?_
        ring
      · rw [mul_add γ]
        refine le_trans ?_ (le_of_eq (add_right_comm _ _ _))
        refine le_add_of_le_of_nonneg ?_ h6
        rw [hγdef, hB₀]
        linarith
  · rintro (v | e) q hq
    · have h1 := mul_sum_le_weightedOcc (hk v).nonneg q.1 v
      rw [hk1, one_mul] at h1
      refine div_le_div_of_nonneg_right (le_trans ?_ h1) three_pos.le
      obtain ⟨i, hi⟩ := not_forall.mp hq
      have h2 : (N : ℝ) + 1 ≤ q.1 v i := by exact_mod_cast not_le.mp hi
      exact h2.trans (Finset.single_le_sum (f := fun i ↦ (q.1 v i : ℝ))
        (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    · exact div_le_div_of_nonneg_right ((hK _ hq).trans (le_add_of_nonneg_left (hocc _ q)))
        three_pos.le
  · -- the amplitudes at one vertex or link
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : M ≤ M * ((N + 1) / 3 + 1) := le_mul_of_one_le_right hM0 (by linarith)
    have h2 : 0 ≤ R * (N + 1) := by positivity
    have h3 : 0 ≤ T * (N + 1) := by positivity
    rintro (v | e)
    · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sn, Sum.elim_inl, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, reduceCtorEq, or_false, Finset.mem_filter, Finset.mem_univ, true_and,
        false_and, exists_false, ite_false, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Finset.sum_ite_eq, ite_true,
        nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul]
      have h4 : ∑ e with v = Λ.src e ∨ v = Λ.dst e, ‖t e‖ ≤ T := by
        simpa only [eq_comm (a := v)] using hT v
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ N + 1)
      have h6 := mul_le_mul_of_nonneg_right (hR v) (by positivity : (0 : ℝ) ≤ N + 1)
      push_cast
      linarith
    · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sn, Sum.elim_inl, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, false_or, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.sum_ite_eq, ite_true, exists_eq_left', ite_false, Finset.sum_const_zero, zero_add,
        Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul,
        ← Finset.mul_sum]
      have h4 := mul_le_mul_of_nonneg_right (le_of_sum_ends_le (fun _ ↦ norm_nonneg _) hT e)
        (by positivity : (0 : ℝ) ≤ N + 1)
      have h5 : ∑ p', (if (plaq p').2.flow e ≠ 0 then 2 * ‖β p'‖ else 0) ≤ M :=
        (Finset.sum_le_sum fun p' _ ↦ by
          split_ifs with h5
          · refine le_mul_of_one_le_right (by positivity) ?_
            exact_mod_cast Int.one_le_abs h5
          · positivity).trans (hM e)
      push_cast
      linarith
  · rcases i with v | e
    · exact div_le_div_of_nonneg_right ((h1.1 v).trans (le_add_of_nonneg_right hr)) three_pos.le
    · exact div_le_div_of_nonneg_right (add_le_add (h1.1 _) (h1.2 e)) three_pos.le

/-- **The cutoffs on a hypercubic lattice.** Let every vertex `v` see the vertices at different
displacements `φ_v(w) ∈ ℤ^D`, `φ_v(v) = 0`, and let every link change `∑_i |φ_v(·)_i|` by at most
one; this holds for every finite part of `ℤ^D` and for the torus (`ManyBody.torusShift`). Let every
vertex have at most `k` particles and antiparticles together in the initial state `x`, and let
`h(l_e) ≤ r₀` on every link. With `γ = 8 T + 2 R`, the evolution with at most `N` particles and `N`
antiparticles at every vertex and the fluxes of `K` has an error of at most `ε ‖x‖` if
`N + 1 ≥ (13/6) e^{γ|τ|} ((k + 1) 3^D + r₀ + M / (8 T) + 1 + 3 (γ|τ| + Q))`,
`Q = log (4 (|V| + |E|) (1 + (24T + 6R + M)|τ|) / (3ε))`, and `h ≥ N + 1` outside `K`: the cutoffs
depend on the volume only through its logarithm, and grow exponentially with the time. All electric
and on-site energies are allowed. -/
theorem truncation_cubic [Nonempty V] {D : ℕ} {φ : V → V → Fin D → ℤ}
    (hφ : ∀ v, Function.Injective (φ v)) (hφ0 : ∀ v, φ v v = 0)
    (hφ1 : ∀ v e, |((∑ i, (φ v (Λ.src e) i).natAbs : ℕ) : ℤ) -
      (∑ i, (φ v (Λ.dst e) i).natAbs : ℕ)| ≤ 1)
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 < T) (hR : ∀ v, |r v| ≤ R)
    (hh0 : ∀ l, 0 ≤ h l) (hh1 : ∀ l, |h (l + u) - h l| ≤ 1)
    (hflow : ∀ p e, |((plaq p).2.flow e : ℝ)| ≤ 3)
    (hM : ∀ e, ∑ p, 2 * ‖β p‖ * |((plaq p).2.flow e : ℝ)| ≤ M) (hM0 : 0 ≤ M)
    (hK : ∀ l ∉ K, (N : ℝ) + 1 ≤ h l) {k : ℕ} {r₀ ε : ℝ} {x : ℓ²(Config Bool F V E, ℂ)}
    (hx : x ∈ cutoffSpace fun q ↦ (∀ v, q.1 v true + q.1 v false ≤ k) ∧ ∀ e, h (q.2 e) ≤ r₀)
    (hr : 0 ≤ r₀) (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hN : 13 / 6 * Real.exp ((8 * T + 2 * R) * |τ|) *
      ((k + 1) * 3 ^ D + r₀ + M / (8 * T) + 1 + 3 * ((8 * T + 2 * R) * |τ| +
        Real.log (4 * (Fintype.card V + Fintype.card E) * (1 + (24 * T + 6 * R + M) * |τ|) /
          (3 * ε)))) ≤ N + 1) :
    ‖evolution χ u hc Λ s plaq β f W r t hloop τ x - U' τ x‖ ≤ ε * ‖x‖ := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (Classical.arbitrary V))
  choose w hw hw1 hwS using fun v ↦ exists_isLinkGradualWeight_cubic (hφ v) (hφ1 v) one_pos
  have e1 : (1 + 2 * 1 : ℝ) ^ D = 3 ^ D := by norm_num
  simp only [div_one, e1] at hw hwS
  have e2 : 2 * (1 + 1) * (1 + 1) * T + 2 * R = 8 * T + 2 * R := by ring
  have hS0 : (0 : ℝ) ≤ 3 ^ D := by positivity
  set B := ((2 * (1 + 1) * T + 2 * R) * 3 ^ D + 1 * (4 * T + M)) / (8 * T + 2 * R) with hB
  have hB1 : B ≤ 3 ^ D + 1 + M / (8 * T) := by
    rw [hB, div_le_iff₀ (by positivity)]
    have h1 : M / (8 * T) * (8 * T) = M := div_mul_cancel₀ _ (by positivity)
    have h2 : 0 ≤ M / (8 * T) * (2 * R) := by positivity
    have h3 : 0 ≤ T * 3 ^ D := by positivity
    linarith
  have hB2 : 0 ≤ B := by positivity
  refine truncation χ u hc Λ s plaq hloop hp hU' (a := 1) (η := 1) (S := 3 ^ D) hw zero_le_one hT
    hT0 hR (fun v ↦ hw1 v v (hφ0 v)) hwS zero_le_one le_rfl hh0 hh1
    (fun p e ↦ by rw [one_mul]; exact hflow p e) hM hM0 (fun l hl ↦ by rw [one_mul]; exact hK l hl)
    (ℓ := k * 3 ^ D) (r₀ := r₀)
    (fun q hq ↦ hx q fun h1 ↦ hq ⟨fun v ↦ weightedOcc_le (hw v).nonneg (Nat.cast_nonneg k)
      (fun v ↦ ?_) (hwS v), fun e ↦ by rw [one_mul]; exact h1.2 e⟩) (by positivity) hr hε hε1 ?_
  · rw [Fintype.sum_bool]
    exact_mod_cast h1.1 v
  · rw [e2, ← hB]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hN.trans (by linarith))
    linarith

end Truncation

end ChargedScalar

end LGT

end
