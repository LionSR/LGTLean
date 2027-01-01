/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalFluxTail
import LGTLean.Gauge.Forest
import LGTLean.Gauge.Lattices.HypercubicOpenDistance

/-!
# The energy of static charges in compact QED

Let `E_q` be the least energy of compact QED on a finite lattice among the states with the static
charges `q`, `div l = q`, and `E₀` the ground state energy, which is that of the sector without
charges. For every real function `u` of the vertices

`E_q - E₀ ≥ g² (Σ_v u_v q_v - ½ Σ_e (u_{src e} - u_{dst e})²)`

(`LGT.CompactQED.add_le_groundEnergy_charges`). The largest value of the right-hand side is the
classical electrostatic energy `(g²/2) Σ_v u_v q_v` of the charges on the lattice, `u` the solution
of Poisson's equation (`LGT.CompactQED.add_coulomb_le_groundEnergy_charges`):
**the static potential of compact QED is at least the lattice Coulomb potential**, at every
coupling, on every lattice and with any loops as plaquettes. The magnetic term, and with it the
compactness of the gauge group, can only increase the energy of charges.

A lower bound that needs no solution of Poisson's equation uses the surfaces of equal distance from
a vertex: if `Q_r` is the total charge at distance at most `r` and at most `n_r` links lead from
distance `r` to distance `r + 1`, then

`E_q - E₀ ≥ (g²/2) Σ_r Q_r² / n_r`

(`LGT.CompactQED.add_cuts_le_groundEnergy_charges`), the inequality of Nash and Williams for the
resistance of a network. On the open hypercubic lattice `n_r = 2 d (2r + 1)^{d-1}` for the distance
`max_i |x_i - y_i|`. In two space dimensions the sum diverges: a charge `q₀` with no other charge at
distance less than `R` satisfies

`E_q - E₀ ≥ (g²/16) q₀² log(2R + 1)`

(`LGT.CompactQED.add_log_le_groundEnergy_charges`): **in 2 + 1 dimensions the energy of separated
charges grows at least logarithmically at every coupling**, uniformly in the size of the lattice.

For compact QED in three Euclidean dimensions with the action of Villain, Göpfert and Mack proved a
stronger statement, a linear potential at every coupling (Commun. Math. Phys. 82, 545 (1981)). The
bounds here are weaker in two space dimensions, but hold on every lattice, for the Hamiltonian of
arXiv:1503.02312, `eq:abKS` (line 726), and with explicit constants. The proof is the choice
`a_e = u_{src e} - u_{dst e}` in `LGT.CompactQED.groundEnergy_le_background`; it and the constants
are the library's own.

## Main results

* `LGT.CompactQED.add_le_groundEnergy_charges`,
  `LGT.CompactQED.add_coulomb_le_groundEnergy_charges` — **the static potential is at least the
  Coulomb potential**.
* `LGT.CompactQED.add_cuts_le_groundEnergy_charges` — the bound by surfaces.
* `LGT.CompactQED.add_log_le_groundEnergy_charges` — **logarithmic confinement in 2 + 1
  dimensions**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset FluxTail Real

namespace CompactQED

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- Diamagnetic lower bound with a linear constraint on the flux.
The constraint can fix a winding, a charge, or any linear combination. -/
theorem add_le_groundEnergy_linear [Finite V] (hg : g ≠ 0) {S : Set (E → ℤ)}
    (hS : S.Nonempty) (a : E → ℝ) {c : ℝ} (hc : ∀ l ∈ S, ∑ e, a e * l e = c) :
    (hopData Λ plaq g).groundEnergy Set.univ + g ^ 2 * (c - (∑ e, a e ^ 2) / 2) ≤
      (hopData Λ plaq g).groundEnergy S := by
  classical
  let := Fintype.ofFinite V
  refine le_groundEnergy hS fun y hy ↦ ?_
  have hsum : Summable fun l : E → ℤ ↦ (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2 := by
    refine summable_of_hasFiniteSupport (hy.1.subset fun l hl ↦ ?_)
    rw [Function.mem_support] at hl ⊢
    intro h
    exact hl (by rw [h]; simp)
  have h1 := (mul_le_mul_of_nonneg_right (groundEnergy_le_background (Λ := Λ) (plaq := plaq) hg a)
    (sq_nonneg ‖y‖)).trans (groundEnergy_mul_le (diag_backgroundData_nonneg a) _
      ⟨hy.1, fun _ _ ↦ Set.mem_univ _⟩)
  rw [energy_backgroundData a hsum] at h1
  have h2 : ∑ e, a e * meanFlux y e = c * ‖y‖ ^ 2 := by
    rw [← (hasSum_linear_mul_norm_sq a hsum).tsum_eq, ← tsum_norm_sq, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : y l = 0
    · simp [hl]
    · rw [hc l (hy.2 hl)]
  rw [h2] at h1
  linarith

/-- **The energy of static charges is at least their electrostatic energy**, in the form with a
potential. For charges `q` for which Gauss' law `div l = q` has a solution and every real function
`u` of the vertices, the least energy with the charges `q` is at least
`E₀ + g² (Σ_v u_v q_v - ½ Σ_e (u_{src e} - u_{dst e})²)`, `E₀` the ground state energy. -/
theorem add_le_groundEnergy_charges (hg : g ≠ 0) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) (u : V → ℝ) :
    (hopData Λ plaq g).groundEnergy Set.univ +
        g ^ 2 * (∑ v, u v * q v - (∑ e, (u (Λ.src e) - u (Λ.dst e)) ^ 2) / 2) ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  refine add_le_groundEnergy_linear (S := {l | ∀ v, Λ.divergence l v = q v}) hg hq
    (fun e ↦ u (Λ.src e) - u (Λ.dst e)) fun l hl ↦ ?_
  have h := Λ.sum_divergence_zsmul l u
  simp only [zsmul_eq_mul'] at h
  rw [← h]
  exact sum_congr rfl fun v _ ↦ by rw [hl v]

/-- **The static potential of compact QED is at least the lattice Coulomb potential.** If `u` solves
Poisson's equation on the lattice with the charges `q`, `div (du) = q` for
`(du)_e = u_{src e} - u_{dst e}`, then the least energy with the charges `q` is at least
`E₀ + (g²/2) Σ_v u_v q_v`, the classical electrostatic energy. -/
theorem add_coulomb_le_groundEnergy_charges (hg : g ≠ 0) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) {u : V → ℝ}
    (hu : ∀ v, Λ.divergence (fun e ↦ u (Λ.src e) - u (Λ.dst e)) v = q v) :
    (hopData Λ plaq g).groundEnergy Set.univ + g ^ 2 / 2 * ∑ v, u v * q v ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  have h := add_le_groundEnergy_charges (plaq := plaq) hg hq u
  have h1 : ∀ f : E → V, ∑ v, u v * (∑ e, if f e = v then u (Λ.src e) - u (Λ.dst e) else 0) =
      ∑ e, u (f e) * (u (Λ.src e) - u (Λ.dst e)) := fun f ↦ by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [sum_eq_single (f e) (fun v _ hv ↦ by rw [ite_eq_right hv.symm, mul_zero])
      (by simp), ite_eq_left rfl]
  have h2 : ∑ v, u v * q v = ∑ e, (u (Λ.src e) - u (Λ.dst e)) ^ 2 := by
    simp_rw [← hu, Lattice.divergence, mul_sub, sum_sub_distrib]
    rw [h1, h1, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [← h2] at h
  linarith

/-! ### The bound by surfaces -/

/-- **The energy of static charges and the surfaces around a vertex**, the inequality of Nash and
Williams. Let `δ` be a function of the vertices with values in the natural numbers, for example the
distance from a vertex, that changes by at most one along a link, let at most `n_r` links lead from
`δ = r` to `δ = r + 1` or back, and let `Q_r` be the total charge in `δ ≤ r`. Then the least energy
with the charges `q` is at least `E₀ + (g²/2) Σ_{r < R} Q_r² / n_r`. -/
theorem add_cuts_le_groundEnergy_charges (hg : g ≠ 0) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) {δ : V → ℕ}
    (hδ : ∀ e, δ (Λ.src e) ≤ δ (Λ.dst e) + 1 ∧ δ (Λ.dst e) ≤ δ (Λ.src e) + 1) {R : ℕ} {n : ℕ → ℕ}
    (hn : ∀ r < R, (univ.filter fun e ↦ (δ (Λ.src e) = r ∧ δ (Λ.dst e) = r + 1) ∨
      (δ (Λ.dst e) = r ∧ δ (Λ.src e) = r + 1)).card ≤ n r) :
    (hopData Λ plaq g).groundEnergy Set.univ +
        g ^ 2 / 2 * ∑ r ∈ range R, (∑ v, if δ v ≤ r then (q v : ℝ) else 0) ^ 2 / n r ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  set Q : ℕ → ℝ := fun r ↦ ∑ v, if δ v ≤ r then (q v : ℝ) else 0 with hQ
  set c : ℕ → ℝ := fun r ↦ Q r / n r with hc
  set h : ℕ → ℝ := fun m ↦ ∑ r ∈ range R, if m ≤ r then c r else 0 with hh
  -- the change of the potential along a link
  have hstep : ∀ m, h m - h (m + 1) = if m < R then c m else 0 := fun m ↦ by
    simp only [hh, ← sum_sub_distrib]
    have h1 : ∀ r, ((if m ≤ r then c r else 0) - if m + 1 ≤ r then c r else 0) =
        if m = r then c r else 0 := fun r ↦ by
      rcases lt_trichotomy m r with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left (by omega), ite_eq_right h.ne, sub_self]
      · rw [ite_eq_left h.le, ite_eq_right (by omega), ite_eq_left h, sub_zero]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne', sub_self]
    simp_rw [h1, sum_ite_eq, mem_range]
  have hsq : ∀ e, (h (δ (Λ.src e)) - h (δ (Λ.dst e))) ^ 2 ≤ ∑ r ∈ range R,
      if (δ (Λ.src e) = r ∧ δ (Λ.dst e) = r + 1) ∨ (δ (Λ.dst e) = r ∧ δ (Λ.src e) = r + 1)
        then c r ^ 2 else 0 := fun e ↦ by
    have h0 : ∀ r ∈ range R, 0 ≤ if (δ (Λ.src e) = r ∧ δ (Λ.dst e) = r + 1) ∨
        (δ (Λ.dst e) = r ∧ δ (Λ.src e) = r + 1) then c r ^ 2 else 0 := fun r _ ↦ by
      split_ifs <;> positivity
    have h1 : ∀ m, ((δ (Λ.src e) = m ∧ δ (Λ.dst e) = m + 1) ∨
        (δ (Λ.dst e) = m ∧ δ (Λ.src e) = m + 1)) → (if m < R then c m else 0) ^ 2 ≤
          ∑ r ∈ range R, if (δ (Λ.src e) = r ∧ δ (Λ.dst e) = r + 1) ∨
            (δ (Λ.dst e) = r ∧ δ (Λ.src e) = r + 1) then c r ^ 2 else 0 := fun m hm ↦ by
      by_cases hmR : m < R
      · rw [ite_eq_left hmR]
        refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_range.2 hmR))
        rw [ite_eq_left hm]
      · rw [ite_eq_right hmR, zero_pow two_ne_zero]
        exact sum_nonneg h0
    obtain ⟨h2, h3⟩ := hδ e
    rcases lt_trichotomy (δ (Λ.src e)) (δ (Λ.dst e)) with h4 | h4 | h4
    · have h5 : δ (Λ.dst e) = δ (Λ.src e) + 1 := by omega
      have h6 := h1 _ (Or.inl ⟨rfl, h5⟩)
      rwa [← hstep, ← h5] at h6
    · have h5 : h (δ (Λ.src e)) - h (δ (Λ.dst e)) = 0 := by rw [h4, sub_self]
      rw [h5, zero_pow two_ne_zero]
      exact sum_nonneg h0
    · have h5 : δ (Λ.src e) = δ (Λ.dst e) + 1 := by omega
      have h6 := h1 _ (Or.inr ⟨rfl, h5⟩)
      rwa [← hstep, ← h5, ← neg_sq, neg_sub] at h6
  -- the energy of the potential
  have h1 : ∑ e, (h (δ (Λ.src e)) - h (δ (Λ.dst e))) ^ 2 ≤ ∑ r ∈ range R, Q r ^ 2 / n r := by
    refine (sum_le_sum fun e _ ↦ hsq e).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun r hr ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : ((univ.filter fun e ↦ (δ (Λ.src e) = r ∧ δ (Λ.dst e) = r + 1) ∨
      (δ (Λ.dst e) = r ∧ δ (Λ.src e) = r + 1)).card : ℝ) ≤ n r := by
        exact_mod_cast hn r (mem_range.1 hr)
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_)
    rcases eq_or_ne (n r : ℝ) 0 with h3 | h3
    · rw [h3, zero_mul, div_zero]
    · simp only [hc]
      field_simp
  have h2 : ∑ v, h (δ v) * q v = ∑ r ∈ range R, Q r ^ 2 / n r := by
    simp only [hh, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    have h3 : ∀ v, (if δ v ≤ r then c r else 0) * (q v : ℝ) =
        c r * if δ v ≤ r then (q v : ℝ) else 0 := fun v ↦ by split_ifs <;> simp
    simp_rw [h3]
    rw [← mul_sum]
    change Q r / n r * Q r = _
    ring
  have h3 := add_le_groundEnergy_charges (plaq := plaq) hg hq fun v ↦ h (δ v)
  rw [h2] at h3
  have h4 : 0 ≤ g ^ 2 := sq_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left h1 h4]

/-! ### The open hypercubic lattice -/

section Hypercubic

variable {L : ℕ}

/-- `Σ_{r < R} 1/(2r + 1) ≥ ½ log(2R + 1)`. -/
theorem half_log_le_sum_inv_odd (R : ℕ) :
    Real.log (2 * R + 1) / 2 ≤ ∑ r ∈ range R, 1 / (2 * (r : ℝ) + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have h1 : (0 : ℝ) < 2 * R + 1 := by positivity
    have h2 : Real.log ((2 * (R + 1 : ℕ) + 1) / (2 * R + 1)) ≤ 2 / (2 * R + 1) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
    rw [Real.log_div (by positivity) h1.ne'] at h2
    have h3 : (2 : ℝ) / (2 * R + 1) = 2 * (1 / (2 * R + 1)) := by ring
    rw [h3] at h2
    linarith

variable {plaq : P → Σ x : Fin 2 → Fin L, (hypercubicOpen L 2).Path x x}

/-- **Logarithmic confinement in 2 + 1 dimensions at every coupling.** On the open square lattice
`{0, …, L - 1}²`, let a vertex `x₀` carry the static charge `q₀`, and let every other vertex at
distance less than `R` from `x₀` carry none. Then the least energy with these static charges is at
least `E₀ + (g²/16) q₀² log(2R + 1)`, `E₀` the ground state energy. The bound does not depend on the
size of the lattice. -/
theorem add_log_le_groundEnergy_charges (hg : g ≠ 0) {q : (Fin 2 → Fin L) → ℤ}
    (hq : ∃ l : HypercubicOpenLink L 2 → ℤ, ∀ v, (hypercubicOpen L 2).divergence l v = q v)
    {x₀ : Fin 2 → Fin L} {R : ℕ} (hR : ∀ x, x ≠ x₀ → supDist x x₀ < R → q x = 0) :
    (hopData (hypercubicOpen L 2) plaq g).groundEnergy Set.univ +
        g ^ 2 / 16 * (q x₀ : ℝ) ^ 2 * Real.log (2 * R + 1) ≤
      (hopData (hypercubicOpen L 2) plaq g).groundEnergy
        {l | ∀ v, (hypercubicOpen L 2).divergence l v = q v} := by
  have h0 : ∀ r, _ := fun r ↦ card_surface_le (n := 1) x₀ r
  have h := add_cuts_le_groundEnergy_charges (plaq := plaq) (δ := fun v ↦ supDist v x₀) hg hq
    (supDist_step x₀) (R := R) (n := fun r ↦ 2 * (1 + 1) * (2 * r + 1) ^ 1) fun r _ ↦ h0 r
  refine le_trans ?_ h
  have h1 : ∀ r ∈ range R, (∑ v, if supDist v x₀ ≤ r then (q v : ℝ) else 0) ^ 2 /
      ((2 * (1 + 1) * (2 * r + 1) ^ 1 : ℕ) : ℝ) = (q x₀ : ℝ) ^ 2 / 4 * (1 / (2 * (r : ℝ) + 1)) :=
    fun r hr ↦ by
      rw [sum_eq_single x₀ (fun v _ hv ↦ ?_) (by simp), supDist_self, ite_eq_left (Nat.zero_le r)]
      · push_cast
        field_simp
      · split_ifs with h2
        · rw [hR v hv (h2.trans_lt (mem_range.1 hr)), Int.cast_zero]
        · rfl
  rw [sum_congr rfl h1, ← mul_sum]
  have h2 := half_log_le_sum_inv_odd R
  have h3 : 0 ≤ g ^ 2 / 2 * ((q x₀ : ℝ) ^ 2 / 4) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end Hypercubic

end CompactQED

end LGT
