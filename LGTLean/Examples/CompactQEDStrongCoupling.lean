/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalRegister
import LGTLean.Examples.CompactQEDThermodynamicLimit
import LGTLean.Reduction.StrongCouplingLattice

/-!
# Confinement and the mass gap of compact QED and `ℤ_N` gauge theory at strong coupling

For compact QED, `H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)` with integer fluxes and no
truncation, on the open hypercubic lattice `{0, …, L - 1}^d` in any dimension, let
`g⁴ > 48 e (d - 1)`, `e` Euler's number, and `σ = g²/2 - 4 e (d - 1)/g²`. Then, with constants that
do not depend on the size of the lattice:

* **linear confinement**: for a static charge `q₀` at `x` and `-q₀` at `y`

  `σ |q₀| |x - y| ≤ E(x, y) - E₀ ≤ (g²/2) q₀² |x - y|`,   `|x - y| = Σ_i |x_i - y_i|`

  (`LGT.CompactQED.groundEnergy_chargePair_mem_Icc`), so that the string tension of a unit charge
  lies between `σ` and its value `g²/2` in the limit of strong coupling; the upper bound holds at
  every coupling (`LGT.CompactQED.groundEnergy_charges_le`);
* **the mass gap**: the ground state without static charges is unique, and the gap above it is at
  least `4 σ = 2 g² - 16 e (d - 1)/g²` (`LGT.CompactQED.exists_isGappedGroundStateOn_gauss`); the
  value `2 g²` is the energy of one plaquette of flux. Among all states, with any static charges,
  the gap is at least `σ` (`LGT.CompactQED.exists_isGappedGroundState`).

For the `ℤ_N` theory with the electric energy `λ (1 - cos(2π l/N))`, `λ = g² N²/(4π²)`, the same
holds for `g⁴ > 12 π² e (d - 1)` with `σ = 2g²/π² - 4 e (d - 1)/g²` and `|q₀|` the distance from
zero in `ℤ_N`, uniformly in `N ≥ 1` (`LGT.ZNLimit.groundEnergy_chargePair_mem_Icc`,
`LGT.ZNLimit.exists_isGappedGroundStateOn_gauss`).

On other lattices, and for other static charges, the bounds are stated with the number `n` of
plaquettes at a link and the number `k₀` of links of a plaquette
(`LGT.CompactQED.add_mul_le_groundEnergy_charges`,
`LGT.CompactQED.add_surfaces_le_groundEnergy_charges`,
`LGT.ZNLimit.add_mul_le_groundEnergy_charges`).

The Hamiltonians are those of arXiv:1503.02312, `eq:abKS` (line 726) and lines 856–866, whose
section on strong coupling (lines 1075–1157) describes the limit in which the magnetic term is
absent; there the vacuum has no flux and static charges are joined by flux lines of the energy
`g²/2` per link. Here the magnetic term is present, on an arbitrarily large lattice. That lattice
gauge theories confine and have a mass gap at strong coupling is known from the expansions of the
Euclidean theory (Osterwalder and Seiler, Ann. Phys. 110, 440 (1978)); the statements for
the Hamiltonian, the proof and the constants are the library's own, and the condition on `g` is not
optimal. Nothing is said about weak coupling or a continuum limit, where `g → 0`; in `3 + 1`
dimensions compact QED does not confine there.

## Main results

* `LGT.CompactQED.groundEnergy_chargePair_mem_Icc`, `LGT.ZNLimit.groundEnergy_chargePair_mem_Icc` —
  **linear confinement**.
* `LGT.CompactQED.exists_isGappedGroundStateOn_gauss`,
  `LGT.ZNLimit.exists_isGappedGroundStateOn_gauss` — **the mass gap**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset FluxTail Real Filter

/-- The condition of strong coupling in terms of `g⁴`. -/
theorem strong_of_lt {x k n Δ : ℝ} (hx : 0 < x) (h : 4 * (k + 2) * exp 1 * n < 2 * Δ * x) :
    4 * (k + 2) * exp 1 * n * (x⁻¹ / 2) < Δ := by
  rw [show 4 * (k + 2) * exp 1 * n * (x⁻¹ / 2) = 4 * (k + 2) * exp 1 * n / (2 * x) by
    field_simp, div_lt_iff₀ (by positivity)]
  linarith

/-! ### Compact QED -/

namespace CompactQED

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n k₀ : ℕ}

theorem isFluxEnergy (g : ℝ) :
    IsFluxEnergy (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) Int.natAbs (g ^ 2 / 2) where
  map_zero := by simp
  size_eq_zero _ := Int.natAbs_eq_zero
  size_add_le := Int.natAbs_add_le
  size_neg := Int.natAbs_neg
  mul_size_le b := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |b| ≤ b ^ 2 := by
      rw [← sq_abs, sq]
      rcases (abs_nonneg b).eq_or_lt with h | h
      · rw [← h, mul_zero]
      · exact le_mul_of_one_le_left h.le h
    rw [Nat.cast_natAbs]
    exact_mod_cast h1

section Decidable

variable [DecidableEq V]

/-- **The energy of static charges in compact QED at strong coupling**, on an arbitrary finite
lattice. Let a plaquette have at most `k₀` links with flux and a link lie in at most `n` plaquettes,
and `g⁴ > 4 (k₀ + 2) e n`. If every flux with `div l = q` has `Σ_e |l_e| ≥ A`, then the least energy
with the static charges `q` is at least `E₀ + (g²/2 - 2 e n/g²) A`. -/
theorem add_mul_le_groundEnergy_charges [Finite V] (hk₀ : 0 < k₀)
    (hk : ∀ p, (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hg0 : g ≠ 0)
    (hg : 4 * (k₀ + 2) * exp 1 * n < g ^ 4) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) {A : ℕ}
    (hA : ∀ l : E → ℤ, (∀ v, Λ.divergence l v = q v) → A ≤ ∑ e, (l e).natAbs) :
    (hopData Λ plaq g).groundEnergy Set.univ + (g ^ 2 / 2 - 2 * exp 1 * n / g ^ 2) * A ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  have := Fintype.ofFinite V
  have hg2 : 0 < g ^ 2 := by positivity
  have h := (isFluxSystem (Λ := Λ) (plaq := plaq) (g := g)).add_mul_le_groundEnergy_charges
    (isFluxEnergy g) (tendsto_diag_cofinite hg0) (by positivity) (by positivity) hk₀ hk hn
    (strong_of_lt hg2 (hg.trans_eq (by ring))) (fun p v ↦ (plaq p).2.divergence_flow_loop v) hq hA
  rw [groundEnergy_gauss hg0] at h
  convert h using 3
  field_simp
  ring

/-- **The energy of static charges and disjoint surfaces** at strong coupling. Let `δ` be a
function of the vertices that changes by at most one along a link, for example the distance from a
vertex, and `Q_r` the total charge in `δ ≤ r`. If `g⁴ > 4 (k₀ + 2) e n` the least energy with the
static charges `q` is at least `E₀ + (g²/2 - 2 e n/g²) Σ_{r < R} |Q_r|`. -/
theorem add_surfaces_le_groundEnergy_charges [Fintype V] (hk₀ : 0 < k₀)
    (hk : ∀ p, (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hg0 : g ≠ 0)
    (hg : 4 * (k₀ + 2) * exp 1 * n < g ^ 4) {q : V → ℤ}
    (hq : ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v) {δ : V → ℕ}
    (hδ : ∀ e, δ (Λ.src e) ≤ δ (Λ.dst e) + 1 ∧ δ (Λ.dst e) ≤ δ (Λ.src e) + 1) (R : ℕ) :
    (hopData Λ plaq g).groundEnergy Set.univ + (g ^ 2 / 2 - 2 * exp 1 * n / g ^ 2) *
        ((∑ r ∈ range R, (∑ v with δ v ≤ r, q v).natAbs : ℕ) : ℝ) ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  refine add_mul_le_groundEnergy_charges hk₀ hk hn hg0 hg hq fun l hl ↦ ?_
  have h1 := Lattice.sum_size_charge_le (Λ := Λ) (N := Int.natAbs) rfl Int.natAbs_add_le
    Int.natAbs_neg hδ R l
  simpa only [hl] using h1

end Decidable

theorem sq_add_sq_sub_le (g : ℝ) (a b : ℤ) :
    g ^ 2 / 2 * ((a + b : ℤ) : ℝ) ^ 2 + g ^ 2 / 2 * ((a - b : ℤ) : ℝ) ^ 2 ≤
      2 * (g ^ 2 / 2 * (a : ℝ) ^ 2) + 2 * (g ^ 2 / 2 * (b : ℝ) ^ 2) := by
  push_cast
  refine le_of_eq ?_
  ring

/-- **The energy of static charges in compact QED is at most the electric energy of any flux with
these charges**, at every coupling: `E_q ≤ E₀ + (g²/2) Σ_e l_e²` whenever `div l = q`. -/
theorem groundEnergy_charges_le [Finite V] [DecidableEq V] (hg0 : g ≠ 0) {q : V → ℤ} {l₀ : E → ℤ}
    (hl₀ : ∀ v, Λ.divergence l₀ v = q v) :
    (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} ≤
      (hopData Λ plaq g).groundEnergy Set.univ + g ^ 2 / 2 * ∑ e, (l₀ e : ℝ) ^ 2 := by
  have := Fintype.ofFinite V
  have h := (isFluxSystem (Λ := Λ) (plaq := plaq) (g := g)).groundEnergy_charges_le (by simp)
    (fun b ↦ by positivity) (sq_add_sq_sub_le g) hl₀
  rwa [groundEnergy_gauss hg0, ← mul_sum] at h

section Hypercubic

variable {d L : ℕ}

/-- **Linear confinement in compact QED at strong coupling.** On the open hypercubic lattice
`{0, …, L - 1}^d`, in any dimension and for `g⁴ > 48 e (d - 1)`, let `E(x, y)` be the least energy
with the static charge `q₀` at `x` and `-q₀` at `y` and `|x - y| = Σ_i |x_i - y_i|`. Then

`(g²/2 - 4 e (d - 1)/g²) |q₀| |x - y| ≤ E(x, y) - E₀ ≤ (g²/2) q₀² |x - y|`

with constants that do not depend on the size of the lattice. The fluxes are not truncated. -/
theorem groundEnergy_chargePair_mem_Icc (hg0 : g ≠ 0) (hg : 48 * exp 1 * (d - 1 : ℕ) < g ^ 4)
    (x y : Fin d → Fin L) (q₀ : ℤ) :
    (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy
        {l | ∀ v, (hypercubicOpen L d).divergence l v = chargePair x y q₀ v} -
      (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy Set.univ ∈
    Set.Icc ((g ^ 2 / 2 - 4 * exp 1 * (d - 1 : ℕ) / g ^ 2) * (q₀.natAbs * sumDist x y))
      (g ^ 2 / 2 * (q₀ : ℝ) ^ 2 * sumDist x y) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have h0 := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g)
  have h1 := h0.add_mul_sumDist_le_groundEnergy (k₀ := 4) (n := 2 * (d - 1))
    (isFluxEnergy g) (tendsto_diag_cofinite hg0) (by positivity) (by positivity) (by norm_num)
    card_filter_flow_square_le card_filter_flow_hypercubicOpenSquare_le
    (strong_of_lt hg2 (lt_of_eq_of_lt (by push_cast; ring) (hg.trans_eq (by ring))))
    (fun p v ↦ (hypercubicOpenSquare p).2.divergence_flow_loop v) x y q₀
  have h2 := h0.groundEnergy_chargePair_le (by simp) (fun b ↦ by positivity)
    (sq_add_sq_sub_le g) x y q₀
  rw [groundEnergy_gauss hg0] at h1 h2
  refine ⟨le_sub_iff_add_le'.2 (le_of_eq_of_le ?_ h1), sub_le_iff_le_add'.2 h2⟩
  congr 2
  push_cast
  field_simp

variable (d L) in
/-- **The mass gap of compact QED at strong coupling.** On the open hypercubic lattice
`{0, …, L - 1}^d`, in any dimension and for `g⁴ > 48 e (d - 1)`, there is a unique ground state
among the states that obey Gauss' law without static charges, and the gap above it is at least
`2 g² - 16 e (d - 1)/g²`, whatever the size of the lattice. The fluxes are not truncated. -/
theorem exists_isGappedGroundStateOn_gauss (hg0 : g ≠ 0)
    (hg : 48 * exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ Ω, (hopData (hypercubicOpen L d) hypercubicOpenSquare g).IsGappedGroundStateOn
      {l | ∀ v, (hypercubicOpen L d).divergence l v = 0} Ω
      ((hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy Set.univ)
      (2 * g ^ 2 - 16 * exp 1 * (d - 1 : ℕ) / g ^ 2) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have h0 := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g)
  obtain ⟨Ω, h1⟩ := h0.exists_isGappedGroundStateOn_hypercubicOpen (k₀ := 4) (n := 2 * (d - 1))
    (isFluxEnergy g) (tendsto_diag_cofinite hg0) (by positivity) (by positivity) (by norm_num)
    card_filter_flow_square_le card_filter_flow_hypercubicOpenSquare_le
    (strong_of_lt hg2 (lt_of_eq_of_lt (by push_cast; ring) (hg.trans_eq (by ring))))
    (fun p v ↦ (hypercubicOpenSquare p).2.divergence_flow_loop v)
  rw [groundEnergy_gauss hg0] at h1
  refine ⟨Ω, ?_⟩
  convert h1 using 1
  push_cast
  field_simp
  ring

variable (d L) in
/-- **The gap of compact QED at strong coupling among all states**, with any static charges: the
ground state is unique, with a gap of at least `g²/2 - 4 e (d - 1)/g²`. -/
theorem exists_isGappedGroundState (hg0 : g ≠ 0) (hg : 48 * exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ Ω, (hopData (hypercubicOpen L d) hypercubicOpenSquare g).IsGappedGroundState Ω
      ((hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy Set.univ)
      (g ^ 2 / 2 - 4 * exp 1 * (d - 1 : ℕ) / g ^ 2) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have h0 := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g)
  obtain ⟨Ω, h1⟩ := h0.exists_isGappedGroundState (k₀ := 4) (n := 2 * (d - 1))
    (isFluxEnergy g) (tendsto_diag_cofinite hg0) (by positivity) (by positivity) (by norm_num)
    card_filter_flow_square_le card_filter_flow_hypercubicOpenSquare_le
    (strong_of_lt hg2 (lt_of_eq_of_lt (by push_cast; ring) (hg.trans_eq (by ring))))
  refine ⟨Ω, ?_⟩
  convert h1 using 1
  push_cast
  field_simp

end Hypercubic

end CompactQED

/-! ### `ℤ_N` gauge theory -/

namespace ZNLimit

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n k₀ N : ℕ} [NeZero N]

/-- The electric energy of one link of the `ℤ_N` theory grows with the distance of the flux from
zero, uniformly in `N`. -/
theorem isFluxEnergy (N : ℕ) [NeZero N] (g : ℝ) :
    IsFluxEnergy (fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val)))
      (fun z ↦ z.valMinAbs.natAbs) (2 * g ^ 2 / π ^ 2) where
  map_zero := by simp
  size_eq_zero _ := by rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]
  size_add_le a b := ZMod.natAbs_valMinAbs_add_le a b |>.trans (Int.natAbs_add_le _ _)
  size_neg := ZMod.natAbs_valMinAbs_neg
  mul_size_le b := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_coupling_mul_one_sub_cos g b)
    have h1 : |b.valMinAbs| ≤ b.valMinAbs ^ 2 := by
      rw [← sq_abs, sq]
      rcases (abs_nonneg b.valMinAbs).eq_or_lt with h | h
      · rw [← h, mul_zero]
      · exact le_mul_of_one_le_left h.le h
    rw [Nat.cast_natAbs]
    exact_mod_cast h1

theorem coupling_nonneg (N : ℕ) (g : ℝ) : 0 ≤ coupling N g := by
  unfold coupling
  positivity

theorem link_electric_nonneg (N : ℕ) (g : ℝ) (b : ZMod N) :
    0 ≤ coupling N g * (1 - cos (2 * π / N * b.val)) :=
  mul_nonneg (coupling_nonneg N g) (sub_nonneg.2 (cos_le_one _))

omit [NeZero N] in
/-- `1 - cos` has the property of the squares that is used for the upper bound of the energy. -/
theorem electric_add_sub_le [NeZero N] (g : ℝ) (a b : ZMod N) :
    coupling N g * (1 - cos (2 * π / N * (a + b).val)) +
        coupling N g * (1 - cos (2 * π / N * (a - b).val)) ≤
      2 * (coupling N g * (1 - cos (2 * π / N * a.val))) +
        2 * (coupling N g * (1 - cos (2 * π / N * b.val))) := by
  have h1 : cos (2 * π / N * (a + b).val) = cos (2 * π / N * a.val + 2 * π / N * b.val) := by
    have h := cos_val_intCast (N := N) (a.val + b.val)
    have h' : (((a.val : ℤ) + b.val : ℤ) : ZMod N) = a + b := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h'] at h
    rw [h]
    push_cast
    rw [mul_add]
  have h2 : cos (2 * π / N * (a - b).val) = cos (2 * π / N * a.val - 2 * π / N * b.val) := by
    have h := cos_val_intCast (N := N) (a.val - b.val)
    have h' : (((a.val : ℤ) - b.val : ℤ) : ZMod N) = a - b := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h'] at h
    rw [h]
    push_cast
    rw [mul_sub]
  rw [h1, h2, cos_add, cos_sub]
  have h3 := mul_nonneg (coupling_nonneg N g) (mul_nonneg
    (sub_nonneg.2 (cos_le_one (2 * π / N * a.val))) (sub_nonneg.2 (cos_le_one (2 * π / N * b.val))))
  linarith

/-- **The energy of static charges in `ℤ_N` gauge theory at strong coupling**, on an arbitrary
finite lattice, uniformly in `N`. Let a plaquette have at most `k₀` links with flux and a link lie
in at most `n` plaquettes, and `g⁴ > (k₀ + 2) π² e n`. If every flux with `div l = q` modulo `N` has
`Σ_e |l_e| ≥ A`, `|l|` the distance from zero in `ℤ_N`, then the least energy with the static
charges `q` is at least `E₀ + (2g²/π² - 2 e n/g²) A`. -/
theorem add_mul_le_groundEnergy_charges [Finite V] [DecidableEq V] (hk₀ : 0 < k₀)
    (hk : ∀ p, (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hg0 : g ≠ 0)
    (hg : (k₀ + 2) * π ^ 2 * exp 1 * n < g ^ 4) {q : V → ZMod N}
    (hq : ∃ l : E → ZMod N, ∀ v, Λ.divergence l v = q v) {A : ℕ}
    (hA : ∀ l : E → ZMod N, (∀ v, Λ.divergence l v = q v) → A ≤ ∑ e, (l e).valMinAbs.natAbs) :
    (hopDataZN Λ plaq N g).groundEnergy Set.univ + (2 * g ^ 2 / π ^ 2 - 2 * exp 1 * n / g ^ 2) * A ≤
      (hopDataZN Λ plaq N g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  have := Fintype.ofFinite V
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ : (0 : ℝ) < π ^ 2 := by positivity
  have hflow : ∀ p e, reduce E N (plaq p).2.flow e ≠ 0 → (plaq p).2.flow e ≠ 0 := fun p e h1 h2 ↦
    h1 (by rw [reduce_apply, h2, Int.cast_zero])
  have h := (isFluxSystem (Λ := Λ) (plaq := plaq) (g := g) N).add_mul_le_groundEnergy_charges
    (k₀ := k₀) (n := n) (isFluxEnergy N g) (by rw [cofinite_eq_bot]; exact tendsto_bot)
    (by positivity) (by positivity) hk₀
    (fun p ↦ (card_le_card (monotone_filter_right _ fun e _ ↦ hflow p e)).trans (hk p))
    (fun e ↦ (card_le_card (monotone_filter_right _ fun p _ ↦ hflow p e)).trans (hn e))
    (strong_of_lt hg2 (by
      rw [mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hπ]
      nlinarith)) (fun p v ↦ by
        rw [divergence_reduce, (plaq p).2.divergence_flow_loop, Int.cast_zero]) hq hA
  rw [groundEnergy_gauss] at h
  convert h using 3
  field_simp
  ring

section Hypercubic

variable {d L : ℕ}

/-- **Linear confinement in `ℤ_N` gauge theory at strong coupling**, uniformly in `N` and in the
size of the lattice: for `g⁴ > 12 π² e (d - 1)`, a static charge `q₀` at `x` and `-q₀` at `y`

`(2g²/π² - 4 e (d - 1)/g²) |q₀| |x - y| ≤ E(x, y) - E₀ ≤ λ (1 - cos(2π q₀/N)) |x - y|`

with `|q₀|` the distance from zero in `ℤ_N`, `|x - y| = Σ_i |x_i - y_i|` and
`λ = g² N²/(4 π²)`. -/
theorem groundEnergy_chargePair_mem_Icc (hg0 : g ≠ 0)
    (hg : 12 * π ^ 2 * exp 1 * (d - 1 : ℕ) < g ^ 4) (x y : Fin d → Fin L) (q₀ : ZMod N) :
    (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).groundEnergy
        {l | ∀ v, (hypercubicOpen L d).divergence l v = chargePair x y q₀ v} -
      (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).groundEnergy Set.univ ∈
    Set.Icc ((2 * g ^ 2 / π ^ 2 - 4 * exp 1 * (d - 1 : ℕ) / g ^ 2) *
        (q₀.valMinAbs.natAbs * sumDist x y))
      (coupling N g * (1 - cos (2 * π / N * q₀.val)) * sumDist x y) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ : (0 : ℝ) < π ^ 2 := by positivity
  have h0 := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g) N
  have hflow : ∀ p e, reduce (HypercubicOpenLink L d) N (hypercubicOpenSquare p).2.flow e ≠ 0 →
      (hypercubicOpenSquare p).2.flow e ≠ 0 := fun p e h1 h2 ↦
    h1 (by rw [reduce_apply, h2, Int.cast_zero])
  have h1 := h0.add_mul_sumDist_le_groundEnergy (k₀ := 4) (n := 2 * (d - 1))
    (isFluxEnergy N g) (by rw [cofinite_eq_bot]; exact tendsto_bot) (by positivity)
    (by positivity) (by norm_num)
    (fun p ↦ (card_le_card (monotone_filter_right _ fun e _ ↦ hflow p e)).trans
      (card_filter_flow_square_le p))
    (fun e ↦ (card_le_card (monotone_filter_right _ fun p _ ↦ hflow p e)).trans
      (card_filter_flow_hypercubicOpenSquare_le e))
    (strong_of_lt hg2 (by
      rw [mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hπ]
      push_cast
      nlinarith)) (fun p v ↦ by
        rw [divergence_reduce, (hypercubicOpenSquare p).2.divergence_flow_loop, Int.cast_zero])
    x y q₀
  have h2 := h0.groundEnergy_chargePair_le (by simp) (link_electric_nonneg N g)
    (electric_add_sub_le g) x y q₀
  rw [groundEnergy_gauss] at h1 h2
  refine ⟨le_sub_iff_add_le'.2 (le_of_eq_of_le ?_ h1), sub_le_iff_le_add'.2 h2⟩
  congr 2
  push_cast
  field_simp

variable (d L N) in
/-- **The mass gap of `ℤ_N` gauge theory at strong coupling**, uniformly in `N` and in the size of
the lattice: for `g⁴ > 12 π² e (d - 1)` a unique ground state without static charges, with a gap of
at least `8 g²/π² - 16 e (d - 1)/g²`. -/
theorem exists_isGappedGroundStateOn_gauss (hg0 : g ≠ 0)
    (hg : 12 * π ^ 2 * exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ Ω, (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).IsGappedGroundStateOn
      {l | ∀ v, (hypercubicOpen L d).divergence l v = 0} Ω
      ((hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).groundEnergy Set.univ)
      (8 * g ^ 2 / π ^ 2 - 16 * exp 1 * (d - 1 : ℕ) / g ^ 2) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ : (0 : ℝ) < π ^ 2 := by positivity
  have h0 := isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g) N
  have hflow : ∀ p e, reduce (HypercubicOpenLink L d) N (hypercubicOpenSquare p).2.flow e ≠ 0 →
      (hypercubicOpenSquare p).2.flow e ≠ 0 := fun p e h1 h2 ↦
    h1 (by rw [reduce_apply, h2, Int.cast_zero])
  obtain ⟨Ω, h1⟩ := h0.exists_isGappedGroundStateOn_hypercubicOpen (k₀ := 4) (n := 2 * (d - 1))
    (isFluxEnergy N g) (by rw [cofinite_eq_bot]; exact tendsto_bot) (by positivity)
    (by positivity) (by norm_num)
    (fun p ↦ (card_le_card (monotone_filter_right _ fun e _ ↦ hflow p e)).trans
      (card_filter_flow_square_le p))
    (fun e ↦ (card_le_card (monotone_filter_right _ fun p _ ↦ hflow p e)).trans
      (card_filter_flow_hypercubicOpenSquare_le e))
    (strong_of_lt hg2 (by
      rw [mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hπ]
      push_cast
      nlinarith)) (fun p v ↦ by
        rw [divergence_reduce, (hypercubicOpenSquare p).2.divergence_flow_loop, Int.cast_zero])
  rw [groundEnergy_gauss] at h1
  refine ⟨Ω, ?_⟩
  convert h1 using 1
  push_cast
  field_simp
  ring

end Hypercubic

end ZNLimit

end LGT
