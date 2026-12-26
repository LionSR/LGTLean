/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MassiveVacuumTorus
import LGTLean.Reduction.SubspaceGroundEnergy

/-!
# The first-order transition of strongly coupled `SU(N)` with staggered quarks at zero mass

Let `H(m) = H(0) + m ∑_v χ_v (n_v - N / 2)` be the Kogut–Susskind Hamiltonian for `SU(N)`, `N ≥ 3`,
with one species of staggered fermions on the torus `(ℤ/L)^D`, where `χ_v = ±1` on the two
sublattices and the mass `m` has either sign. Let `ρ_v = -χ_v (2 n_v / N - 1)` be the staggered
density, with values in `[-1, 1]`, and `E(m)` the ground energy on the gauge-invariant states.

* `LGT.YangMills.exists_staggeredDensity_torus`: at strong coupling and small `|m|` there is, unless
  `|m|` is exponentially small in the volume, one ground state with a gap, and in it
  `⟨ρ_v⟩ ≥ 1 - ε` at every vertex for `m > 0` and `⟨ρ_v⟩ ≤ -(1 - ε)` for `m < 0`; and
  `E(m) ≤ E(0) - (1 - ε) |m| N L^D / 2` up to an error that is exponentially small in the volume.
* `LGT.YangMills.exists_firstOrderTransition_torus`: **the transition at `m = 0` is of the first
  order.** For fixed couplings and `m ≠ 0` the bounds hold on all large lattices, with an `ε` that
  does not depend on `m`; so the limit points of the density for `L → ∞` jump by at least
  `2 (1 - ε)` at `m = 0`, and those of the ground energy for each vertex have a cusp there.

The existence of the limit `L → ∞` is not claimed: the statements are bounds that hold on every
large lattice. There is no truncation. The scale of the mass is the hopping amplitude; the
constants are not computed.
-/

open Filter ManyBody Matrix MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

/-- A constant in the energy. -/
theorem IsGappedGroundStateOn.add_const {X : Type*} {d d' : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {K : Submodule ℂ ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ c : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hd : ∀ x, d' x = d x + c) :
    IsGappedGroundStateOn K d' T Ω (E₀ + c) Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [hd]
    push_cast
    linear_combination h.eigen x
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    have h2 : ∑' x, d' x * ‖y x‖ ^ 2 = ∑' x, d x * ‖y x‖ ^ 2 + c * ‖y‖ ^ 2 := by
      simp only [hd, add_mul]
      rw [(summable_mul_of_finite hfin d).tsum_add ((summable_norm_sq y).mul_left c),
        tsum_mul_left, tsum_norm_sq]
    rw [h2]
    linarith

end FluxTail

namespace YangMills

open MatterSites RepFunctions GaugeSystem

section Field

variable {V E κ : Type*} (n : Type*) [Fintype n] (s : V → Bool)

/-- **The staggered mass with a sign**: `m (n_v - N / 2)` at the vertices of one colour and
`-m (n_v - N / 2)` at the others. Up to a constant it is `LGT.YangMills.staggeredEnergy` for the
mass `|m|` and the colouring `s` or the opposite one. -/
def staggeredField (m : ℝ) (v : V) (S : Finset n) : ℝ :=
  m * if s v then (Fintype.card n : ℝ) / 2 - S.card else S.card - (Fintype.card n : ℝ) / 2

/-- **The staggered density**: `2 n_v / N - 1` at the vertices with `s v` and `1 - 2 n_v / N` at the
others. It is `1` for the filling `s` and `-1` for the opposite one. -/
def staggeredDensity (v : V) (S : Finset n) : ℝ :=
  if s v then 2 * S.card / (Fintype.card n : ℝ) - 1 else 1 - 2 * S.card / (Fintype.card n : ℝ)

variable {n s}

theorem staggeredField_not (m : ℝ) :
    staggeredField n (fun v ↦ !s v) m = staggeredField n s (-m) := by
  funext v S
  rw [staggeredField, staggeredField]
  cases s v <;> simp <;> ring

theorem staggeredDensity_not (v : V) (S : Finset n) :
    staggeredDensity n (fun v ↦ !s v) v S = -staggeredDensity n s v S := by
  rw [staggeredDensity, staggeredDensity]
  cases s v <;> simp

variable [Nonempty n]

theorem staggeredField_eq (m : ℝ) (v : V) (S : Finset n) :
    staggeredField n s m v S = m * -(Fintype.card n / 2 * staggeredDensity n s v S) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [staggeredField, staggeredDensity]
  cases s v <;> simp <;> field_simp <;> ring

theorem abs_staggeredDensity_le (v : V) (S : Finset n) : |staggeredDensity n s v S| ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : 2 * S.card / (Fintype.card n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN]
    have : (S.card : ℝ) ≤ Fintype.card n := by exact_mod_cast S.card_le_univ
    linarith
  have h2 : 0 ≤ 2 * S.card / (Fintype.card n : ℝ) := by positivity
  rw [staggeredDensity, abs_le]
  split_ifs <;> constructor <;> linarith

theorem staggeredDensity_eq_defect (v : V) (x : E ⊕ V → κ × Finset n) :
    staggeredDensity n s v (x (.inr v)).2 = 1 - 2 / Fintype.card n * defect s v x := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [staggeredDensity, defect]
  cases s v <;> simp <;> field_simp <;> ring

variable [Fintype V] [Fintype E] {ev : κ → ℝ} {a : E → ℝ}

theorem latticeEnergy_staggeredField (m : ℝ) (x : E ⊕ V → κ × Finset n) :
    MatterLattice.latticeEnergy ev a (staggeredField n s m) x =
      MatterLattice.latticeEnergy ev a (staggeredEnergy n m s) x +
        -(m * Fintype.card n / 2 * Fintype.card V) := by
  have h1 : ∀ v S, staggeredField n s m v S =
      staggeredEnergy n m s v S + -(m * Fintype.card n / 2) := fun v S ↦ by
    rw [staggeredField, staggeredEnergy]
    cases s v <;> simp <;> ring
  rw [MatterLattice.latticeEnergy, MatterLattice.latticeEnergy]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The change of the energy with the mass. -/
theorem latticeEnergy_staggeredField_add (m m' : ℝ) (x : E ⊕ V → κ × Finset n) :
    MatterLattice.latticeEnergy ev a (staggeredField n s m') x =
      MatterLattice.latticeEnergy ev a (staggeredField n s m) x +
        (m' - m) * -(Fintype.card n / 2 * ∑ v, staggeredDensity n s v (x (.inr v)).2) := by
  rw [MatterLattice.latticeEnergy, MatterLattice.latticeEnergy]
  simp only [staggeredField_eq]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem abs_sum_staggeredDensity_le (x : E ⊕ V → κ × Finset n) :
    |-(Fintype.card n / 2 * ∑ v, staggeredDensity n s v (x (.inr v)).2)| ≤
      Fintype.card n / 2 * Fintype.card V := by
  rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine (Finset.sum_le_sum fun v _ ↦ abs_staggeredDensity_le v _).trans ?_
  simp

/-- The ground energy as a function of the staggered mass. -/
def staggeredGroundEnergy (n : Type*) [Fintype n]
    (K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))) (ev : κ → ℝ) (a : E → ℝ)
    (T : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) (s : V → Bool)
    (m : ℝ) : ℝ :=
  subspaceGroundEnergy K (MatterLattice.latticeEnergy ev a (staggeredField n s m)) T

variable {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))}
  {T : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- The energies are bounded below. -/
theorem neg_le_latticeEnergy_staggeredField (hev : ∀ k, 0 ≤ ev k) (ha : ∀ e, 0 ≤ a e) (m : ℝ)
    (x : E ⊕ V → κ × Finset n) : -(|m| * (Fintype.card n / 2 * Fintype.card V)) ≤
      MatterLattice.latticeEnergy ev a (staggeredField n s m) x := by
  have h1 := latticeEnergy_staggeredField_add (s := s) (ev := ev) (a := a) 0 m x
  have h2 : 0 ≤ MatterLattice.latticeEnergy ev a (staggeredField n s 0) x := by
    rw [MatterLattice.latticeEnergy]
    simp only [staggeredField, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _)
  have h3 := abs_sum_staggeredDensity_le (s := s) x
  rw [h1, sub_zero]
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg m)
  rw [← abs_mul] at h4
  linarith [(abs_le.1 h4).1]

/-- The ground energy changes by at most `N |V| / 2` times the change of the mass. -/
theorem staggeredGroundEnergy_le_add (hev : ∀ k, 0 ≤ ev k) (ha : ∀ e, 0 ≤ a e)
    (hne : ∀ d, (energiesOn K d T).Nonempty) (m m' : ℝ) :
    staggeredGroundEnergy n K ev a T s m' ≤ staggeredGroundEnergy n K ev a T s m +
      |m' - m| * (Fintype.card n / 2 * Fintype.card V) := by
  have h1 := subspaceGroundEnergy_add_le (K := K) (T := T)
    (d := MatterLattice.latticeEnergy ev a (staggeredField n s m))
    (g := fun x ↦ (m' - m) *
      -(Fintype.card n / 2 * ∑ v, staggeredDensity n s v (x (.inr v)).2))
    (G := |m' - m| * (Fintype.card n / 2 * Fintype.card V)) (fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sum_staggeredDensity_le x) (abs_nonneg _))
    (fun x ↦ by
      rw [← latticeEnergy_staggeredField_add]
      exact neg_le_latticeEnergy_staggeredField hev ha m' x) (hne _)
  simp only [← latticeEnergy_staggeredField_add] at h1
  exact h1

/-- **The variational bound with the density**: from an eigenvector for the mass `m`, in which the
staggered density is at least `ρ` at every vertex, the ground energy for a mass `m' ≥ m`. -/
theorem staggeredGroundEnergy_le_of_eigen (hev : ∀ k, 0 ≤ ev k) (ha : ∀ e, 0 ≤ a e)
    {B : ℕ → Set (E ⊕ V → κ × Finset n)} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {m m' ρ E₀ : ℝ} (hm : m ≤ m')
    {Ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hΨ : Ψ ∈ K) (hΨ1 : ‖Ψ‖ = 1)
    (heig : ∀ x, MatterLattice.latticeEnergy ev a (staggeredField n s m) x * Ψ x + T Ψ x =
      E₀ * Ψ x)
    (hρ : ∀ v, ρ ≤ ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2) :
    staggeredGroundEnergy n K ev a T s m' ≤
      E₀ - (m' - m) * (ρ * (Fintype.card n / 2 * Fintype.card V)) := by
  have h1 := subspaceGroundEnergy_add_le_of_eigen (K := K) (T := T)
    (d := MatterLattice.latticeEnergy ev a (staggeredField n s m))
    (g := fun x ↦ (m' - m) *
      -(Fintype.card n / 2 * ∑ v, staggeredDensity n s v (x (.inr v)).2))
    (G := |m' - m| * (Fintype.card n / 2 * Fintype.card V)) hB hmono hex hBK (fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sum_staggeredDensity_le x) (abs_nonneg _))
    (fun x ↦ by
      rw [← latticeEnergy_staggeredField_add]
      exact neg_le_latticeEnergy_staggeredField hev ha m' x) hΨ hΨ1 heig
  simp only [← latticeEnergy_staggeredField_add] at h1
  refine h1.trans ?_
  have h2 : ∑' x, (m' - m) * -(Fintype.card n / 2 * ∑ v, staggeredDensity n s v (x (.inr v)).2) *
      ‖Ψ x‖ ^ 2 = -((m' - m) * (Fintype.card n / 2 *
        ∑ v, ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2)) := by
    have h3 := tsum_mul_sum_mul (f := fun v (x : E ⊕ V → κ × Finset n) ↦
      staggeredDensity n s v (x (.inr v)).2) (fun v x ↦ abs_staggeredDensity_le v _)
      (-((m' - m) * (Fintype.card n / 2))) Ψ
    calc _ = _ := tsum_congr fun x ↦ by ring
      _ = _ := h3
      _ = _ := by ring
  rw [h2, sub_eq_add_neg]
  refine add_le_add_right (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hm))) _
  have h3 : (Fintype.card V : ℝ) * ρ ≤
      ∑ v, ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 := by
    have h4 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hρ v
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  calc ρ * (Fintype.card n / 2 * Fintype.card V)
      = Fintype.card n / 2 * (Fintype.card V * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The mean of the density from that of the numbers of the wrong fermions and holes. -/
theorem le_tsum_staggeredDensity {Ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hΨ1 : ‖Ψ‖ = 1) {ε : ℝ}
    {v : V} (h : ∑' x, defect s v x * ‖Ψ x‖ ^ 2 ≤ ε / 2 * Fintype.card n) :
    1 - ε ≤ ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : Summable fun x ↦ defect s v x * ‖Ψ x‖ ^ 2 :=
    summable_mul_of_bounded (fun x ↦ by
      rw [abs_of_nonneg (defect_nonneg v x)]; exact defect_le v x) Ψ
  have h2 : ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 =
      1 - 2 / Fintype.card n * ∑' x, defect s v x * ‖Ψ x‖ ^ 2 := by
    rw [← tsum_mul_left, ← one_pow 2, ← hΨ1, ← tsum_norm_sq,
      ← (FluxTail.summable_norm_sq Ψ).tsum_sub (h1.mul_left _)]
    refine tsum_congr fun x ↦ ?_
    rw [staggeredDensity_eq_defect]
    ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / Fintype.card n)
  have h4 : 2 / Fintype.card n * (ε / 2 * Fintype.card n) = ε := by field_simp
  linarith

end Field

/-- The cusp from the bounds at two masses. -/
private theorem le_sub_of_slope {F : ℝ → ℝ} {A ρ m₀ m : ℝ} (hA : 0 ≤ A) (hρ1 : ρ ≤ 1)
    (hm₀ : 0 < m₀) (hm : 0 ≤ m) (h0 : ∀ m m', F m' ≤ F m + |m' - m| * A)
    (h1 : m₀ ≤ m → F m ≤ F m₀ - (m - m₀) * (ρ * A)) : F m ≤ F 0 - ρ * m * A + 2 * m₀ * A := by
  rcases le_total m₀ m with h2 | h2
  · have h3 := h1 h2
    have h4 := h0 0 m₀
    rw [sub_zero, abs_of_pos hm₀] at h4
    nlinarith [mul_nonneg (mul_nonneg hm₀.le hA) (sub_nonneg.2 hρ1)]
  · have h3 := h0 0 m
    rw [sub_zero, abs_of_nonneg hm] at h3
    nlinarith [mul_nonneg (mul_nonneg hm hA) (sub_nonneg.2 hρ1),
      mul_nonneg (sub_nonneg.2 h2) hA]

/-- The states for one sign of the mass, with the energies. -/
private theorem exists_groundState_of_pos {V E κ n : Type*} [Fintype n] [Nonempty n] [Fintype V]
    [Fintype E] {s : V → Bool} {ev : κ → ℝ} {a : E → ℝ}
    {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))}
    {T : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hT : IsSelfAdjoint T) (hev : ∀ k, 0 ≤ ev k) (ha : ∀ e, 0 ≤ a e)
    {B : ℕ → Set (E ⊕ V → κ × Finset n)} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) {m Δ ε : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∃ Ψ E₀, IsGappedGroundStateOn K (MatterLattice.latticeEnergy ev a (staggeredEnergy n m s))
      T Ψ E₀ Δ ∧ ∀ v, ∑' x, defect s v x * ‖Ψ x‖ ^ 2 ≤ ε / 2 * Fintype.card n) :
    ∃ Ψ, IsGappedGroundStateOn K (MatterLattice.latticeEnergy ev a (staggeredField n s m)) T Ψ
      (staggeredGroundEnergy n K ev a T s m) Δ ∧
      ∀ v, 1 - ε ≤ ∑' x, staggeredDensity n s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 := by
  obtain ⟨Ψ, E₀, h1, h2⟩ := h
  have h3 := h1.add_const (latticeEnergy_staggeredField (s := s) (ev := ev) (a := a) m)
  have h4 := h3.subspaceGroundEnergy_eq hB hmono hex hBK hΔ hT
    (neg_le_latticeEnergy_staggeredField hev ha m)
  refine ⟨Ψ, ?_, fun v ↦ le_tsum_staggeredDensity h1.norm_eq_one (h2 v)⟩
  rw [staggeredGroundEnergy, h4]
  exact h3

/-- **The staggered density and the ground energy at small mass of either sign.** Let `N ≥ 3`. There
is an eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for every dimension
`D ≥ 1` and all `K ≥ 1`, `0 < ε < 1` there are `x₀ > 0` and `L₀` with the following property. Let
`L ≥ L₀` be even, let `s` be a two-colouring of the torus `(ℤ/L)^D`, let the hopping amplitudes
`t_e` be real with `|t_e| = θ`, `0 < θ ≤ x₀ a`, let the coefficients of the plaquettes be real with
`|β_p| ≤ K θ`, and let `j = θ²/(a C_F)`. Let `H(m)` be the Kogut–Susskind Hamiltonian with one
species of fermions, the staggered mass `m ∈ ℝ` (`LGT.YangMills.staggeredField`) and no truncation,
on the gauge-invariant states, and `E(m)` its ground energy. For `|m| ≤ x₀ θ`:

* if `24 (D + 1) e^{-L^D/2} j ≤ ε |m| N` and `m ≠ 0`, then `H(m)` has one ground state with the gap
  `(1 - ε) min (2 D N j) (|m| N L^D)`, and in it the staggered density is at least `1 - ε` at every
  vertex if `m > 0`, and at most `-(1 - ε)` if `m < 0`;
* `E(0) - |m| N L^D / 2 ≤ E(m) ≤
    E(0) - (1 - ε) |m| N L^D / 2 + 24 (D + 1) L^D e^{-L^D/2} j / ε`.

`x₀` and `L₀` depend on `N`, `D`, `K` and `ε` only. -/
theorem exists_staggeredDensity_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 →
      ∃ (x₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ {a θ j : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          {s : (Fin D → ZMod L) → Bool} (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
        0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) →
        ∀ F, F = physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ →
        ∀ Hint, Hint = ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i →
        ∀ m : ℝ, |m| ≤ x₀ * θ →
        (m ≠ 0 → 24 * (D + 1) * Real.exp (-(L ^ D / 2)) * j ≤ ε * (|m| * N) →
          ∃ Ψ : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)),
            IsGappedGroundStateOn F
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredField (Fin N) s m)) Hint Ψ
              (staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s m)
              ((1 - ε) * min (2 * D * N * j) (|m| * N * L ^ D)) ∧
            (0 < m → ∀ v,
              1 - ε ≤ ∑' x, staggeredDensity (Fin N) s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2) ∧
            (m < 0 → ∀ v,
              ∑' x, staggeredDensity (Fin N) s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 ≤ -(1 - ε))) ∧
        staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s 0 - |m| * N * L ^ D / 2 ≤
          staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s m ∧
        staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s m ≤
          staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s 0 -
            (1 - ε) * (|m| * N * L ^ D / 2) +
              24 * (D + 1) * L ^ D * Real.exp (-(L ^ D / 2)) * j / ε := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_lowStates_torus_mass hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε hε1 ↦ ?_⟩
  obtain ⟨x₀, L₀, hx₀, H⟩ := H D hD K (ε / 2) hK (by linarith) (by linarith)
  refine ⟨x₀, L₀, hx₀, ?_⟩
  intro L _ hLeven hL a θ j t β s r hs ha hθ hθa ht hteq hβ hβle hj F hF Hint hHint
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hj0 : 0 < j := by rw [hj]; positivity
  have hcardV : (Fintype.card (Fin D → ZMod L) : ℝ) = (L : ℝ) ^ D := by simp [ZMod.card]
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev k hk)
  -- the interaction is self-adjoint
  have hUl := isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ
    hT hb.haarInner_eq hC hb.casimir_eq fun i j ↦
      ⟨coeff_mem_casimirCutoff hT.sum_mul_self_eq_fundamentalCasimir i j,
        coeffInv_mem_casimirCutoff hT.sum_mul_self_eq_fundamentalCasimir i j⟩
  have hM := MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L)
    (specialUnitaryHom_mem_unitaryGroup (n := Fin N))
  have hHs : IsSelfAdjoint Hint := by
    rw [hHint]
    exact isSelfAdjoint_sum _ fun i _ ↦ hM.isSelfAdjoint hUl r i
  -- the restrictions
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hB := MatterLattice.finite_energyBox (E := (Fin D → ZMod L) × Fin D)
    (V := Fin D → ZMod L) (m := Finset (Fin N)) hb.finite
  have hBK : ∀ M, ∀ ψ ∈ F, cut (MatterLattice.energyBox ((Fin D → ZMod L) × Fin D)
      (Fin D → ZMod L) (Finset (Fin N)) ev M) ψ ∈ F := fun M ψ hψ ↦ by
    rw [hF] at hψ ⊢
    exact MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hM.unitary hT hb.casimir_eq M hψ
  have hne : ∀ d, (energiesOn F d Hint).Nonempty := fun d ↦
    ⟨_, ketL2 (pattern o s), by
      rw [hF]
      exact ketL2_pattern_mem_physicalSubspace hl hr specialUnitaryHom_mem_unitaryGroup
        (fun g ↦ g.2.2) hb.vacuum _,
      (Set.finite_singleton (pattern o s)).subset fun x hx ↦ by
        by_contra h0
        exact hx (by rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (Set.mem_singleton_iff.2 h1)]),
      orthonormal_ketL2.1 _, rfl⟩
  -- the ground states for a positive mass and both colourings
  have hpos : ∀ s' : (Fin D → ZMod L) → Bool,
      (∀ e, s' ((hypercubicTorus L D).dst e) = !s' ((hypercubicTorus L D).src e)) →
      ∀ m : ℝ, 0 < m → m ≤ x₀ * θ → 24 * (D + 1) * Real.exp (-(L ^ D / 2)) * j ≤ ε * (m * N) →
      ∃ Ψ, IsGappedGroundStateOn F
        (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredField (Fin N) s' m)) Hint Ψ
        (staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s' m)
        ((1 - ε) * min (2 * D * N * j) (m * N * L ^ D)) ∧
        ∀ v, 1 - ε ≤ ∑' x, staggeredDensity (Fin N) s' v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 := by
    intro s' hs' m hm hmx hcond
    have h1 := (H L hLeven hL r hs' ha hθ hθa hm hmx ht hteq hβ hβle hj).1 (by linarith)
    rw [← hF, ← hHint] at h1
    have h0 : 0 ≤ min (2 * D * N * j) (m * N * L ^ D) := by positivity
    obtain ⟨Ψ, E₀, h2, h3⟩ := h1
    exact exists_groundState_of_pos hHs hev (fun _ ↦ ha.le) hB MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev) hBK (mul_nonneg (by linarith) h0)
      ⟨Ψ, E₀, h2.of_le (mul_le_mul_of_nonneg_right (by linarith) h0), by
        simpa only [Fintype.card_fin] using h3⟩
  -- the energies for a positive mass and both colourings
  set A : ℝ := Fintype.card (Fin N) / 2 * Fintype.card (Fin D → ZMod L) with hA
  have hA' : A = N * L ^ D / 2 := by rw [hA, hcardV, Fintype.card_fin]; ring
  have hLip : ∀ (s' : (Fin D → ZMod L) → Bool) (m m' : ℝ),
      staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s' m' ≤
        staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s' m + |m' - m| * A :=
    fun s' ↦ staggeredGroundEnergy_le_add hev (fun _ ↦ ha.le) hne
  set m₀ : ℝ := 24 * (D + 1) * Real.exp (-(L ^ D / 2)) * j / (ε * N) with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  have hm₀' : ε * (m₀ * N) = 24 * (D + 1) * Real.exp (-(L ^ D / 2)) * j := by
    rw [hm₀]; field_simp
  have hm₀A : 2 * m₀ * A = 24 * (D + 1) * L ^ D * Real.exp (-(L ^ D / 2)) * j / ε := by
    rw [hm₀, hA']; field_simp
  have hcusp : ∀ s' : (Fin D → ZMod L) → Bool,
      (∀ e, s' ((hypercubicTorus L D).dst e) = !s' ((hypercubicTorus L D).src e)) →
      ∀ m : ℝ, 0 ≤ m → m ≤ x₀ * θ →
      staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s' m ≤
        staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s' 0 - (1 - ε) * m * A +
          2 * m₀ * A := by
    intro s' hs' m hm hmx
    refine le_sub_of_slope (by rw [hA]; positivity) (by linarith) hm₀0 hm (hLip s') fun h1 ↦ ?_
    obtain ⟨Ψ, h2, h3⟩ := hpos s' hs' m₀ hm₀0 (h1.trans hmx) hm₀'.ge
    exact staggeredGroundEnergy_le_of_eigen hev (fun _ ↦ ha.le) hB MatterLattice.monotone_energyBox
      (MatterLattice.exists_mem_energyBox hev) hBK h1 h2.mem h2.norm_eq_one h2.eigen h3
  -- a negative mass is a positive one for the opposite colouring
  have hs' : ∀ e, (fun v ↦ !s v) ((hypercubicTorus L D).dst e) =
      !(fun v ↦ !s v) ((hypercubicTorus L D).src e) := fun e ↦ congrArg not (hs e)
  have hflip : ∀ m, staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint (fun v ↦ !s v) m =
      staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s (-m) := fun m ↦ by
    rw [staggeredGroundEnergy, staggeredField_not]; rfl
  intro m hm
  refine ⟨fun hm0 hcond ↦ ?_, ?_, ?_⟩
  · rcases hm0.lt_or_gt with h0 | h0
    · rw [abs_of_neg h0] at hm hcond ⊢
      obtain ⟨Ψ, h1, h2⟩ := hpos (fun v ↦ !s v) hs' (-m) (neg_pos.2 h0) hm hcond
      rw [hflip, staggeredField_not, neg_neg] at h1
      refine ⟨Ψ, h1, fun h3 ↦ absurd h3 h0.not_gt, fun _ v ↦ ?_⟩
      have h3 := h2 v
      simp only [staggeredDensity_not, neg_mul, tsum_neg] at h3
      linarith
    · rw [abs_of_pos h0] at hm hcond ⊢
      obtain ⟨Ψ, h1, h2⟩ := hpos s hs m h0 hm hcond
      exact ⟨Ψ, h1, fun _ ↦ h2, fun h3 ↦ absurd h3 h0.not_gt⟩
  · have h1 := hLip s m 0
    rw [zero_sub, abs_neg, hA'] at h1
    linarith
  · rw [← hm₀A, show |m| * N * L ^ D / 2 = |m| * A by rw [hA']; ring, ← mul_assoc]
    rcases le_total 0 m with h0 | h0
    · rw [abs_of_nonneg h0] at hm ⊢
      exact hcusp s hs m h0 hm
    · rw [abs_of_nonpos h0] at hm ⊢
      have h1 := hcusp (fun v ↦ !s v) hs' (-m) (neg_nonneg.2 h0) hm
      rwa [hflip, hflip, neg_neg, neg_zero] at h1

/-- **A first-order transition at zero mass.** Let `N ≥ 3`. There is an eigenbasis `b` of the
electric energy of a link of `SU(N)`, such that for every dimension `D ≥ 1` and all `K ≥ 1`,
`0 < ε < 1` there is `x₀ > 0` with the following property. Fix `a > 0`, `0 < θ ≤ x₀ a`, a mass
`m ≠ 0` with `|m| ≤ x₀ θ`, and `δ > 0`. Then for all large even `L` the Hamiltonian `H(m)` on the
torus `(ℤ/L)^D`, as in `LGT.YangMills.exists_staggeredDensity_torus`, has one ground state on the
gauge-invariant states, with the gap `(1 - ε) 2 D N θ²/(a C_F)`, and

* the staggered density in the ground state is at least `1 - ε` at every vertex if `m > 0`, and at
  most `-(1 - ε)` if `m < 0`;
* the ground energy satisfies `E(m) ≤ E(0) - (1 - ε) |m| N L^D / 2 + δ`.

The number `ε` does not depend on `m`. So the density jumps by at least `2 (1 - ε)` at `m = 0` if
the limit `L → ∞` is taken before `m → 0±`, and every limit point `e(m)` of the energies for each
vertex satisfies `e(m) ≤ e(0) - (1 - ε) |m| N / 2` on both sides of `m = 0`. -/
theorem exists_firstOrderTransition_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 →
      ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a θ m δ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → m ≠ 0 → |m| ≤ x₀ * θ →
        0 < δ → ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L →
        ∀ {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          {s : (Fin D → ZMod L) → Bool} (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
        (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        ∀ F, F = physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ →
        ∀ Hint, Hint = ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i →
          (∃ Ψ : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)),
            IsGappedGroundStateOn F
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredField (Fin N) s m)) Hint Ψ
              (staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s m)
              ((1 - ε) * (2 * D * N * (θ ^ 2 / (a * fundamentalCasimir (Fin N))))) ∧
            (0 < m → ∀ v,
              1 - ε ≤ ∑' x, staggeredDensity (Fin N) s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2) ∧
            (m < 0 → ∀ v,
              ∑' x, staggeredDensity (Fin N) s v (x (.inr v)).2 * ‖Ψ x‖ ^ 2 ≤ -(1 - ε))) ∧
          staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s m ≤
            staggeredGroundEnergy (Fin N) F ev (fun _ ↦ a) Hint s 0 -
              (1 - ε) * (|m| * N * L ^ D / 2) + δ := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_staggeredDensity_torus hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε hε1 ↦ ?_⟩
  obtain ⟨x₀, L₀, hx₀, H⟩ := H D hD K ε hK hε hε1
  refine ⟨x₀, hx₀, ?_⟩
  intro a θ m δ ha hθ hθa hm0 hm hδ
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hm' : 0 < |m| := abs_pos.2 hm0
  set j := θ ^ 2 / (a * fundamentalCasimir (Fin N)) with hj
  have hj0 : 0 < j := by rw [hj]; positivity
  set w : ℝ := min (ε * (|m| * N) / (4 * j)) (ε * δ / (4 * j)) with hw
  have hw0 : 0 < w := lt_min (by positivity) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_volume (D + 1) hw0
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * D * j / |m|)
  refine ⟨max L₀ (max n₁ n₂), ?_⟩
  intro L _ hLeven hL t β s r hs ht hteq hβ hβle F hF Hint hHint
  have hL0 : 1 ≤ L := NeZero.pos L
  have hLD : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hLD1 : (1 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast hL0.trans hLD
  have h1 := hn₁ (L ^ D) ((((le_max_left _ _).trans (le_max_right _ _)).trans hL).trans hLD)
  have h3 : -(1 / 2 * ((L ^ D : ℕ) : ℝ)) = -((L : ℝ) ^ D / 2) := by push_cast; ring
  rw [h3] at h1
  push_cast at h1
  set e := Real.exp (-((L : ℝ) ^ D / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hw1 : 4 * j * w ≤ ε * (|m| * N) := by
    have := min_le_left (ε * (|m| * N) / (4 * j)) (ε * δ / (4 * j))
    rwa [← hw, le_div_iff₀' (by positivity)] at this
  have hw2 : 4 * j * w ≤ ε * δ := by
    have := min_le_right (ε * (|m| * N) / (4 * j)) (ε * δ / (4 * j))
    rwa [← hw, le_div_iff₀' (by positivity)] at this
  have h4 : 24 * (D + 1) * (L : ℝ) ^ D * e * j ≤ 4 * j * w := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * j)
    linarith
  have h5 : 24 * (D + 1) * e * j ≤ 24 * (D + 1) * (L : ℝ) ^ D * e * j := by
    have := mul_le_mul_of_nonneg_left hLD1 (by positivity : 0 ≤ 24 * (D + 1) * e * j)
    linarith
  have h6 : 2 * D * N * j ≤ |m| * N * (L : ℝ) ^ D := by
    have h7 : (n₂ : ℝ) ≤ (L : ℝ) ^ D := by
      exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans hL).trans hLD
    have h8 := hn₂.trans h7
    rw [div_le_iff₀ hm'] at h8
    have := mul_le_mul_of_nonneg_left h8 hN0.le
    linarith
  obtain ⟨hA, -, hB⟩ := H L hLeven ((le_max_left _ _).trans hL) r hs ha hθ hθa ht hteq hβ hβle hj F
    hF Hint hHint m hm
  refine ⟨?_, hB.trans (add_le_add_right ?_ _)⟩
  · obtain ⟨Ψ, h7, h8⟩ := hA hm0 (h5.trans (h4.trans hw1))
    rw [min_eq_left h6] at h7
    exact ⟨Ψ, h7, h8⟩
  · rw [div_le_iff₀ hε]
    linarith

end YangMills

end LGT

end
