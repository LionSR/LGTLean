/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupInstances
import LGTLean.Examples.FiniteGroupStringTension
import LGTLean.Examples.MagneticTransition

/-!
# Confinement and deconfinement of the Kogut–Susskind Hamiltonian of a finite gauge group

Let `G` be a finite group with the link space `ℂ[G]`, and on the torus `(ℤ/L)^d`

`H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`, `a > 0`, `|β| ≤ x₀ a`,

with `h = Σ_g w(g) (1 - Θ_g)`, a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, whose support generates
`G`, and a unitary representation `D` of dimension `N` in which the central elements act by numbers,
not all of them by one. Let `ω₀_i` be the energies of the gauge-invariant states, `ω_j` those with a
static charge `D` at `x` and the conjugate one at `y ≠ x`, and
`F(x, y) = -T log (Σ_j e^{-ω_j/T} / Σ_i e^{-ω₀_i/T})`. With positive constants that depend on `G`,
`w`, `D` and `d`:

* **a string tension down to zero temperature** (`LGT.GroupElement.hasMagneticStringTension`): for
  every `0 < T ≤ a/y₀` and every `L ≥ 2`, `F(x, y) ≥ a (σ |x-y| - c)`, and
  `E_{xy} - E₀ ≥ a (σ |x-y| - c)` for the lowest energies. The sign of `β` is arbitrary;
* **both phases** for the same couplings (`LGT.GroupElement.exists_magnetic_transition`): for
  `β ≤ 0` and `T ≥ a/s₀`, `L ≥ L₀`, `4 ∣ L`, the partition function with the charges is at least
  `N²/2` times that without, at every distance.

Examples: `ℤ_N`, `N ≥ 2`, and the quaternion group
(`LGT.GroupElement.hasMagneticStringTension_zmod`,
`LGT.GroupElement.hasMagneticStringTension_quaternion`). These are the statements of
`LGTLean/Examples/MagneticTransition.lean` for `SU(N)`.

A confinement phase at strong coupling and low temperature for every compact group, continuous or
discrete, with continuous time is announced in the abstract of C. Borgs, Commun. Math. Phys. 116,
309 (1988). The paper itself was not read, and the proof here is not taken from it.

**Scope.** The magnetic term is small compared with the electric one. Nothing is proved between the
two ranges of temperature. The energies `k²` on `ℤ_N`, `N ≥ 4`, do not satisfy `w ≥ 0`.
-/

open ManyBody Matrix Finset LGT.YangMills
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

section Energies

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]

/-- The energies `ω` of an orthonormal basis `φ` of the gauge-invariant states on `(ℤ/L)^d`, of
eigenvectors of `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`, `h = Σ_g w(g) (1 - Θ_g)`. -/
def IsTorusEnergies (L d : ℕ) [NeZero L] (D : G →* Matrix n n ℂ) (w : G → ℝ) (a β : ℝ)
    {J : Type*} (φ : J → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))) (ω : J → ℝ) : Prop :=
  IsFixedEigenbasis (groupBasis (noMatterBasis _)) (gaugeHom (hypercubicTorus L d) (noMatter _ D))
    (ksHamiltonian (hypercubicTorus L d) (noMatter _ D) (ClassHeat.laplace w) a β
      (QuantumDouble.hypercubicPlaquettes L d)) φ ω

/-- The energies `ω` of an orthonormal basis `φ` of the gauge-invariant states on `(ℤ/L)^d` with a
static charge `D` at `x` and the conjugate one at `y`, of eigenvectors of
`H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`. -/
def IsTorusPairEnergies (L d : ℕ) [NeZero L] (D : G →* Matrix n n ℂ) (w : G → ℝ) (a β : ℝ)
    (x y : Fin d → ZMod L) {J : Type*}
    (φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))) (ω : J → ℝ) : Prop :=
  IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
    (gaugeHom (hypercubicTorus L d) (quarkPair D x y))
    (ksHamiltonian (hypercubicTorus L d) (quarkPair D x y) (ClassHeat.laplace w) a β
      (QuantumDouble.hypercubicPlaquettes L d)) φ ω

/-- **A string tension that does not depend on the temperature.** There are positive `σ`, `x₀`, `y₀`
and `c ≥ 0` such that for `a > 0`, `|β| ≤ x₀ a`, on `(ℤ/L)^d` for every `L ≥ 2`, and `x ≠ y`:

1. `F(x, y) = -τ log (Σ_j e^{-ω_j/τ} / Σ_i e^{-ω₀_i/τ}) ≥ a (σ |x-y| - c)` for all `0 < τ ≤ a/y₀`;
2. `E_{xy} - E₀ ≥ a (σ |x-y| - c)` for the lowest energies with and without the charges.

Both sums are positive. -/
def HasMagneticStringTension (D : G →* Matrix n n ℂ) (w : G → ℝ) (d : ℕ) : Prop :=
  ∃ σ c x₀ y₀ : ℝ, 0 < σ ∧ 0 ≤ c ∧ 0 < x₀ ∧ 0 < y₀ ∧ ∀ {a β : ℝ}, 0 < a → |β| ≤ x₀ * a →
    ∀ (L : ℕ) [NeZero L], 1 < L → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsTorusEnergies L d D w a β φ₀ ω₀ → IsTorusPairEnergies L d D w a β x y φ ω →
        (∀ τ, 0 < τ → τ ≤ a / y₀ → 0 < ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
          0 < ∑ j, Real.exp (-(τ⁻¹ * ω j)) ∧ a * (σ * latticeDist y x - c) ≤
            -τ * Real.log ((∑ j, Real.exp (-(τ⁻¹ * ω j))) / ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)))) ∧
        ∀ E₀ E : ℝ, IsLeast (Set.range ω₀) E₀ → IsLeast (Set.range ω) E →
          a * (σ * latticeDist y x - c) ≤ E - E₀

end Energies

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n : Type} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {w : G → ℝ}

/-- **Linear confinement at every low temperature**, in time slices: there are `C ≥ 1`, `x₀`,
`y₀ > 0` such that for `a > 0`, `|β| ≤ x₀ a` and `(m + 1) y₀ τ ≤ a`, on `(ℤ/L)^d` for every `L ≥ 2`
and `x ≠ y`, `Σ_j e^{-ω_j/τ} ≤ (C e^{-|x-y|})^{m+1} Σ_i e^{-ω₀_i/τ}`, and both sums are positive. -/
theorem exists_magnetic_confinement [Nonempty n] (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hz : ∃ z ∈ Subgroup.center G, ∃ ζ : ℂ, ζ ≠ 1 ∧ D z = ζ • 1) (d : ℕ) :
    ∃ C x₀ y₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ 0 < y₀ ∧ ∀ {a β : ℝ}, 0 < a → |β| ≤ x₀ * a →
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → (m + 1) * (y₀ * τ) ≤ a → ∀ (L : ℕ) [NeZero L], 1 < L →
        ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
          {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
            (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
          {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
            (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
          IsTorusEnergies L d D w a β φ₀ ω₀ → IsTorusPairEnergies L d D w a β x y φ ω →
          0 < ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧ 0 < ∑ j, Real.exp (-(τ⁻¹ * ω j)) ∧
            ∑ j, Real.exp (-(τ⁻¹ * ω j)) ≤ (C * Real.exp (-(latticeDist y x : ℝ))) ^ (m + 1) *
              ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) := by
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, h⟩ := exists_sum_exp_pair_le_pow hw hgen hU hz
    (12 * d ^ 2 + 2 * d)
  refine ⟨C, ε₀ / y₀, y₀, hC, by positivity, hy₀, fun {a β} ha hβa τ m hτ0 hτ L _ hL {x y} hxy
    {J₀ J} _ _ {φ₀ φ ω₀ ω} h₀ hφ ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨l⟩ := QuantumDouble.hypercubicTorus_connected (L := L) x y
  obtain ⟨h1, h2⟩ := h (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) (fun v ↦ by
      refine le_trans ?_ (Nat.le_add_left (2 * d) (12 * d ^ 2))
      convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    (fun v ↦ (card_filter_plaquettes_torus_le v).trans (Nat.le_add_right _ _))
    (fun p ↦ Finset.card_pos.1 (by rw [card_links_hypercubicSquares]; norm_num))
    (fun p ↦ (card_links_hypercubicSquares p).le) (y₀ / a) m (by positivity)
    (β₀ := τ⁻¹) (by
      rw [← mul_div_assoc, div_le_iff₀ ha, le_inv_mul_iff₀ hτ0]
      linarith) (div_mul_cancel₀ _ ha.ne').ge (by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      rw [div_mul_eq_mul_div, le_div_iff₀ hy₀] at hβa
      linarith) hxy h₀ hφ (latticeDist y) (latticeDist_self y) (latticeDist_link y)
  have : Nonempty J := nonempty_of_isFixedEigenbasis_pair hU hxy l hφ
  exact ⟨h1, sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty, h2⟩

/-- **A string tension down to zero temperature for a finite gauge group with the magnetic term**, a
class function `w ≥ 0` whose support generates the group, and a unitary representation in which a
central element acts by a number `≠ 1`. -/
theorem hasMagneticStringTension [Nonempty n] (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hz : ∃ z ∈ Subgroup.center G, ∃ ζ : ℂ, ζ ≠ 1 ∧ D z = ζ • 1) (d : ℕ) :
    HasMagneticStringTension D w d := by
  obtain ⟨C, x₀, y₀, hC, hx₀, hy₀, hconf⟩ := exists_magnetic_confinement hw hgen hU hz d
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  refine ⟨1 / (2 * y₀), Real.log C / y₀, x₀, y₀, by positivity, by positivity, hx₀, hy₀,
    fun {a β} ha hβa L _ hL {x y} hxy {J₀ J} _ _ {φ₀ φ ω₀ ω} hφ₀ hφ ↦ ?_⟩
  set ℓ : ℝ := (latticeDist y x : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have key : ∀ τ, 0 < τ → τ ≤ a / y₀ → 0 < ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
      0 < ∑ j, Real.exp (-(τ⁻¹ * ω j)) ∧ a * (1 / (2 * y₀) * ℓ - Real.log C / y₀) ≤
      -τ * Real.log ((∑ j, Real.exp (-(τ⁻¹ * ω j))) / ∑ i, Real.exp (-(τ⁻¹ * ω₀ i))) := by
    intro τ hτ0 hτ
    -- the number of time slices
    set r : ℝ := a / (y₀ * τ) with hr
    have hr1 : 1 ≤ r := by
      rw [hr, one_le_div (by positivity)]
      rw [le_div_iff₀ hy₀] at hτ
      linarith
    obtain ⟨m, hm⟩ : ∃ m, ⌊r⌋₊ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 hr1).ne'
    have h1 : ((m : ℝ) + 1) ≤ r := by
      have h2 := Nat.floor_le (zero_le_one.trans hr1)
      rw [hm] at h2
      exact_mod_cast h2
    have h2 : r ≤ 2 * ((m : ℝ) + 1) := by
      have h3 := Nat.lt_floor_add_one r
      rw [hm] at h3
      push_cast at h3
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hrτ : r * τ = a / y₀ := by
      rw [hr]
      field_simp
    obtain ⟨hZ, hZxy, hle⟩ := hconf ha hβa τ m hτ0 (by
      rw [hr, le_div_iff₀ (by positivity)] at h1
      exact h1) L hL hxy hφ₀ hφ
    refine ⟨hZ, hZxy, ?_⟩
    have h4 : Real.log ((∑ j, Real.exp (-(τ⁻¹ * ω j))) / ∑ i, Real.exp (-(τ⁻¹ * ω₀ i))) ≤
        (m + 1) * (Real.log C - ℓ) := by
      have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
      have h5 := Real.log_le_log (div_pos hZxy hZ) ((div_le_iff₀ hZ).2 hle)
      rw [Real.log_pow, Real.log_mul hC0 (Real.exp_pos _).ne', Real.log_exp] at h5
      push_cast at h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ0.le
    have h6 : a / y₀ ≤ 2 * (τ * (m + 1)) := by
      rw [← hrτ]
      nlinarith
    have h7 : τ * (m + 1) ≤ a / y₀ := by
      rw [← hrτ]
      nlinarith
    have h8 : a * (1 / (2 * y₀) * ℓ - Real.log C / y₀) =
        a / y₀ / 2 * ℓ - a / y₀ * Real.log C := by
      field_simp
    rw [h8]
    nlinarith [mul_le_mul_of_nonneg_right h6 hℓ0, mul_le_mul_of_nonneg_right h7 hlogC]
  refine ⟨key, fun E₀ E hE₀ hE ↦ ?_⟩
  -- the limit of low temperatures
  obtain ⟨⟨i₀, rfl⟩, hmin⟩ := hE₀
  obtain ⟨⟨j₀, rfl⟩, -⟩ := hE
  have hcard : 1 ≤ (Fintype.card J₀ : ℝ) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  have hlog : 0 ≤ Real.log (Fintype.card J₀) := Real.log_nonneg hcard
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set τ := min (a / y₀) (ε / (Real.log (Fintype.card J₀) + 1)) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  obtain ⟨hZ, hZxy, h1⟩ := key τ hτ0 (min_le_left _ _)
  refine h1.trans ?_
  have h2 : ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ≤
      Fintype.card J₀ * Real.exp (-(τ⁻¹ * ω₀ i₀)) := by
    refine (sum_le_sum fun i _ ↦ Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hmin ⟨i, rfl⟩) (inv_pos.2 hτ0).le))).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 : Real.exp (-(τ⁻¹ * ω j₀)) ≤ ∑ j, Real.exp (-(τ⁻¹ * ω j)) :=
    single_le_sum (f := fun j ↦ Real.exp (-(τ⁻¹ * ω j))) (fun _ _ ↦ (Real.exp_pos _).le)
      (mem_univ j₀)
  have h4 := Real.log_le_log hZ h2
  have h5 := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
  rw [Real.log_exp] at h5
  rw [Real.log_div hZxy.ne' hZ.ne']
  have h6 : τ * Real.log (Fintype.card J₀) ≤ ε := by
    have h7 : τ ≤ ε / (Real.log (Fintype.card J₀) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h7
    nlinarith
  have h7 : ∀ E : ℝ, τ * (τ⁻¹ * E) = E := fun E ↦ mul_inv_cancel_left₀ hτ0.ne' E
  nlinarith [mul_le_mul_of_nonneg_left h4 hτ0.le, mul_le_mul_of_nonneg_left h5 hτ0.le,
    h7 (ω j₀), h7 (ω₀ i₀)]

/-- **Confinement and deconfinement for the Kogut–Susskind Hamiltonian of a finite gauge group with
its magnetic term.** Let `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`,
whose support generates `G`, let `D` be a unitary representation of dimension `N` in which the
central elements act by numbers, not all of them by one, for example an irreducible one that is not
trivial on the centre, and let `d ≥ 2`. There are positive constants, `s₀ < y₀`, and `L₀` such that
for `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`, `a > 0`, `β ≤ 0`, `|β| ≤ x₀ a`, on `(ℤ/L)^d`:

1. for all `0 < τ ≤ a/y₀` and every `L ≥ 2`: `Z_{xy} ≤ C e^{-|x-y|} Z` for all `x ≠ y`, and more
   precisely `Z_{xy} ≤ (C e^{-|x-y|})^{m+1} Z` if `(m + 1) y₀ τ ≤ a`;
2. for all `τ ≥ a/s₀` and `L ≥ L₀` with `4 ∣ L`: `Z_{xy} ≥ (N²/2) Z` for all `x ≠ y`.

`Z = Σ_i e^{-ω₀_i/τ} > 0` and `Z_{xy} = Σ_j e^{-ω_j/τ}` are the sums over the energies of the
gauge-invariant states, without charges and with a static charge `D` at `x` and the conjugate one at
`y`. -/
theorem exists_magnetic_transition (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1)
    (hne : ∃ z ∈ Subgroup.center G, D z ≠ 1) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C x₀ y₀ s₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ 0 < s₀ ∧ s₀ < y₀ ∧ ∃ L₀ : ℕ,
      ∀ {a β : ℝ}, 0 < a → β ≤ 0 → |β| ≤ x₀ * a → ∀ τ : ℝ, 0 < τ → ∀ (L : ℕ) [NeZero L],
        ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
          {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
            (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
          {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
            (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
          IsTorusEnergies L d D w a β φ₀ ω₀ → IsTorusPairEnergies L d D w a β x y φ ω →
          (∀ m : ℕ, 1 < L → (m + 1) * (y₀ * τ) ≤ a → 0 < ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
            ∑ j, Real.exp (-(τ⁻¹ * ω j)) ≤ (C * Real.exp (-(latticeDist y x : ℝ))) ^ (m + 1) *
              ∑ i, Real.exp (-(τ⁻¹ * ω₀ i))) ∧
          (a / s₀ ≤ τ → L₀ ≤ L → 4 ∣ L → 0 < ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
            (Fintype.card n : ℝ) ^ 2 / 2 * ∑ i, Real.exp (-(τ⁻¹ * ω₀ i)) ≤
              ∑ j, Real.exp (-(τ⁻¹ * ω j))) := by
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨z, -, hz⟩ := hne
    exact hz (Subsingleton.elim _ _)
  have hz : ∃ z ∈ Subgroup.center G, ∃ ζ : ℂ, ζ ≠ 1 ∧ D z = ζ • 1 := by
    obtain ⟨z, hz, h1⟩ := hne
    obtain ⟨ζ, hζ⟩ := hcen z hz
    exact ⟨z, hz, ζ, fun h ↦ h1 (by rw [hζ, h, one_smul]), hζ⟩
  obtain ⟨C, x₀, y₀, hC, hx₀, hy₀, hconf⟩ := exists_magnetic_confinement hw hgen hU hz d
  obtain ⟨s₁, hs₁, L₀, hdec⟩ := exists_magnetic_deconfinement_finite hw hU hcen hd (ε := 1 / 2)
    (by norm_num)
  set s₀ := min (min s₁ (s₁ / x₀)) (y₀ / 2) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hsy : s₀ ≤ y₀ / 2 := min_le_right _ _
  have hs1 : s₀ ≤ s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hsx : s₀ ≤ s₁ / x₀ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C, x₀, y₀, s₀, hC, hx₀, hs₀0, by linarith, L₀, fun {a β} ha hβ hβa τ hτ0 L _ {x y} hxy
    {J₀ J} _ _ {φ₀ φ ω₀ ω} hφ₀ hφ ↦ ⟨fun m hL hm ↦ ?_, fun hτ hL h4 ↦ ?_⟩⟩
  · obtain ⟨h1, -, h2⟩ := hconf ha hβa τ m hτ0 hm L hL hxy hφ₀ hφ
    exact ⟨h1, h2⟩
  · have hτ' : 0 < τ⁻¹ := inv_pos.2 hτ0
    have hs : τ⁻¹ * a ≤ s₀ := by
      rw [div_le_iff₀ hs₀0] at hτ
      rw [inv_mul_le_iff₀ hτ0]
      exact hτ
    obtain ⟨h1, h2⟩ := hdec L hL h4 (mul_pos hτ' ha).le (hs.trans hs1)
      (mul_nonpos_of_nonneg_of_nonpos hτ'.le hβ) (by
        rw [abs_of_nonpos hβ] at hβa
        calc _ = τ⁻¹ * -β := by ring
          _ ≤ τ⁻¹ * (x₀ * a) := mul_le_mul_of_nonneg_left hβa hτ'.le
          _ = x₀ * (τ⁻¹ * a) := by ring
          _ ≤ x₀ * (s₁ / x₀) := mul_le_mul_of_nonneg_left (hs.trans hsx) hx₀.le
          _ = s₁ := mul_div_cancel₀ _ hx₀.ne') hxy hφ₀ hφ
    refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
    ring

/-- **A string tension down to zero temperature for `ℤ_N`**, `N ≥ 2`, with a charge one and the
electric energy `Σ_{g = ±1} (1 - Θ_g)`, with the magnetic term. -/
theorem hasMagneticStringTension_zmod (N : ℕ) [NeZero N] (hN : 2 ≤ N) (d : ℕ) :
    HasMagneticStringTension (cyclicCharge N) (cyclicWeight N) d := by
  obtain ⟨z, hz, h1⟩ := (cyclicCharge_center N hN).2
  obtain ⟨ζ, hζ⟩ := (cyclicCharge_center N hN).1 z hz
  exact hasMagneticStringTension (isLaplaceWeight_cyclicWeight N) (closure_cyclicWeight N)
    (cyclicCharge_mem_unitaryGroup N) ⟨z, hz, ζ, fun h ↦ h1 (by rw [hζ, h, one_smul]), hζ⟩ d

/-- **A string tension down to zero temperature for the quaternion group** `Q₈`, with a charge in
the two-dimensional representation and the electric energy `Σ_g (1 - Θ_g)`, with the magnetic
term. -/
theorem hasMagneticStringTension_quaternion (d : ℕ) :
    HasMagneticStringTension quaternionRep (fullWeight (QuaternionGroup 2)) d := by
  obtain ⟨z, hz, h1⟩ := quaternionRep_center.2
  obtain ⟨ζ, hζ⟩ := quaternionRep_center.1 z hz
  exact hasMagneticStringTension (isLaplaceWeight_fullWeight _) (closure_fullWeight _)
    quaternionRep_mem_unitaryGroup ⟨z, hz, ζ, fun h ↦ h1 (by rw [hζ, h, one_smul]), hζ⟩ d

end GroupElement

end LGT

end
