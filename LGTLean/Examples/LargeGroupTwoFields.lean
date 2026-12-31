/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTwoFieldOrder
import LGTLean.Examples.LargeGroupCrossover
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Models.PureGauge.TwoFieldHamiltonian

/-!
# Three regimes of a finite group of large order in two fields

Let `G` be a finite group with `q` elements, abelian or not, `L ≥ 2`, and on all wave functions of
the configurations of the links of the `L × L` torus

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, b, J, h ≥ 0`

(`LGT.GroupElement.twoFieldHamiltonian`): the gauge theory with a matter field with values in `G`,
in the unitary gauge. Let `m = min (2a + 2h) (min (b + 2h) (2a + J))`.

* `LGT.GroupElement.exists_groundEnergy_two_fields` — **the lowest energy `E₀` satisfies**

  `(1 - 1/√q) m L² ≤ E₀ ≤ m L²`.

  So for `q → ∞` the energy per vertex is the least of three linear functions, uniformly in `L`.
* `LGT.GroupElement.IsLowest.three_regimes` — **a sharp crossover between three regimes**. Let
  `s > 0`. In every state of the lowest energy, uniformly in `L`:
  - for `2a + s ≤ b`, `2h + s ≤ J` nearly all plaquettes have trivial holonomy and nearly all
    vertices no charge, as in the topologically ordered state;
  - for `b + s ≤ 2a`, `b + 2h + 2s ≤ 2a + J`, `s ≤ J` nearly all links have zero flux, as in the
    strongly coupled state;
  - for `J + s ≤ 2h`, `J + 2a + 2s ≤ 2h + b`, `s ≤ b` nearly all links have the value one, as in
    the Higgs state.

  Each time the density of the exceptions is at most `m / (√q s)`, and the two other projections
  hold for at most this part of the volume plus `1/√q`.

So for large `q` the regimes meet near three half lines, `2a = b` with `2h < J`, `2h = J` with
`2a < b`, and `2a - 2h = b - J` with `2a > b`, which start at `(a, h) = (b/2, J/2)`. The last one
separates the strongly coupled regime from the Higgs regime.

*Proof.* Of the projections `Q_p`, `P_e`, `P'_e`, `R_v` only neighbours in this chain do not
commute, and neighbours are nearly orthogonal: `‖A x‖² + ‖B x‖² ≤ (1 + 1/√q) ‖x‖²`
(`LGT.norm_sq_add_norm_sq_le`). So the mean densities `y, x, w, z` of the excitations satisfy
`x + y ≥ 1 - 1/√q`, `x + w ≥ 1 - 1/√q`, `z + w ≥ 1 - 1/√q`, and the least value of the energy
`2a x + b y + J z + 2h w` under these conditions is `(1 - 1/√q) m`. The constant functions and the
indicator functions of the flat configurations and of the configuration one give the upper bound.

**Limits.** These are not phase transitions at a fixed group: the bounds allow continuous changes
in windows of the relative width `1/√q`, and far out on the third line, where `a` and `h` are of the
order `√q b` or `√q J`, they do not separate the two regimes. For `b = J = 0` and `a = h` the links
are independent and the lowest energy is `2 a L² (1 - 1/√q)`, so the constant in the lower bound is
the best one (this remark is not proved here).
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-- **Two nearly orthogonal projections**: `‖Q x‖² + ‖P x‖² ≤ (1 + 1/√q) ‖x‖²`. -/
theorem norm_sq_add_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q P : H →ₗ[ℂ] H} (hQ : Q.IsSymmetric) (hQ2 : ∀ x, Q (Q x) = Q x) (hP : P.IsSymmetric)
    (hP2 : ∀ x, P (P x) = P x) {q : ℝ} (hq : 0 < q) (hPQ : ∀ x, ‖P (Q x)‖ ^ 2 ≤ ‖x‖ ^ 2 / q)
    (x : H) : ‖Q x‖ ^ 2 + ‖P x‖ ^ 2 ≤ (1 + 1 / √q) * ‖x‖ ^ 2 := by
  have h1 := sum_projection_le (P := fun _ : Unit ↦ P) (s := univ) hQ hQ2 (fun _ _ ↦ hP)
    (fun _ _ ↦ hP2) zero_le_one zero_le_one hq (fun _ _ ↦ hPQ) x
  simpa using h1

/-- The least value of the energy of a chain: `x + y ≥ t`, `x + w ≥ t`, `z + w ≥ t` imply
`A x + B y + C z + D w ≥ t min (A + D) (min (B + D) (A + C))`. -/
theorem le_chain {A B C D x y z w t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : t ≤ x + y) (h2 : t ≤ x + w)
    (h3 : t ≤ z + w) :
    t * min (A + D) (min (B + D) (A + C)) ≤ A * x + B * y + (C * z + D * w) := by
  -- the weights of the three conditions
  have h4 : min (A + D) (min (B + D) (A + C)) =
      min A B + min C D + min (A - min A B) (D - min C D) := by
    simp only [min_def]
    split_ifs <;> linarith
  set l := min A B with hl
  set r := min C D with hr
  set c := min (A - l) (D - r) with hc
  have l1 : l ≤ A := min_le_left _ _
  have l2 : l ≤ B := min_le_right _ _
  have r1 : r ≤ C := min_le_left _ _
  have r2 : r ≤ D := min_le_right _ _
  have c1 : c ≤ A - l := min_le_left _ _
  have c2 : c ≤ D - r := min_le_right _ _
  have l0 : 0 ≤ l := le_min hA hB
  have r0 : 0 ≤ r := le_min hC hD
  have c0 : 0 ≤ c := le_min (sub_nonneg.2 l1) (sub_nonneg.2 r2)
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 l0, mul_le_mul_of_nonneg_left h2 c0,
    mul_le_mul_of_nonneg_left h3 r0, mul_nonneg hx (by linarith : 0 ≤ A - l - c),
    mul_nonneg hy (by linarith : 0 ≤ B - l), mul_nonneg hz (by linarith : 0 ≤ C - r),
    mul_nonneg hw (by linarith : 0 ≤ D - r - c)]

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝓗" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

/-! ### The mean densities -/

/-- The mean density of the links with flux, `Σ_e ⟨1 - P_e⟩ / (2 L²)`. -/
def fluxDensity (f : 𝓗) : ℝ := fluxForm f / (2 * L ^ 2 * ‖f‖ ^ 2)

/-- The mean density of the plaquettes with nontrivial holonomy, `Σ_p ⟨1 - Q_p⟩ / L²`. -/
def vortexDensity (f : 𝓗) : ℝ :=
  vortexForm (squareTorus L) (squareTorusPlaquettes L) f / (L ^ 2 * ‖f‖ ^ 2)

/-- The mean density of the charges, `Σ_v ⟨1 - R_v⟩ / L²`. -/
def chargeDensity (f : 𝓗) : ℝ := chargeForm (squareTorus L) f / (L ^ 2 * ‖f‖ ^ 2)

/-- The mean density of the links with a value other than one, `Σ_e ⟨1 - P'_e⟩ / (2 L²)`. -/
def fieldDensity (f : 𝓗) : ℝ := fieldForm f / (2 * L ^ 2 * ‖f‖ ^ 2)

theorem sq_L_pos : (0 : ℝ) < L ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2

theorem density_mem {f : 𝓗} (hf : f ≠ 0) :
    (0 ≤ fluxDensity f ∧ fluxDensity f ≤ 1) ∧ (0 ≤ vortexDensity f ∧ vortexDensity f ≤ 1) ∧
      (0 ≤ chargeDensity f ∧ chargeDensity f ≤ 1) ∧ 0 ≤ fieldDensity f ∧ fieldDensity f ≤ 1 := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hL := sq_L_pos (L := L)
  have h1 := fluxForm_mem f
  have h2 := vortexForm_mem (squareTorus L) (squareTorusPlaquettes L) f
  have h3 := chargeForm_mem (squareTorus L) f
  have h4 := fieldForm_mem f
  rw [card_squareTorus_links _] at h1 h4
  rw [card_plaquettes] at h2 h3
  exact ⟨⟨div_nonneg h1.1 (by positivity), div_le_one_of_le₀ h1.2 (by positivity)⟩,
    ⟨div_nonneg h2.1 (by positivity), div_le_one_of_le₀ h2.2 (by positivity)⟩,
    ⟨div_nonneg h3.1 (by positivity), div_le_one_of_le₀ h3.2 (by positivity)⟩,
    div_nonneg h4.1 (by positivity), div_le_one_of_le₀ h4.2 (by positivity)⟩

variable (G L) in
/-- **The Hamiltonian in two fields on the `L × L` torus.** -/
abbrev torusTwoFieldHamiltonian (a b J h : ℝ) : 𝓗 →ₗ[ℂ] 𝓗 :=
  twoFieldHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b J h

/-- The energy as a function of the densities. -/
theorem re_inner_eq (a b J h : ℝ) {f : 𝓗} (hf : f ≠ 0) :
    RCLike.re ⟪f, torusTwoFieldHamiltonian G L a b J h f⟫_ℂ =
      L ^ 2 * (2 * a * fluxDensity f + b * vortexDensity f +
        (J * chargeDensity f + 2 * h * fieldDensity f)) * ‖f‖ ^ 2 := by
  have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h1 : ∀ x : ℝ, RCLike.re (x : ℂ) = x := Complex.ofReal_re
  rw [inner_twoFieldHamiltonian, h1, fluxDensity, vortexDensity, chargeDensity, fieldDensity]
  field_simp

theorem fluxDensity_eq {f : 𝓗} (hf : f ≠ 0) :
    fluxDensity f = 1 - (∑ e, ‖linkAverage e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hL := sq_L_pos (L := L)
  rw [fluxDensity, fluxForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    card_squareTorus_links _,
    sub_div, div_self (by positivity), mul_assoc 2]

theorem vortexDensity_eq {f : 𝓗} (hf : f ≠ 0) : vortexDensity f =
    1 - (∑ v, ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2) / (L ^ 2 * ‖f‖ ^ 2) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hL := sq_L_pos (L := L)
  rw [vortexDensity, vortexForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    card_plaquettes, sub_div, div_self (by positivity)]

theorem chargeDensity_eq {f : 𝓗} (hf : f ≠ 0) : chargeDensity f =
    1 - (∑ v, ‖vertexAverage (squareTorus L) v f‖ ^ 2) / (L ^ 2 * ‖f‖ ^ 2) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hL := sq_L_pos (L := L)
  rw [chargeDensity, chargeForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    card_plaquettes, sub_div, div_self (by positivity)]

theorem fieldDensity_eq {f : 𝓗} (hf : f ≠ 0) :
    fieldDensity f = 1 - (∑ e, ‖unitPart e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hL := sq_L_pos (L := L)
  rw [fieldDensity, fieldForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    card_squareTorus_links _,
    sub_div, div_self (by positivity), mul_assoc 2]

/-- Trivial holonomy and zero flux of a link that determines the holonomy. -/
theorem flatPart_add_linkAverage_le {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    [DecidableEq E] (Λ : Lattice V E) {x : V} (ℓ : Λ.Path x x) (e : E)
    (huniq : ∀ (g : E → G) (h h' : G), ℓ.holonomy (Function.update g e h) = 1 →
      ℓ.holonomy (Function.update g e h') = 1 → h = h') (f : EuclideanSpace ℂ (E → G)) :
    ‖flatPart Λ ℓ f‖ ^ 2 + ‖linkAverage e f‖ ^ 2 ≤ (1 + 1 / √(Fintype.card G)) * ‖f‖ ^ 2 :=
  norm_sq_add_norm_sq_le (isSymmetric_flatPart (G := G) Λ ℓ) (flatPart_flatPart (G := G) Λ ℓ)
    (isSymmetric_linkAverage (G := G) e) (linkAverage_linkAverage (G := G) e)
    (Nat.cast_pos.2 Fintype.card_pos)
    (norm_sq_linkAverage_flatPart_le (G := G) Λ ℓ e huniq) f

/-- A bound for each plaquette and each of its links, summed over the torus. -/
theorem sum_sum_sideSet_le (hL : 2 ≤ L) {A : ZMod L × ZMod L → ℝ}
    {B : (ZMod L × ZMod L) × Bool → ℝ} {c : ℝ} (h : ∀ v, ∀ e ∈ plaquetteLinks v, A v + B e ≤ c) :
    2 * ∑ v, A v + ∑ e, B e ≤ 2 * (L ^ 2 * c) := by
  have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset (ZMod L × ZMod L))) ↦ sum_le_sum (h v)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_sideSet hL, sum_sum_sideSet hL,
    ← mul_sum, card_univ, card_plaquettes] at h1
  linarith

/-- Trivial holonomy of a plaquette and zero flux of a link in it are nearly exclusive. -/
theorem flux_add_vortex (hL : 2 ≤ L) {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxDensity f + vortexDensity f := by
  have hN : 0 < L ^ 2 * ‖f‖ ^ 2 := mul_pos sq_L_pos (by positivity)
  have h0 : ∀ v : ZMod L × ZMod L, ∀ e ∈ plaquetteLinks v,
      ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 + ‖linkAverage e f‖ ^ 2 ≤
        (1 + 1 / √(Fintype.card G)) * ‖f‖ ^ 2 := fun v e he ↦
    flatPart_add_linkAverage_le (squareTorus L) (squarePlaquette v) e
      (fun g ↦ holonomy_update_unique hL v he g) f
  have h1 : 2 * ∑ v, ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 +
      ∑ e, ‖linkAverage e f‖ ^ 2 ≤ 2 * (L ^ 2 * ((1 + 1 / √(Fintype.card G)) * ‖f‖ ^ 2)) :=
    sum_sum_sideSet_le hL h0
  rw [fluxDensity_eq hf, vortexDensity_eq hf]
  revert h1
  generalize ∑ v, ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 = A
  generalize ∑ e, ‖linkAverage e f‖ ^ 2 = B
  intro h1
  have h2 : B / (2 * (L ^ 2 * ‖f‖ ^ 2)) + A / (L ^ 2 * ‖f‖ ^ 2) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [← mul_div_mul_left _ (L ^ 2 * ‖f‖ ^ 2) (two_ne_zero' ℝ), ← add_div,
      div_le_iff₀ (mul_pos two_pos hN)]
    linarith
  linarith

/-- Zero flux of a link and the value one are nearly exclusive. -/
theorem flux_add_field {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ fluxDensity f + fieldDensity f := by
  have hN : 0 < L ^ 2 * ‖f‖ ^ 2 := mul_pos sq_L_pos (by positivity)
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h1 := sum_le_sum fun e (_ : e ∈ (univ : Finset ((ZMod L × ZMod L) × Bool))) ↦
    norm_sq_add_norm_sq_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e)
      (isSymmetric_linkAverage e) (linkAverage_linkAverage e) hq
      (norm_sq_linkAverage_unitPart_le e) f
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_squareTorus_links _] at h1
  rw [fluxDensity_eq hf, fieldDensity_eq hf]
  have h2 : (∑ e, ‖linkAverage e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) +
      (∑ e, ‖unitPart e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [← add_div, div_le_iff₀ (mul_pos two_pos hN)]
    linarith
  linarith

/-- No charge at the source of a link and the value one are nearly exclusive. -/
theorem charge_add_field (hL : 2 ≤ L) {f : 𝓗} (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤ chargeDensity f + fieldDensity f := by
  have : Fact (1 < L) := ⟨hL⟩
  have hN : 0 < L ^ 2 * ‖f‖ ^ 2 := mul_pos sq_L_pos (by positivity)
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h1 := sum_le_sum fun e (_ : e ∈ (univ : Finset ((ZMod L × ZMod L) × Bool))) ↦
    norm_sq_add_norm_sq_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e)
      (isSymmetric_vertexAverage (squareTorus L) e.1) (vertexAverage_vertexAverage _ e.1) hq
      (norm_sq_vertexAverage_unitPart_le (squareTorus L) (rect_src_ne_dst e) (Or.inl rfl)) f
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_squareTorus_links _] at h1
  have h2 : ∑ e : (ZMod L × ZMod L) × Bool, ‖vertexAverage (squareTorus L) e.1 f‖ ^ 2 =
      2 * ∑ v, ‖vertexAverage (squareTorus L) v f‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul, ← mul_sum]
  rw [h2] at h1
  rw [chargeDensity_eq hf, fieldDensity_eq hf]
  have h3 : (∑ v, ‖vertexAverage (squareTorus L) v f‖ ^ 2) / (L ^ 2 * ‖f‖ ^ 2) +
      (∑ e, ‖unitPart e f‖ ^ 2) / (2 * (L ^ 2 * ‖f‖ ^ 2)) ≤ 1 + 1 / √(Fintype.card G) := by
    rw [← mul_div_mul_left _ (L ^ 2 * ‖f‖ ^ 2) (two_ne_zero' ℝ), ← add_div,
      div_le_iff₀ (mul_pos two_pos hN)]
    linarith
  linarith

/-! ### The lowest energy -/

/-- `f` is a state of the lowest energy `E₀` of the Hamiltonian in two fields on the torus. -/
structure IsLowest (a b J h E₀ : ℝ) (f : 𝓗) : Prop where
  ne_zero : f ≠ 0
  energy : torusTwoFieldHamiltonian G L a b J h f = (E₀ : ℂ) • f
  lowest : ∀ f' : 𝓗, E₀ * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', torusTwoFieldHamiltonian G L a b J h f'⟫_ℂ

/-- The least of the energies per vertex of the three simple states. -/
def threeMin (a b J h : ℝ) : ℝ := min (2 * a + 2 * h) (min (b + 2 * h) (2 * a + J))

section Lowest

variable {a b J h E₀ : ℝ} {f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)}

/-- The energy as a function of the densities. -/
theorem IsLowest.energy_eq (hf : IsLowest a b J h E₀ f) :
    E₀ = L ^ 2 * (2 * a * fluxDensity f + b * vortexDensity f +
      (J * chargeDensity f + 2 * h * fieldDensity f)) := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  have h1 := re_inner_eq a b J h hf.ne_zero
  rw [hf.energy, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have h2 : RCLike.re ((E₀ : ℂ) * ((‖f‖ : ℂ) ^ 2)) = E₀ * ‖f‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  exact mul_right_cancel₀ hn.ne' (h2.symm.trans h1)

/-- **The lower bound for all states.** -/
theorem threeMin_le (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hf : f ≠ 0) : (1 - 1 / √(Fintype.card G)) * threeMin a b J h ≤
      2 * a * fluxDensity f + b * vortexDensity f +
        (J * chargeDensity f + 2 * h * fieldDensity f) := by
  have h1 := flux_add_vortex hL hf
  have h2 := flux_add_field hf
  have h3 := charge_add_field hL hf
  obtain ⟨m1, m2, m3, m4⟩ := density_mem hf
  exact le_chain (by positivity) hb hJ (by positivity) m1.1 m2.1 m3.1 m4.1 h1 h2 h3

/-- **The upper bound**, from three simple states. -/
theorem IsLowest.le_threeMin (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hf : IsLowest a b J h E₀ f) : E₀ ≤ L ^ 2 * threeMin a b J h := by
  have hL2 := sq_L_pos (L := L)
  have hmin : ∀ f' : 𝓗, f' 1 = 1 → ∀ m, 2 * a * fluxDensity f' + b * vortexDensity f' +
      (J * chargeDensity f' + 2 * h * fieldDensity f') ≤ m → E₀ ≤ L ^ 2 * m := fun f' h1 m hm ↦ by
    have h2 : f' ≠ 0 := fun h ↦ by simp [h] at h1
    have hn : 0 < ‖f'‖ ^ 2 := by positivity
    have h3 := hf.lowest f'
    rw [re_inner_eq a b J h h2] at h3
    exact (le_of_mul_le_mul_right h3 hn).trans (mul_le_mul_of_nonneg_left hm hL2.le)
  have hne : ∀ f' : 𝓗, f' 1 = 1 → f' ≠ 0 := fun f' h1 h ↦ by simp [h] at h1
  -- no charges and trivial holonomy
  set f₁ : 𝓗 := WithLp.toLp 2 fun g ↦ open scoped Classical in
    if IsFlat (squareTorusPlaquettes L) g then 1 else 0 with hf₁
  have u₁ : f₁ 1 = 1 := ite_eq_left fun v ↦ by
    rw [holonomy_squarePlaquette]
    simp
  have v₁ : vortexDensity f₁ = 0 := by
    rw [vortexDensity, vortexForm, sum_eq_zero, zero_div]
    intro v _
    have h1 : flatPart (squareTorus L) (squareTorusPlaquettes L v).2 f₁ = f₁ := by
      ext g
      rw [flatPart_apply]
      split_ifs with h2
      · rfl
      · exact (ite_eq_right fun h3 ↦ h2 (h3 v)).symm
    rw [h1, sub_self]
  have c₁ : chargeDensity f₁ = 0 := by
    rw [chargeDensity, chargeForm, sum_eq_zero, zero_div]
    intro v _
    have h1 : vertexAverage (squareTorus L) v f₁ = f₁ := by
      ext g
      have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h2 : ∀ x : G,
          f₁ (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) g) = f₁ g := fun x ↦ by
        have h3 := isFlat_gaugeAct_iff (Λ := squareTorus L) (squareTorusPlaquettes L) (Pi.mulSingle
            v x) g
        by_cases h4 : IsFlat (squareTorusPlaquettes L) g
        · exact (ite_eq_left (h3.2 h4)).trans (ite_eq_left h4).symm
        · exact (ite_eq_right fun h5 ↦ h4 (h3.1 h5)).trans (ite_eq_right h4).symm
      rw [vertexAverage_apply]
      simp only [h2, sum_const, card_univ, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hq]
    rw [h1, sub_self]
  -- no flux
  set f₂ : 𝓗 := WithLp.toLp 2 fun _ ↦ 1 with hf₂
  have x₂ : fluxDensity f₂ = 0 := by
    rw [fluxDensity, fluxForm, sum_eq_zero, zero_div]
    intro e _
    have h1 : linkAverage e f₂ = f₂ := by
      ext g
      rw [linkAverage_apply]
      simp [hf₂]
    rw [h1, sub_self]
  have c₂ : chargeDensity f₂ = 0 := by
    rw [chargeDensity, chargeForm, sum_eq_zero, zero_div]
    intro v _
    have h1 : vertexAverage (squareTorus L) v f₂ = f₂ := by
      ext g
      rw [vertexAverage_apply]
      simp [hf₂]
    rw [h1, sub_self]
  -- the value one on all links
  set f₃ : 𝓗 := WithLp.toLp 2 fun g ↦ if g = 1 then 1 else 0 with hf₃
  have v₃ : vortexDensity f₃ = 0 := by
    rw [vortexDensity, vortexForm, sum_eq_zero, zero_div]
    intro v _
    have h1 : flatPart (squareTorus L) (squareTorusPlaquettes L v).2 f₃ = f₃ := by
      ext g
      rw [flatPart_apply]
      split_ifs with h2
      · rfl
      · refine (ite_eq_right fun h3 ↦ h2 ?_).symm
        rw [h3]
        exact Lattice.Path.holonomy_one _
    rw [h1, sub_self]
  have w₃ : fieldDensity f₃ = 0 := by
    rw [fieldDensity, fieldForm, sum_eq_zero, zero_div]
    intro e _
    have h1 : unitPart e f₃ = f₃ := by
      ext g
      rw [unitPart_apply]
      split_ifs with h2
      · rfl
      · exact (ite_eq_right fun h3 ↦ h2 (by rw [h3]; rfl)).symm
    rw [h1, sub_self]
  obtain ⟨m1, -, -, m4⟩ := density_mem (hne f₁ u₁)
  obtain ⟨-, n2, -, n4⟩ := density_mem (hne f₂ rfl)
  obtain ⟨o1, -, o3, -⟩ := density_mem (hne f₃ (ite_eq_left rfl))
  rw [threeMin, mul_min_of_nonneg _ _ hL2.le, mul_min_of_nonneg _ _ hL2.le]
  refine le_min (hmin f₁ u₁ _ ?_) (le_min (hmin f₂ rfl _ ?_) (hmin f₃ (ite_eq_left rfl) _ ?_))
  · rw [v₁, c₁]
    nlinarith [m1.2, m4.2]
  · rw [x₂, c₂]
    nlinarith [n2.2, n4.2]
  · rw [v₃, w₃]
    nlinarith [o1.2, o3.2]

end Lowest

/-- **The lowest energy in two fields**: there is a state of the lowest energy, and the energy is
between `(1 - 1/√q) m L²` and `m L²`, `m = min (2a + 2h) (min (b + 2h) (2a + J))`. -/
theorem exists_groundEnergy_two_fields (hL : 2 ≤ L) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) : ∃ (E₀ : ℝ) (f : 𝓗), IsLowest a b J h E₀ f ∧
      (1 - 1 / √(Fintype.card G)) * threeMin a b J h * L ^ 2 ≤ E₀ ∧
        E₀ ≤ threeMin a b J h * L ^ 2 := by
  obtain ⟨E₀, f, -, hf0, hf, hmin⟩ := exists_lowest
    (isSymmetric_twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) a b J h)
    (W := ⊤) (fun _ _ ↦ Submodule.mem_top) top_ne_bot
  have h1 : IsLowest a b J h E₀ f := ⟨hf0, hf, fun x ↦ hmin x Submodule.mem_top⟩
  refine ⟨E₀, f, h1, ?_, ?_⟩
  · rw [h1.energy_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (threeMin_le hL ha hb hJ hh hf0) sq_L_pos.le
  · rw [mul_comm]
    exact h1.le_threeMin ha hb hJ hh

/-- **Three regimes, with sharp crossovers for large `q`.** See the module docstring. The densities
are those of the links with flux, of the plaquettes with nontrivial holonomy, of the charges, and of
the links with a value other than one. -/
theorem IsLowest.three_regimes {a b J h E₀ : ℝ} {f : 𝓗} (hf : IsLowest a b J h E₀ f) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {s : ℝ} (hs : 0 < s) :
    let c := 1 / √(Fintype.card G : ℝ)
    let ε := c * threeMin a b J h / s
    (2 * a + s ≤ b → 2 * h + s ≤ J → vortexDensity f + chargeDensity f ≤ ε ∧
      1 - c - ε ≤ fluxDensity f ∧ 1 - c - ε ≤ fieldDensity f) ∧
    (b + s ≤ 2 * a → b + 2 * h + 2 * s ≤ 2 * a + J → s ≤ J →
      fluxDensity f + chargeDensity f ≤ ε ∧
        1 - c - ε ≤ vortexDensity f ∧ 1 - c - ε ≤ fieldDensity f) ∧
    (J + s ≤ 2 * h → J + 2 * a + 2 * s ≤ 2 * h + b → s ≤ b →
      vortexDensity f + fieldDensity f ≤ ε ∧
        1 - c - ε ≤ fluxDensity f ∧ 1 - c - ε ≤ chargeDensity f) := by
  intro c ε
  have hL2 := sq_L_pos (L := L)
  have h1 := flux_add_vortex hL hf.ne_zero
  have h2 := flux_add_field hf.ne_zero
  have h3 := charge_add_field hL hf.ne_zero
  obtain ⟨⟨x0, -⟩, ⟨y0, -⟩, ⟨z0, -⟩, w0, -⟩ := density_mem hf.ne_zero
  have h4 := hf.le_threeMin ha hb hJ hh
  rw [hf.energy_eq] at h4
  replace h4 := le_of_mul_le_mul_left h4 hL2
  change 1 - c ≤ _ at h1 h2 h3
  set x := fluxDensity f
  set y := vortexDensity f
  set z := chargeDensity f
  set w := fieldDensity f
  set m := threeMin a b J h with hm
  have hε : ∀ u, u * s ≤ c * m → u ≤ ε := fun u hu ↦ (le_div_iff₀ hs).2 hu
  refine ⟨fun r1 r2 ↦ ?_, fun r1 r2 r3 ↦ ?_, fun r1 r2 r3 ↦ ?_⟩
  · have hm1 : m = 2 * a + 2 * h := by
      rw [hm, threeMin, min_eq_left (le_min (by linarith) (by linarith))]
    have h5 : y + z ≤ ε := hε _ (by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * a),
        mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * h),
        mul_le_mul_of_nonneg_right r1 y0, mul_le_mul_of_nonneg_right r2 z0])
    exact ⟨h5, by linarith, by linarith⟩
  · have hm1 : m = b + 2 * h := by
      rw [hm, threeMin, min_eq_left (by linarith : b + 2 * h ≤ 2 * a + J),
        min_eq_right (by linarith)]
    have h5 : x + z ≤ ε := hε _ (by
      -- the weight of the condition on `x + w`
      obtain ⟨l, l0, l1, l2, l3⟩ : ∃ l, 0 ≤ l ∧ l ≤ 2 * h ∧ b + l + s ≤ 2 * a ∧
          2 * h - l + s ≤ J := by
        rcases le_total (2 * h + s) J with h6 | h6
        · exact ⟨0, le_rfl, by linarith, by linarith, by linarith⟩
        · exact ⟨2 * h + s - J, by linarith, by linarith, by linarith, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 l0,
        mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * h - l),
        mul_le_mul_of_nonneg_right l2 x0, mul_le_mul_of_nonneg_right l3 z0])
    exact ⟨h5, by linarith, by linarith⟩
  · have hm1 : m = 2 * a + J := by
      rw [hm, threeMin, min_eq_right (by linarith : 2 * a + J ≤ b + 2 * h),
        min_eq_right (by linarith)]
    have h5 : y + w ≤ ε := hε _ (by
      obtain ⟨l, l0, l1, l2, l3⟩ : ∃ l, 0 ≤ l ∧ l ≤ 2 * a ∧ J + l + s ≤ 2 * h ∧
          2 * a - l + s ≤ b := by
        rcases le_total (2 * a + s) b with h6 | h6
        · exact ⟨0, le_rfl, by linarith, by linarith, by linarith⟩
        · exact ⟨2 * a + s - b, by linarith, by linarith, by linarith, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hJ, mul_le_mul_of_nonneg_left h2 l0,
        mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * a - l),
        mul_le_mul_of_nonneg_right l2 w0, mul_le_mul_of_nonneg_right l3 y0])
    exact ⟨h5, by linarith, by linarith⟩

/-- For an abelian group this is the operator of `LGT.AbelianFields.exists_twoFieldOrder`. -/
theorem ofLp_torusTwoFieldHamiltonian {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b J h : ℝ) (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :
    (torusTwoFieldHamiltonian G L a b J h f).ofLp =
      AbelianFields.twoFieldOperator G L a b J h f.ofLp := by
  funext g
  simp only [twoFieldHamiltonian, waveHamiltonian, AbelianFields.twoFieldOperator,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, linkAverage_apply, flatPart_apply, vertexAverage_apply,
    unitPart_apply]
  rw [← add_assoc]
  rfl

end GroupElement

end LGT

end
