/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.SelfAdjoint
import LGTLean.Net.QuadraticForm
import LGTLean.Net.SemiboundedSelfAdjoint
import LGTLean.Realization.ChargedScalarDensity

/-!
# A charged scalar field with a quartic potential

The Hamiltonian `H` of `LGTLean/Models/ChargedScalar/Defs.lean` with a quartic self-interaction of
the field,

`H_λ = H + Σ_v λ_v (φ†_v φ_v)²`,

on an arbitrary finite lattice without links from a vertex to itself
(`LGT.ChargedScalar.quarticHamiltonian`). For `λ = 0` it is `H`
(`LGT.ChargedScalar.quarticHamiltonian_zero`). The quartic term creates and annihilates up to two
pairs, with coefficients that are quadratic in the occupations, so that the criterion that applies
to `H` for all energies and couplings does not apply to `H_λ`.

**Main theorem.** `H_λ` is bounded from below and essentially self-adjoint on the finite
combinations of the product states (`LGT.ChargedScalar.exists_le_formValue_quarticHamiltonian`,
`LGT.ChargedScalar.isSelfAdjoint_closure_quarticHamiltonian`) if
(`LGT.ChargedScalar.IsSemibounded`)

* the electric energy of every link is bounded from below;
* `λ_v ≥ 0` for every vertex;
* for every vertex there are `ρ_v ≥ r_v` and `C_v` with `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v`;
* `ρ_v + r_v ≥ 2 Σ |t_e|`, with the sum over the links `e` at `v`, for every vertex with `λ_v = 0`.

For a kinetic energy `κ π†π` and a mass term `M φ†φ` one has `ρ = κ + M` and `r = M - κ`: the third
condition is `κ ≥ 0`, for any real `M`, and the last one is `M ≥ Σ |t_e|`. So where `λ_v > 0` the
mass term may have either sign and the hopping amplitudes are arbitrary. This case is in
`LGTLean/Models/ChargedScalar/HiggsPotential.lean`.

*Proof.* With `X = φ†φ ≥ 0` and `Y = π†π ≥ 0` one has
`ρ (N + 1) + r (a†b† + b a) = ½ (ρ + r) X + ½ (ρ - r) Y`. The hopping term of a link from `v` to `w`
is at most `|t| (X_v + X_w)` as a form, and `λ X² + c X ≥ -c² / (4 λ)`. The magnetic terms are
bounded. The off-diagonal matrix elements grow quadratically in the occupations, and
`ManyBody.HasGrowth.isSelfAdjoint_closure_of_semibounded` applies.

Whether `H_λ` is essentially self-adjoint for electric energies that are not bounded from below, or
for `λ_v > 0` and `r_v > ρ_v`, is not decided here. The statements are not taken from a source.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ) (lam : V → ℝ)

/-! ### The Hamiltonian -/

/-- The Kogut–Susskind couplings with the quartic term `λ_v (φ†_v φ_v)²` at every vertex. -/
def quarticCouplings : (system χ u hc Λ s).KogutSusskind (P ⊕ P) (E ⊕ E) :=
  { couplings χ u hc Λ s plaq β f W r t with
    mass := fun v ↦ (couplings χ u hc Λ s plaq β f W r t).mass v + (lam v : ℂ) • density ^ 2
    mass_mem := fun v ↦ Subalgebra.add_mem _ ((couplings χ u hc Λ s plaq β f W r t).mass_mem v)
      (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (density_mem_invariants c (s v)) 2) _) }

/-! ### The forms of the on-site terms -/

section Form

variable [Finite V] [Finite E]

theorem isAdjoint_matterEmb_field (v : V) :
    IsAdjoint (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v (∑ σ, create σ))
      ((system χ u hc Λ s).matterEmb v (∑ σ, destroy σ)) := by
  rw [map_sum, map_sum]
  exact IsAdjoint.sum _ fun σ _ ↦ (GaugeSystem.isAdjointPair_tensor_matterEmb Λ
    (fun _ : E ↦ gaugeLink χ u hc) (fun v ↦ matter c (s v)) v
      (isAdjointPair_create_destroy σ)).basisInner_apply

/-- The form of the density is `‖φ_v x‖²`. -/
theorem formValue_density (v : V) (x : StateSpace Bool F V E) :
    formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v density) x =
      ‖toL2 (configBasis Bool F V E)
        ((system χ u hc Λ s).matterEmb v (∑ σ, destroy σ) x)‖ ^ 2 := by
  rw [density, map_mul, formValue_mul_self x (isAdjoint_matterEmb_field χ u hc Λ s v)]

theorem formValue_density_nonneg (v : V) (x : StateSpace Bool F V E) :
    0 ≤ formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v density) x :=
  formValue_density χ u hc Λ s v x ▸ sq_nonneg _

/-- The density of the momentum is nonnegative. -/
theorem formValue_momentumDensity_nonneg (v : V) (x : StateSpace Bool F V E) :
    0 ≤ formValue (configBasis Bool F V E)
      ((system χ u hc Λ s).matterEmb v momentumDensity) x := by
  have h1 := fun i ↦ (GaugeSystem.isAdjointPair_tensor_matterEmb Λ
    (fun _ : E ↦ gaugeLink χ u hc) (fun v ↦ matter c (s v)) v
      (isAdjointPair_cr_an i)).basisInner_apply
  have h2 : IsAdjoint (configBasis Bool F V E)
      ((system χ u hc Λ s).matterEmb v (cr false - an true))
      ((system χ u hc Λ s).matterEmb v (an false - cr true)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (an true), ← neg_one_smul ℂ (cr true),
      map_add, map_add, map_smul, map_smul]
    have h3 := IsAdjoint.add (h1 false) ((IsAdjoint.symm (h1 true)).smul (-1))
    rwa [show star (-1 : ℂ) = -1 by simp] at h3
  rw [momentumDensity, map_mul, formValue_mul_self x h2]
  exact sq_nonneg _

/-- The form of the quartic term is `‖φ†_v φ_v x‖²`. -/
theorem formValue_density_sq (v : V) (x : StateSpace Bool F V E) :
    formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v (density ^ 2)) x =
      ‖toL2 (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v density x)‖ ^ 2 := by
  have h1 := isAdjoint_matterEmb_field χ u hc Λ s (E := E) v
  have h2 : IsAdjoint (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v density)
      ((system χ u hc Λ s).matterEmb v density) := by
    rw [density, map_mul]
    exact h1.mul h1.symm
  rw [_root_.sq, map_mul, formValue_mul_self x h2]

/-- A function of the occupations of a vertex is a multiplication. -/
theorem matterEmb_diagEnd_eq (v : V) (g : (Bool → ℕ) → ℂ) :
    (system χ u hc Λ s).matterEmb v (diagEnd g) =
      diagonalEnd (configBasis Bool F V E) fun q ↦ g (q.1 v) :=
  (configBasis Bool F V E).ext fun q ↦ by
    rw [diagonalEnd_basis, tensorBasisBasis_apply]
    exact diagEnd_tensorBasis χ u hc Λ _ v g q.1 q.2

/-- **The bound from below at one vertex.** Let `W(m, n) ≥ ρ (m + n + 1) - C`, `2 δ ≤ ρ - r` and
`λ ≥ 0`, and `2 T + 2 δ ≤ ρ + r` if `λ = 0`. Then

`W(n^a, n^b) + r (a†b† + b a) + λ (φ†φ)² - T φ†φ ≥ 2 δ (n^a + n^b + 1) - C'`. -/
theorem le_formValue_onsite {W : ℕ → ℕ → ℝ} {r ρ C lam T δ : ℝ}
    (hW : ∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W m n) (hδ : 2 * δ ≤ ρ - r) (hlam : 0 ≤ lam)
    (hT : lam = 0 → 2 * T + 2 * δ ≤ ρ + r) (v : V) (x : StateSpace Bool F V E) :
    formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v
        (diagEnd fun n ↦ ((2 * δ * (n true + n false + 1) : ℝ) : ℂ))) x -
      (C + ((ρ + r) / 2 - T - δ) ^ 2 / (4 * lam)) * ‖toL2 (configBasis Bool F V E) x‖ ^ 2 ≤
    formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v
        (diagEnd (fun n ↦ (W (n true) (n false) : ℂ)) + (r : ℂ) • pair)) x +
      lam * formValue (configBasis Bool F V E)
        ((system χ u hc Λ s).matterEmb v (density ^ 2)) x -
      T * formValue (configBasis Bool F V E) ((system χ u hc Λ s).matterEmb v density) x := by
  set b := configBasis Bool F V E
  set X := formValue b ((system χ u hc Λ s).matterEmb v density) x with hX
  set Y := formValue b ((system χ u hc Λ s).matterEmb v momentumDensity) x with hY
  set D := formValue b ((system χ u hc Λ s).matterEmb v
    (diagEnd fun n ↦ (n true : ℂ) + n false + 1)) x with hD
  set Z := formValue b ((system χ u hc Λ s).matterEmb v pair) x with hZ
  have hX0 : 0 ≤ X := formValue_density_nonneg χ u hc Λ s v x
  have hY0 : 0 ≤ Y := formValue_momentumDensity_nonneg χ u hc Λ s v x
  have hXD : X = D + Z := by rw [hX, density_eq, map_add, formValue_add]
  have hYD : Y = D - Z := by
    rw [hY, momentumDensity_eq, sub_eq_add_neg, ← neg_one_smul ℂ pair, map_add, map_smul,
      formValue_add, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, formValue_smul]
    ring
  have h1 : ∀ a : ℝ, formValue b ((system χ u hc Λ s).matterEmb v
      (diagEnd fun n ↦ ((a * (n true + n false + 1) : ℝ) : ℂ))) x = a * D := fun a ↦ by
    rw [hD, matterEmb_diagEnd_eq, matterEmb_diagEnd_eq,
      show (fun q : Config Bool F V E ↦ (q.1 v true : ℂ) + q.1 v false + 1) =
        fun q ↦ ((q.1 v true + q.1 v false + 1 : ℝ) : ℂ) from funext fun q ↦ by push_cast; rfl,
      formValue_diagonalEnd, formValue_diagonalEnd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have h2 : ρ * D - C * ‖toL2 b x‖ ^ 2 ≤ formValue b ((system χ u hc Λ s).matterEmb v
      (diagEnd fun n ↦ (W (n true) (n false) : ℂ))) x := by
    have h3 := formValue_diagonalEnd_mono (b := b) x
      (ω := fun q ↦ ρ * (q.1 v true + q.1 v false + 1) + (-C))
      (ω' := fun q ↦ W (q.1 v true) (q.1 v false)) fun q ↦ by
        linarith [hW (q.1 v true) (q.1 v false)]
    rw [matterEmb_diagEnd_eq]
    refine le_trans (le_of_eq ?_) h3
    have h4 : (diagonalEnd b fun q : Config Bool F V E ↦
        ((ρ * (q.1 v true + q.1 v false + 1) + (-C) : ℝ) : ℂ)) =
        (diagonalEnd b fun q ↦ ((ρ * (q.1 v true + q.1 v false + 1) : ℝ) : ℂ)) +
          diagonalEnd b fun _ ↦ ((-C : ℝ) : ℂ) := b.ext fun q ↦ by
      rw [LinearMap.add_apply, diagonalEnd_basis, diagonalEnd_basis, diagonalEnd_basis, ← add_smul,
        ← Complex.ofReal_add]
    rw [h4, formValue_add, formValue_diagonalEnd_const, ← h1 ρ, matterEmb_diagEnd_eq]
    ring
  -- the quartic term controls the density
  have h5 : -(((ρ + r) / 2 - T - δ) ^ 2 / (4 * lam)) * ‖toL2 b x‖ ^ 2 ≤
      ((ρ + r) / 2 - T - δ) * X + lam * formValue b
        ((system χ u hc Λ s).matterEmb v (density ^ 2)) x := by
    rcases hlam.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, div_zero, neg_zero, zero_mul, zero_mul, add_zero]
      exact mul_nonneg (by linarith [hT h0.symm]) hX0
    · rw [formValue_density_sq]
      set a := (ρ + r) / 2 - T - δ
      set q := ‖toL2 b ((system χ u hc Λ s).matterEmb v density x)‖
      have h6 : X ≤ ‖toL2 b x‖ * q := (le_abs_self _).trans (abs_formValue_le_norm x)
      have h7 : -(|a| * (‖toL2 b x‖ * q)) ≤ a * X := by
        have h8 := mul_le_mul_of_nonneg_left h6 (abs_nonneg a)
        have h9 := neg_abs_le (a * X)
        rw [abs_mul, abs_of_nonneg hX0] at h9
        linarith
      have h8 : a ^ 2 / (4 * lam) * ‖toL2 b x‖ ^ 2 + lam * q ^ 2 - |a| * (‖toL2 b x‖ * q) =
          lam * (q - |a| / (2 * lam) * ‖toL2 b x‖) ^ 2 := by
        rw [← sq_abs a]
        field_simp
        ring
      have h9 : 0 ≤ lam * (q - |a| / (2 * lam) * ‖toL2 b x‖) ^ 2 :=
        mul_nonneg h0.le (sq_nonneg _)
      linarith
  rw [h1, map_add, map_smul, formValue_add, formValue_smul, ← hZ]
  have h6 : 0 ≤ (ρ - r - 2 * δ) * Y := mul_nonneg (by linarith) hY0
  have h7 : ((ρ + r) / 2 - T - δ) * X + (ρ - r - 2 * δ) * Y / 2 =
      ρ * D + r * Z - T * X - 2 * δ * D := by
    rw [hYD, hXD]
    ring
  linarith

end Form

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The Hamiltonian with a quartic potential** on the finite combinations of the product
states. -/
def quarticHamiltonian : Module.End ℂ (StateSpace Bool F V E) :=
  (quarticCouplings χ u hc Λ s plaq β f W r t lam).interaction.hamiltonian

/-- **The Hamiltonian with a quartic potential is gauge invariant.** -/
theorem commute_gauge_quarticHamiltonian (g : V → G) :
    Commute ((system χ u hc Λ s).gauge g : Module.End ℂ (StateSpace Bool F V E))
      (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) :=
  (quarticCouplings χ u hc Λ s plaq β f W r t lam).commute_gauge_hamiltonian g

/-- **The Hamiltonian is that of the theory without quartic term plus `Σ_v λ_v (φ†_v φ_v)²`.** -/
theorem quarticHamiltonian_eq_add :
    quarticHamiltonian χ u hc Λ s plaq β f W r t lam =
      hermitianHamiltonian χ u hc Λ s plaq β f W r t +
        ∑ v, (lam v : ℂ) • (system χ u hc Λ s).matterEmb v (density ^ 2) := by
  simp only [quarticHamiltonian, hermitianHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term]
  simp only [quarticCouplings, map_add, map_smul, Finset.sum_add_distrib]
  abel

/-- Without quartic terms the Hamiltonian is `LGT.ChargedScalar.hermitianHamiltonian`. -/
theorem quarticHamiltonian_zero :
    quarticHamiltonian χ u hc Λ s plaq β f W r t 0 =
      hermitianHamiltonian χ u hc Λ s plaq β f W r t := by
  simp [quarticHamiltonian_eq_add]

/-! ### The growth of the matrix elements -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [AddCommGroup F] in
theorem norm_densityAmp_le (i : Option Bool) (n : Bool → ℕ) : ‖densityAmp i n‖ ≤ Boson.level n + 1
    := by
  have h1 : (0 : ℝ) ≤ n true := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ n false := Nat.cast_nonneg _
  rcases i with - | - | -
  · have h3 : densityAmp none n = ((n true + n false + 1 : ℕ) : ℂ) := by
      simp [densityAmp]
    rw [h3, Complex.norm_natCast, Boson.level]
    push_cast
    rfl
  · rw [densityAmp, norm_mul, norm_bosonSq, norm_bosonSq, Boson.level]
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2, sq_nonneg (√(n true : ℝ) - √(n false : ℝ))]
  · rw [densityAmp, norm_mul, norm_bosonSq, norm_bosonSq, Boson.level]
    push_cast
    nlinarith [Real.sq_sqrt (add_nonneg h1 zero_le_one), Real.sq_sqrt (add_nonneg h2 zero_le_one),
      sq_nonneg (√((n true : ℝ) + 1) - √((n false : ℝ) + 1))]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [AddCommGroup F] in
theorem abs_occ_densityCfg_sub_le {i : Option Bool} {n : Bool → ℕ} (h : densityAmp i n ≠ 0) :
    |Boson.level (densityCfg i n) - Boson.level n| ≤ 2 := by
  rcases i with - | - | -
  · simp [densityCfg]
  · have h1 : n true ≠ 0 := fun h1 ↦ h (by simp [densityAmp, h1])
    have h2 : n false ≠ 0 := fun h1 ↦ h (by simp [densityAmp, h1])
    have h3 : Boson.level (densityCfg (some false) n) - Boson.level n = -2 := by
      simp only [Boson.level, densityCfg, Pi.sub_apply, e_self, e_of_ne (show true ≠ false by
          decide),
        e_of_ne (show false ≠ true by decide), Nat.sub_zero,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h1), Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h2)]
      push_cast
      ring
    rw [h3]
    norm_num
  · have h3 : Boson.level (densityCfg (some true) n) - Boson.level n = 2 := by
      simp only [Boson.level, densityCfg, Pi.add_apply, e_self, e_of_ne (show true ≠ false by
          decide),
        e_of_ne (show false ≠ true by decide)]
      push_cast
      ring
    rw [h3]
    norm_num

omit [Fintype P] in
/-- **The matrix elements of the quartic terms grow at most quadratically** in the occupations. -/
theorem hasGrowth_sum_density_sq :
    HasGrowth (configBasis Bool F V E) (fun q e ↦ AddCommGroup.cyclicCoset u (q.2 e))
      (fockWeight u) 2 (∑ v, (lam v : ℂ) • (system χ u hc Λ s).matterEmb v (density ^ 2)) := by
  have h1 : ∀ j : V × Option Bool × Option Bool, IsAdjointPair (configBasis Bool F V E) _ _ _ _ _ _
      := fun j ↦ (GaugeSystem.isAdjointPair_tensor_matterEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
    (fun v ↦ matter c (s v)) j.1 ((isAdjointPair_densityTerm j.2.1).mul
      (isAdjointPair_densityTerm j.2.2))).smul (lam j.1 * (1 / 2) : ℂ)
  have h2 := hasGrowth_fock (V := V) (E := E) u 0 h1 (m := 0) (d := fun _ ↦ 4)
    (c := fun j ↦ ‖(lam j.1 * (1 / 2) : ℂ)‖ * 3) (k := 2) (fun j q _ ↦ funext fun e ↦ by simp)
    (fun j q hq ↦ ?_) fun j q ↦ ?_
  · convert h2 using 1
    have h3 : (diagonalEnd (configBasis Bool F V E) fun q ↦
        (((0 : Config Bool F V E → ℝ) q : ℝ) : ℂ)) = 0 :=
      (configBasis Bool F V E).ext fun q ↦ by
        rw [diagonalEnd_basis, Pi.zero_apply, Complex.ofReal_zero, zero_smul]; rfl
    have h4 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [h3, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [density_sq_eq, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, star_mul', h4,
      Complex.star_def, Complex.conj_ofReal]
    rfl
  · have h3 := right_ne_zero_of_mul hq
    have h4 := abs_occ_densityCfg_sub_le (left_ne_zero_of_mul h3)
    have h5 := abs_occ_densityCfg_sub_le (right_ne_zero_of_mul h3)
    rw [totalOcc_update, Fintype.sum_bool, Fintype.sum_bool]
    unfold Boson.level at h4 h5
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h0 := Boson.level_nonneg (q.1 j.1)
    have h6 := occ_le_totalOcc q.1 j.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
      (show Boson.level (q.1 j.1) + 1 ≤ 1 + totalOcc q.1 by linarith) 2) (by norm_num))
    rw [norm_mul]
    by_cases h3 : densityAmp j.2.2 (q.1 j.1) = 0
    · rw [h3, norm_zero, zero_mul]
      positivity
    · have h4 := (abs_le.mp (abs_occ_densityCfg_sub_le h3)).2
      have h5 := norm_densityAmp_le j.2.1 (densityCfg j.2.2 (q.1 j.1))
      calc _ ≤ (Boson.level (q.1 j.1) + 1) * (Boson.level (q.1 j.1) + 3) :=
            mul_le_mul (norm_densityAmp_le _ _) (by linarith) (norm_nonneg _) (by linarith)
        _ ≤ _ := by nlinarith

/-- **The matrix elements of the Hamiltonian with a quartic potential grow at most quadratically**
in the occupations. -/
theorem hasGrowth_quarticHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    HasGrowth (configBasis Bool F V E) (fun q e ↦ AddCommGroup.cyclicCoset u (q.2 e))
      (fockWeight u) 2 (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) := by
  rw [quarticHamiltonian_eq_add]
  exact ((hasGrowth_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop).mono
    (one_le_fockWeight u) one_le_two).add (hasGrowth_sum_density_sq χ u hc Λ s lam)

/-! ### The bound from below -/

omit [DecidableEq E] [Fintype V] [Fintype P] in
/-- **The hopping rate at a vertex**: the sum of `|t_e|` over the links that begin or end there. -/
def hopRate (v : V) : ℝ :=
  ∑ e, ‖t e‖ * ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then 1 else 0)

/-- **The bound from below.** Let `λ_v ≥ 0`, and at every vertex `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v`
and `2 δ_v ≤ ρ_v - r_v`, and `2 T_v + 2 δ_v ≤ ρ_v + r_v` for the hopping rate `T_v` if `λ_v = 0`.
Then, as forms on the finite combinations of the product states,

`H_λ ≥ Σ_e f_e(E_e) + 2 Σ_v δ_v (n^a_v + n^b_v + 1) - C`. -/
theorem exists_le_formValue_quarticHamiltonian (hlam : ∀ v, 0 ≤ lam v) {δ : V → ℝ}
    (hW : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ 2 * δ v ≤ ρ - r v ∧
      (lam v = 0 → 2 * hopRate Λ t v + 2 * δ v ≤ ρ + r v)) :
    ∃ C : ℝ, ∀ x, formValue (configBasis Bool F V E) (diagonalEnd (configBasis Bool F V E)
        fun q ↦ (diagEnergy f (fun v m n ↦ 2 * δ v * (m + n + 1)) q : ℂ)) x -
          C * ‖toL2 (configBasis Bool F V E) x‖ ^ 2 ≤
      formValue (configBasis Bool F V E) (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) x := by
  choose ρ C hWρ hδ hT using hW
  set b := configBasis Bool F V E
  refine ⟨∑ v, (C v + ((ρ v + r v) / 2 - hopRate Λ t v - δ v) ^ 2 / (4 * lam v)) +
    ∑ p, 2 * ‖β p‖, fun x ↦ ?_⟩
  set X : V → ℝ := fun v ↦ formValue b ((system χ u hc Λ s).matterEmb v density) x with hX
  -- the magnetic terms
  have h1 : ∀ p, -(2 * ‖β p‖) * ‖toL2 b x‖ ^ 2 ≤
      formValue b (β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
        star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse) x := fun p ↦ by
    have h2 := (isAdjointPair_wilsonLoop χ u hc Λ (fun v ↦ matter c (s v)) (plaq p).2).smul (β p)
    have h3 := h2.isL2Bounded_add_two (norm_nonneg (β p)) fun q ↦ by simp
    rw [neg_mul]
    exact (abs_le.mp (abs_formValue_le x h3)).1
  -- the hopping terms
  have h3 : ∀ e, -(‖t e‖ * (X (Λ.src e) + X (Λ.dst e))) ≤
      formValue b (t e • ((system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u true) *
            (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, destroy σ))) +
        star (t e) • ((system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u false) *
            (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, destroy σ)))) x := fun e ↦ by
    have h4 : ∀ d, IsL2Bounded b ((system χ u hc Λ s).linkEmb e (shift u d)) 1 := fun d ↦
      (GaugeSystem.isAdjointPair_tensor_linkEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
        (fun v ↦ matter c (s v)) e (isAdjointPair_shift u d)).isL2Bounded zero_le_one
          fun _ ↦ by simp
    have h5 := (abs_le.mp (abs_formValue_smul_mul_mul_le x
      (isAdjoint_matterEmb_field χ u hc Λ s (Λ.src e)) (h4 true) (t e)
        (B := (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, destroy σ)))).1
    have h6 := (abs_le.mp (abs_formValue_smul_mul_mul_le x
      (isAdjoint_matterEmb_field χ u hc Λ s (Λ.dst e)) (h4 false) (star (t e))
        (B := (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, destroy σ)))).1
    rw [norm_star] at h6
    rw [← formValue_density, ← formValue_density] at h5 h6
    rw [formValue_add]
    simp only [hX]
    linarith
  have h4 : ∑ e, ‖t e‖ * (X (Λ.src e) + X (Λ.dst e)) = ∑ v, hopRate Λ t v * X v := by
    simp only [hopRate, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the vertices
  have h5 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
    le_formValue_onsite χ u hc Λ s (hWρ v) (hδ v) (hlam v) (hT v) v x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul] at h5
  have h6 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ h1 p
  have h7 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ h3 e
  rw [Finset.sum_neg_distrib, h4] at h7
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h6
  have h8 : (diagonalEnd b fun q ↦ (diagEnergy f (fun v m n ↦ 2 * δ v * (m + n + 1)) q : ℂ)) =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)) +
        ∑ v, (system χ u hc Λ s).matterEmb v
          (diagEnd fun n ↦ ((2 * δ v * (n true + n false + 1) : ℝ) : ℂ)) :=
    (sum_linkEmb_add_sum_matterEmb χ u hc Λ (fun v ↦ matter c (s v)) f
      fun v n ↦ 2 * δ v * (n true + n false + 1)).symm
  rw [h8, quarticHamiltonian_eq_add, hermitianHamiltonian_eq_sum]
  simp only [formValue_add, formValue_sum, formValue_smul]
  simp only [formValue_add] at h6 h7
  linarith

/-! ### Essential self-adjointness -/

omit [Fintype P] in
/-- **The conditions for a Hamiltonian that is bounded from below**: the electric energies are
bounded from below, `λ_v ≥ 0`, and at every vertex `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v` with
`ρ_v ≥ r_v`; where `λ_v = 0`, moreover `ρ_v + r_v` is at least twice the hopping rate. -/
structure IsSemibounded : Prop where
  electric : ∀ e, BddBelow (Set.range (f e))
  quartic_nonneg : ∀ v, 0 ≤ lam v
  onsite : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ r v ≤ ρ ∧
    (lam v = 0 → 2 * hopRate Λ t v ≤ ρ + r v)

variable {f W r t lam}

/-- **The Hamiltonian with a quartic potential is bounded from below.** -/
theorem exists_lower_bound_quarticHamiltonian (h : IsSemibounded Λ f W r t lam) :
    ∃ A : ℝ, ∀ x, -A * ‖toL2 (configBasis Bool F V E) x‖ ^ 2 ≤
      formValue (configBasis Bool F V E) (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) x := by
  choose m hm using h.electric
  obtain ⟨C, hC⟩ := exists_le_formValue_quarticHamiltonian χ u hc Λ s plaq β f W r t lam
    h.quartic_nonneg (δ := 0) fun v ↦ by
      obtain ⟨ρ, C, h1, h2, h3⟩ := h.onsite v
      exact ⟨ρ, C, h1, by simpa using h2, fun h0 ↦ by simpa using h3 h0⟩
  refine ⟨C - ∑ e, m e, fun x ↦ le_trans ?_ (hC x)⟩
  have h1 := formValue_diagonalEnd_mono (b := configBasis Bool F V E) x (ω := fun _ ↦ ∑ e, m e)
    (ω' := diagEnergy f fun v m n ↦ 2 * (0 : V → ℝ) v * (m + n + 1)) fun q ↦ by
      simp only [diagEnergy, fockEnergy, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact Finset.sum_le_sum fun e _ ↦ hm e ⟨_, rfl⟩
  rw [formValue_diagonalEnd_const] at h1
  linarith

/-- **The Hamiltonian with a quartic potential is essentially self-adjoint** on the finite
combinations of the product states, under the conditions
`LGT.ChargedScalar.IsSemibounded` for a bound from below: at a vertex with `λ_v > 0`, the on-site
energies need only be at least `ρ_v (m + n + 1) - C_v` with `ρ_v ≥ r_v`. The flux group, the finite
lattice without links from a vertex to itself, the magnetic couplings and, if `λ_v > 0` for every
`v`, the hopping amplitudes are arbitrary. -/
theorem isSelfAdjoint_closure_quarticHamiltonian (h : IsSemibounded Λ f W r t lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    IsSelfAdjoint (operatorOn (toL2 (configBasis Bool F V E))
      (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)).closure := by
  obtain ⟨A, hA⟩ := exists_lower_bound_quarticHamiltonian χ u hc Λ s plaq β h
  exact (hasGrowth_quarticHamiltonian χ u hc Λ s plaq β f W r t lam
    hloop).isSelfAdjoint_closure_of_semibounded (one_le_fockWeight u) (finite_fockWeight_le u) hA

end ChargedScalar

end LGT

end
