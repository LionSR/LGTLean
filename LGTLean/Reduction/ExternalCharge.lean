/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionScreening
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# External charges and their screening by dynamical fermions

**External charges.** Let `R` be a representation of the group of gauge transformations on `ℂ^I`,
for instance `R(g) = D(g_x) ⊗ D(g_y)` for a charge in the representation `D` at each of the vertices
`x` and `y`. A state of a gauge theory together with external charges is a family `Φ_i`, `i ∈ I`, of
states of the gauge theory, the components of the state in a basis `e_i*` of the space of the
charges, the dual space of `ℂ^I`. Gauss' law for the whole, that `Σ_i Φ_i ⊗ e_i*` is invariant, says
that the family transforms with `R`,

`Θ(g) Φ_i = Σ_j R(g)_{ji} Φ_j`

(`LGT.GaugeSystem.IsCovariant`). We call this a state with the external charges `R`; the charges
themselves transform with the dual representation, which for `SU(2)` is equivalent. The Hamiltonian does not act on the charges, so that the energy is `Σ_i ⟨Φ_i, H Φ_i⟩` and the
norm squared `Σ_i ‖Φ_i‖²`. The least energy with external charges `R` is
`LGT.GaugeSystem.staticEnergy`; for the trivial representation on `ℂ` it is the least energy of the
gauge-invariant states.

**Screening.** The fermions `ψ†_{x,a}` transform with `D(g_x)`, the `ψ_{x,a}` with the dual
representation. If `Φ` is a state with the external charges `R`, then `ψ†_{x,a} Φ_i` is a state with
the external charges `R ⊗ D_x` and `ψ_{x,a} Φ_i` one with the charges `R ⊗ D_x*`. By
`LGTLean/Reduction/FermionScreening.lean` the energy of one of the two exceeds that of `Φ` by at
most `|m_x| + Σ_{e at x} |t_e|`:

`min (E(R ⊗ D_x), E(R ⊗ D_x*)) ≤ E(R) + |m_x| + Σ_{e at x} |t_e|`

(`LGT.GaugeSystem.min_staticEnergy_le`), for every gauge group, at every coupling. If `D` is
equivalent to its dual, as for `SU(2)`, both energies are equal
(`LGT.GaugeSystem.staticEnergy_kronecker_le`), so that any number of charges in the representation
`D`, at any vertices, costs an energy that does not depend on their distances
(`LGT.GaugeSystem.staticEnergy_pair_le` for two charges).

For external charges see arXiv:1503.02312v2, lines 1131–1157, and
`LGTLean/Gauge/StaticCharge.lean`, where they are matter sites; that dynamical matter screens them
is well known. The statements and constants are the library's own.

## Main definitions

* `LGT.GaugeSystem.IsCovariant` — the states with external charges.
* `LGT.GaugeSystem.staticEnergy` — the least energy with external charges.
* `LGT.GaugeSystem.pairCharge` — a charge in the representation `D` at each of two vertices.

## Main results

* `LGT.GaugeSystem.IsCovariant.jwCreation`, `LGT.GaugeSystem.IsCovariant.jwAnnihilation` — the
  charge of a fermion.
* `LGT.GaugeSystem.IsCovariant.wilsonLine` — the charges at the ends of a Wilson line.
* `LGT.GaugeSystem.staticEnergy_congr` — equivalent representations have the same energy.
* `LGT.GaugeSystem.min_staticEnergy_le` — **the screening of a charge for every gauge group**.
* `LGT.GaugeSystem.staticEnergy_kronecker_le`, `LGT.GaugeSystem.staticEnergy_pair_le` — the same for
  a representation that is equivalent to its dual.
-/

open Finset Matrix ManyBody
open scoped Kronecker

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {X M : Type*}
  [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) [Fintype V] [Fintype E]
  {I I' : Type*} [Fintype I] [Fintype I']

/-! ### States with external charges -/

/-- **The states with external charges** in the representation `R` of the group of gauge
transformations: the families `Φ_i` with `Θ(g) Φ_i = Σ_j R(g)_{ji} Φ_j`. -/
def IsCovariant (R : (V → G) → Matrix I I ℂ) (Φ : I → M) : Prop :=
  ∀ g i, (S.gauge g : Module.End ℂ M) (Φ i) = ∑ j, R g j i • Φ j

variable (b) in
/-- **The least energy with external charges** in the representation `R`: the infimum of
`Σ_i ⟨Φ_i, H Φ_i⟩` over the families with `Θ(g) Φ_i = Σ_j R(g)_{ji} Φ_j`, `Σ_i ‖Φ_i‖² = 1` and
coordinates in the set `T` of basis vectors. -/
def staticEnergy (H : Module.End ℂ M) (T : Set X) (R : (V → G) → Matrix I I ℂ) : ℝ :=
  sInf ((fun Φ : I → M ↦ ∑ i, (basisInner b (Φ i) (H (Φ i))).re) ''
    {Φ | S.IsCovariant R Φ ∧ (∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) ∧
      ∑ i, (basisInner b (Φ i) (Φ i)).re = 1})

variable {S} {R : (V → G) → Matrix I I ℂ} {R' : (V → G) → Matrix I' I' ℂ} {Φ : I → M}
  {H : Module.End ℂ M} {T : Set X} {e₀ : ℝ}

theorem IsCovariant.smul (h : S.IsCovariant R Φ) (z : ℂ) : S.IsCovariant R (z • Φ) := fun g i ↦ by
  rw [Pi.smul_apply, map_smul, h, smul_sum]
  exact sum_congr rfl fun j _ ↦ smul_comm _ _ _

omit [Fintype I] in
theorem basisInner_smul_smul (A : Module.End ℂ M) (z : ℂ) (Ψ : M) :
    (basisInner b (z • Ψ) (A (z • Ψ))).re = ‖z‖ ^ 2 * (basisInner b Ψ (A Ψ)).re := by
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul]

/-- The least energy with external charges is a lower bound of the energy. -/
theorem staticEnergy_mul_le (hb : IsEnergyBound b H e₀) (h : S.IsCovariant R Φ)
    (hT : ∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) :
    S.staticEnergy b H T R * ∑ i, (basisInner b (Φ i) (Φ i)).re ≤
      ∑ i, (basisInner b (Φ i) (H (Φ i))).re := by
  set N := ∑ i, (basisInner b (Φ i) (Φ i)).re with hN
  have hN0 : 0 ≤ N := sum_nonneg fun i _ ↦ re_basisInner_self_nonneg b (Φ i)
  rcases hN0.eq_or_lt with h0 | h0
  · have h1 : ∀ i, Φ i = 0 := fun i ↦ by
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ re_basisInner_self_nonneg b (Φ i)).1
        (hN ▸ h0.symm) i (mem_univ i)
      rw [← basisInner_self_eq_zero_iff b, ← ofReal_re_basisInner_self, h2, Complex.ofReal_zero]
    simp [← h0, h1]
  have hs : ‖((√N)⁻¹ : ℂ)‖ ^ 2 = N⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow,
      Real.sq_sqrt hN0]
  have h1 : ∀ A : Module.End ℂ M, ∑ i, (basisInner b ((((√N)⁻¹ : ℂ) • Φ) i)
      (A ((((√N)⁻¹ : ℂ) • Φ) i))).re = N⁻¹ * ∑ i, (basisInner b (Φ i) (A (Φ i))).re := fun A ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, basisInner_smul_smul, hs]
  have h2 : S.staticEnergy b H T R ≤ N⁻¹ * ∑ i, (basisInner b (Φ i) (H (Φ i))).re := by
    refine csInf_le ⟨e₀, ?_⟩ ⟨((√N)⁻¹ : ℂ) • Φ, ⟨h.smul _, fun i x hx ↦ hT i x fun h3 ↦ hx ?_, ?_⟩,
      h1 H⟩
    · rintro _ ⟨Φ', ⟨-, -, h3⟩, rfl⟩
      have h4 := sum_le_sum fun i (_ : i ∈ univ) ↦ hb (Φ' i)
      rwa [← mul_sum, h3, mul_one] at h4
    · rw [Pi.smul_apply, map_smul, Finsupp.smul_apply, h3, smul_zero]
    · have h3 := h1 1
      simp only [Module.End.one_apply] at h3
      rw [h3, inv_mul_cancel₀ h0.ne']
  calc S.staticEnergy b H T R * N ≤ N⁻¹ * (∑ i, (basisInner b (Φ i) (H (Φ i))).re) * N :=
        mul_le_mul_of_nonneg_right h2 hN0
    _ = _ := by rw [mul_comm N⁻¹, inv_mul_cancel_right₀ h0.ne']

variable (S b R T) in
/-- There is a state with the external charges `R` that is not zero. -/
def HasStates : Prop :=
  ∃ Φ : I → M, S.IsCovariant R Φ ∧ (∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) ∧ Φ ≠ 0

omit [Fintype V] [Fintype E] in
theorem sum_re_basisInner_pos (h : Φ ≠ 0) : 0 < ∑ i, (basisInner b (Φ i) (Φ i)).re := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ ↦ re_basisInner_self_nonneg b (Φ i)) fun h0 ↦ h ?_
  funext i
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ re_basisInner_self_nonneg b (Φ i)).1 h0.symm i
    (mem_univ i)
  rw [Pi.zero_apply, ← basisInner_self_eq_zero_iff b, ← ofReal_re_basisInner_self, h2,
    Complex.ofReal_zero]

/-- A lower bound of the energies of the states with external charges is a lower bound of the least
energy. -/
theorem le_staticEnergy (hR : S.HasStates b R T) {e : ℝ}
    (h : ∀ Φ : I → M, S.IsCovariant R Φ → (∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) →
      e * ∑ i, (basisInner b (Φ i) (Φ i)).re ≤ ∑ i, (basisInner b (Φ i) (H (Φ i))).re) :
    e ≤ S.staticEnergy b H T R := by
  obtain ⟨Φ, h1, h2, h3⟩ := hR
  have h0 := sum_re_basisInner_pos (b := b) h3
  set N := ∑ i, (basisInner b (Φ i) (Φ i)).re with hN
  have hs : ‖((√N)⁻¹ : ℂ)‖ ^ 2 = N⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow,
      Real.sq_sqrt h0.le]
  refine le_csInf ⟨_, ((√N)⁻¹ : ℂ) • Φ, ⟨h1.smul _, fun i x hx ↦ h2 i x fun h3 ↦ hx ?_, ?_⟩, rfl⟩ ?_
  · rw [Pi.smul_apply, map_smul, Finsupp.smul_apply, h3, smul_zero]
  · have h4 : ∀ i, (basisInner b ((((√N)⁻¹ : ℂ) • Φ) i) ((((√N)⁻¹ : ℂ) • Φ) i)).re =
        N⁻¹ * (basisInner b (Φ i) (Φ i)).re := fun i ↦ by
      have h5 := basisInner_smul_smul (b := b) 1 ((√N)⁻¹ : ℂ) (Φ i)
      rwa [Module.End.one_apply, Module.End.one_apply, hs] at h5
    rw [sum_congr rfl fun i _ ↦ h4 i, ← mul_sum, inv_mul_cancel₀ h0.ne']
  · rintro _ ⟨Φ', ⟨h4, h5, h6⟩, rfl⟩
    have h7 := h Φ' h4 h5
    rwa [h6, mul_one] at h7

/-! ### Equivalent representations -/

/-- A matrix that intertwines two representations maps the states with the one kind of external
charges to those with the other. -/
theorem IsCovariant.intertwine (h : S.IsCovariant R Φ) {C : Matrix I I' ℂ}
    (hC : ∀ g, R g * C = C * R' g) : S.IsCovariant R' fun i' ↦ ∑ i, C i i' • Φ i := fun g i' ↦ by
  have h1 : ∀ j, ∑ i, C i i' * R g j i = ∑ k, R' g k i' * C j k := fun j ↦ by
    have h2 := congrFun (congrFun (hC g) j) i'
    rw [mul_apply, mul_apply] at h2
    simpa only [mul_comm] using h2
  simp only [map_sum, map_smul, h g, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, h1]
  simp only [sum_smul]
  exact sum_comm

omit [Fintype V] [Fintype E] in
/-- A unitary matrix does not change the energy of a family. -/
theorem sum_basisInner_intertwine [DecidableEq I] (A : Module.End ℂ M) {C : Matrix I I' ℂ}
    (hC : C * Cᴴ = 1) (Φ : I → M) :
    ∑ i', basisInner b (∑ i, C i i' • Φ i) (A (∑ i, C i i' • Φ i)) =
      ∑ i, basisInner b (Φ i) (A (Φ i)) := by
  have h1 : ∀ i j, ∑ i', star (C i i') * C j i' = if i = j then 1 else 0 := fun i j ↦ by
    have h2 := congrFun (congrFun hC j) i
    rw [mul_apply, one_apply] at h2
    simp only [conjTranspose_apply, mul_comm (C j _)] at h2
    rw [h2]
    simp only [eq_comm]
  have h2 : ∀ i', basisInner b (∑ i, C i i' • Φ i) (A (∑ i, C i i' • Φ i)) =
      ∑ i, ∑ j, star (C i i') * C j i' * basisInner b (Φ i) (A (Φ j)) := fun i' ↦ by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rw [starRingEnd_apply]
      ring
  simp only [h2]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [← sum_mul, h1, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

private theorem energies_subset [DecidableEq I] {C : Matrix I I' ℂ} (hC : C * Cᴴ = 1)
    (hR : ∀ g, R g * C = C * R' g) :
    (fun Φ : I → M ↦ ∑ i, (basisInner b (Φ i) (H (Φ i))).re) ''
        {Φ | S.IsCovariant R Φ ∧ (∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) ∧
          ∑ i, (basisInner b (Φ i) (Φ i)).re = 1} ⊆
      (fun Φ : I' → M ↦ ∑ i, (basisInner b (Φ i) (H (Φ i))).re) ''
        {Φ | S.IsCovariant R' Φ ∧ (∀ i x, b.repr (Φ i) x ≠ 0 → x ∈ T) ∧
          ∑ i, (basisInner b (Φ i) (Φ i)).re = 1} := by
  rintro _ ⟨Φ, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨_, ⟨h1.intertwine hR, fun i' x hx ↦ by_contra fun h4 ↦ hx ?_, ?_⟩, ?_⟩
  · rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, not_imp_comm.1 (h2 i x) h4, smul_zero]
  · have h4 := congrArg Complex.re (sum_basisInner_intertwine (b := b) 1 hC Φ)
    simp only [Module.End.one_apply, Complex.re_sum] at h4
    rw [h4, h3]
  · have h4 := congrArg Complex.re (sum_basisInner_intertwine (b := b) H hC Φ)
    simp only [Complex.re_sum] at h4
    exact h4

/-- Equivalent representations have the same states. -/
theorem HasStates.intertwine [DecidableEq I] (h : S.HasStates b R T) {C : Matrix I I' ℂ}
    (hC : C * Cᴴ = 1) (hR : ∀ g, R g * C = C * R' g) : S.HasStates b R' T := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  refine ⟨_, h1.intertwine hR, fun p s hs ↦ by_contra fun h4 ↦ hs ?_, fun h4 ↦ ?_⟩
  · rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, not_imp_comm.1 (h2 i s) h4, smul_zero]
  · have h5 := congrArg Complex.re (sum_basisInner_intertwine (b := b) 1 hC Φ)
    simp only [Module.End.one_apply, Complex.re_sum] at h5
    have h6 := sum_re_basisInner_pos (b := b) h3
    rw [← h5, sum_eq_zero fun i _ ↦ by rw [congrFun h4 i]; simp] at h6
    exact lt_irrefl _ h6

/-- **Equivalent representations have the same least energy**: `R(g) C = C R'(g)` with a unitary
matrix `C`. -/
theorem staticEnergy_congr [DecidableEq I] [DecidableEq I'] {C : Matrix I I' ℂ} (hC : C * Cᴴ = 1)
    (hC' : Cᴴ * C = 1) (hR : ∀ g, R g * C = C * R' g) :
    S.staticEnergy b H T R = S.staticEnergy b H T R' := by
  refine congrArg sInf (Set.Subset.antisymm (energies_subset hC hR)
    (energies_subset (C := Cᴴ) (by rwa [conjTranspose_conjTranspose]) fun g ↦ ?_))
  calc R' g * Cᴴ = Cᴴ * C * R' g * Cᴴ := by rw [hC', Matrix.one_mul]
    _ = Cᴴ * (R g * C) * Cᴴ := by rw [hR, Matrix.mul_assoc Cᴴ C]
    _ = Cᴴ * R g := by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ C, hC, Matrix.mul_one]

omit [Fintype V] [Fintype E] in
private theorem submatrix_one_mul [DecidableEq I] [DecidableEq I'] (σ : I' ≃ I) :
    (1 : Matrix I I ℂ).submatrix id σ * ((1 : Matrix I I ℂ).submatrix id σ)ᴴ = 1 ∧
      ((1 : Matrix I I ℂ).submatrix id σ)ᴴ * (1 : Matrix I I ℂ).submatrix id σ = 1 := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  exact ⟨by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      submatrix_one_equiv]⟩

private theorem mul_submatrix_one [DecidableEq I] (σ : I' ≃ I) (A : Matrix I I ℂ) :
    A * (1 : Matrix I I ℂ).submatrix id σ =
      (1 : Matrix I I ℂ).submatrix id σ * A.submatrix σ σ := by
  ext i j
  have h := σ.sum_comp fun k ↦ (1 : Matrix I I ℂ) i k * A k (σ j)
  rw [← mul_apply, Matrix.one_mul] at h
  rw [mul_apply, mul_apply]
  refine Eq.trans ?_ h.symm
  simp [one_apply]

/-- The names of the components do not matter. -/
theorem staticEnergy_submatrix [DecidableEq I] [DecidableEq I'] (σ : I' ≃ I) :
    S.staticEnergy b H T (fun g ↦ (R g).submatrix σ σ) = S.staticEnergy b H T R :=
  (staticEnergy_congr (submatrix_one_mul σ).1 (submatrix_one_mul σ).2 fun g ↦
    mul_submatrix_one σ (R g)).symm

theorem HasStates.submatrix [DecidableEq I] [DecidableEq I'] (h : S.HasStates b R T)
    (σ : I' ≃ I) : S.HasStates b (fun g ↦ (R g).submatrix σ σ) T :=
  h.intertwine (submatrix_one_mul σ).1 fun g ↦ mul_submatrix_one σ (R g)

variable (D) in
/-- **Two external charges** in the representation `D`, one at each of the vertices `x` and `y`. -/
def pairCharge (x y : V) (g : V → G) : Matrix (n × n) (n × n) ℂ := D (g x) ⊗ₖ D (g y)

/-- **The charges at the ends of a Wilson line**: applied to a gauge-invariant state, the Wilson
line of a path from `x` to `y` gives a state with a charge in the dual representation `D*` at `x`
and one in the representation `D` at `y`. -/
theorem IsCovariant.wilsonLine {Ω : M}
    (hΩ : ∀ g, (S.gauge g : Module.End ℂ M) Ω = Ω) {x y : V} (p : Λ.Path x y) :
    S.IsCovariant (fun g ↦ (D (g x)⁻¹)ᵀ ⊗ₖ D (g y))
      fun q : n × n ↦ S.wilsonLine p q.1 q.2 Ω := by
  rintro g ⟨a, a'⟩
  have h1 := congrFun (congrFun (S.conj_gauge_wilsonLine g p) a) a'
  rw [AlgEquiv.mapMatrix_apply, map_apply, conjAlgEquiv_apply] at h1
  have h2 : (S.gauge g : Module.End ℂ M) (S.wilsonLine p a a' Ω) =
      ((S.gauge g : Module.End ℂ M) * S.wilsonLine p a a' *
        ((S.gauge g)⁻¹ : (Module.End ℂ M)ˣ)) Ω := by
    have h3 : (((S.gauge g)⁻¹ : (Module.End ℂ M)ˣ) : Module.End ℂ M) Ω = Ω := by
      conv_lhs => rw [← hΩ g]
      rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    rw [Module.End.mul_apply, h3, Module.End.mul_apply]
  dsimp only
  rw [h2, h1, mul_apply, LinearMap.sum_apply, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun c' _ ↦ ?_
  rw [mul_apply, sum_mul, LinearMap.sum_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [liftMatrix_apply, liftMatrix_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, smul_smul,
    kroneckerMap_apply, transpose_apply]

/-- The Wilson line of a path creates two charges at its ends from a gauge-invariant state, if the
link variables are invertible. -/
theorem hasStates_wilsonLine [Nonempty n] (hinv : ∀ e, (S.link e).IsInvertible) {Ω : M}
    (hΩ0 : Ω ≠ 0) (hΩ : ∀ g, (S.gauge g : Module.End ℂ M) Ω = Ω) {x y : V} (p : Λ.Path x y)
    (hT : ∀ i j s, b.repr (S.wilsonLine p i j Ω) s ≠ 0 → s ∈ T) :
    S.HasStates b (fun g ↦ (D (g x)⁻¹)ᵀ ⊗ₖ D (g y)) T := by
  refine ⟨_, IsCovariant.wilsonLine hΩ p, fun q s hs ↦ hT _ _ s hs, fun h ↦ hΩ0 ?_⟩
  obtain ⟨a⟩ := ‹Nonempty n›
  have h1 := congrFun (congrFun (S.wilsonLine_reverse_mul hinv p) a) a
  rw [mul_apply, one_apply_eq] at h1
  rw [← Module.End.one_apply (R := ℂ) Ω, ← h1, LinearMap.sum_apply]
  exact sum_eq_zero fun c _ ↦ by
    rw [Module.End.mul_apply, show S.wilsonLine p c a Ω = 0 from congrFun h (c, a), map_zero]

/-! ### The charge of a fermion -/

section Fermions

variable [LinearOrder V] {τ : ∀ v, AM v} (hinvt : ∀ v, τ v ∈ (S.matter v).invariants)

include hinvt

/-- **The charge of `ψ†_x`**: a state with the external charges `R` is mapped to one with the
charges `R ⊗ D_x`. -/
theorem IsCovariant.jwCreation (h : S.IsCovariant R Φ) (x : V) :
    S.IsCovariant (fun g ↦ R g ⊗ₖ D (g x)) fun p : I × n ↦ S.jwCreation τ x p.2 (Φ p.1) := by
  rintro g ⟨i, a⟩
  have h1 := congrFun (S.conj_gauge_jwCreation hinvt g x) a
  have h2 : (S.gauge g : Module.End ℂ M) * S.jwCreation τ x a =
      (∑ c, D (g x) c a • S.jwCreation τ x c) * (S.gauge g : Module.End ℂ M) := by
    rw [Function.comp_apply, conjAlgEquiv_apply] at h1
    rw [← Units.mul_inv_eq_iff_eq_mul, h1, vecMul, dotProduct]
    exact sum_congr rfl fun c _ ↦ by rw [liftMatrix_apply, ← Algebra.commutes, Algebra.smul_def]
  dsimp only
  rw [← Module.End.mul_apply, h2, Module.End.mul_apply, h g i, LinearMap.sum_apply,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [LinearMap.smul_apply, map_sum, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_smul, kroneckerMap_apply, mul_comm]

/-- **The charge of `ψ_x`**: a state with the external charges `R` is mapped to one with the charges
`R ⊗ D_x*`, `D*(h) = D(h⁻¹)ᵀ` the dual representation. -/
theorem IsCovariant.jwAnnihilation (h : S.IsCovariant R Φ) (x : V) :
    S.IsCovariant (fun g ↦ R g ⊗ₖ (D (g x)⁻¹)ᵀ)
      fun p : I × n ↦ S.jwAnnihilation τ x p.2 (Φ p.1) := by
  rintro g ⟨i, a⟩
  have h1 := congrFun (S.conj_gauge_jwAnnihilation hinvt g x) a
  have h2 : (S.gauge g : Module.End ℂ M) * S.jwAnnihilation τ x a =
      (∑ c, D (g x)⁻¹ a c • S.jwAnnihilation τ x c) * (S.gauge g : Module.End ℂ M) := by
    rw [Function.comp_apply, conjAlgEquiv_apply] at h1
    rw [← Units.mul_inv_eq_iff_eq_mul, h1, mulVec, dotProduct]
    exact sum_congr rfl fun c _ ↦ by rw [liftMatrix_apply, Algebra.smul_def]
  dsimp only
  rw [← Module.End.mul_apply, h2, Module.End.mul_apply, h g i, LinearMap.sum_apply,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [LinearMap.smul_apply, map_sum, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_smul, kroneckerMap_apply, transpose_apply, mul_comm]

/-! ### Screening -/

variable [Nonempty n] (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
  (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
  (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))

include hJ hc hτ hψ

/-- One of the two states with a fermion more or less at `x` is not zero. -/
theorem HasStates.or_kronecker {x : V}
    (hcre : ∀ a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
      ∀ s, b.repr (S.jwCreation τ x a Ψ) s ≠ 0 → s ∈ T)
    (hann : ∀ a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
      ∀ s, b.repr (S.jwAnnihilation τ x a Ψ) s ≠ 0 → s ∈ T) (h : S.HasStates b R T) :
    S.HasStates b (fun g ↦ R g ⊗ₖ D (g x)) T ∨
      S.HasStates b (fun g ↦ R g ⊗ₖ (D (g x)⁻¹)ᵀ) T := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  by_contra h4
  rw [not_or] at h4
  have h5 : (fun p : I × n ↦ S.jwCreation τ x p.2 (Φ p.1)) = 0 := by_contra fun h5 ↦
    h4.1 ⟨_, h1.jwCreation hinvt x, fun p ↦ hcre p.2 _ (h2 p.1), h5⟩
  have h6 : (fun p : I × n ↦ S.jwAnnihilation τ x p.2 (Φ p.1)) = 0 := by_contra fun h5 ↦
    h4.2 ⟨_, h1.jwAnnihilation hinvt x, fun p ↦ hann p.2 _ (h2 p.1), h5⟩
  refine h3 (funext fun i ↦ ?_)
  have h7 := S.sum_norm_sq_eq hJ hc hτ hψ x (Φ i)
  rw [sum_eq_zero fun a _ ↦ by
    rw [show S.jwCreation τ x a (Φ i) = 0 from congrFun h5 (i, a),
      show S.jwAnnihilation τ x a (Φ i) = 0 from congrFun h6 (i, a)]; simp, eq_comm,
    mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h7
  rw [Pi.zero_apply, ← basisInner_self_eq_zero_iff b, ← ofReal_re_basisInner_self, h7,
    Complex.ofReal_zero]

variable (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  (hinv : ∀ e, (S.link e).IsInvertible) (hS : S.LinkEntriesCommute)
  {H₀ : Module.End ℂ M} {m : V → ℝ} {t : E → ℂ} {x : V}
  (h1 : ∀ x a, Commute H₀ (S.jwAnnihilation τ x a)) (h2 : ∀ x a, Commute H₀ (S.jwCreation τ x a))
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hb : IsEnergyBound b (S.fermionHamiltonian τ H₀ m t) e₀)
  (hcre : ∀ x a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
    ∀ s, b.repr (S.jwCreation τ x a Ψ) s ≠ 0 → s ∈ T)
  (hann : ∀ x a Ψ, (∀ s, b.repr Ψ s ≠ 0 → s ∈ T) →
    ∀ s, b.repr (S.jwAnnihilation τ x a Ψ) s ≠ 0 → s ∈ T)

include hadj hinv hS h1 h2 hloop hb hcre hann

/-- **The screening of an external charge by dynamical fermions**, for every gauge group and at
every coupling: one further charge at the vertex `x`, either in the representation `D` of the
fermions or in its dual, costs at most the energy `|m_x| + Σ_{e at x} |t_e|`. -/
theorem min_staticEnergy_le (hR : S.HasStates b R T) :
    min (S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T fun g ↦ R g ⊗ₖ D (g x))
        (S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T fun g ↦ R g ⊗ₖ (D (g x)⁻¹)ᵀ) ≤
      S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T R +
        screeningCost Λ m t x := by
  set H := S.fermionHamiltonian τ H₀ m t
  set A := S.staticEnergy b H T fun g ↦ R g ⊗ₖ D (g x)
  set B := S.staticEnergy b H T fun g ↦ R g ⊗ₖ (D (g x)⁻¹)ᵀ
  rw [← sub_le_iff_le_add]
  refine le_staticEnergy hR fun Φ h3 h4 ↦ ?_
  have h5 := staticEnergy_mul_le hb (h3.jwCreation hinvt x) fun p ↦ hcre x p.2 _ (h4 p.1)
  have h6 := staticEnergy_mul_le hb (h3.jwAnnihilation hinvt x) fun p ↦ hann x p.2 _ (h4 p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h5 h6
  have h7 : ∑ i, (∑ a, (basisInner b (S.jwCreation τ x a (Φ i)) (S.jwCreation τ x a (Φ i))).re +
      ∑ a, (basisInner b (S.jwAnnihilation τ x a (Φ i)) (S.jwAnnihilation τ x a (Φ i))).re) =
        Fintype.card n * ∑ i, (basisInner b (Φ i) (Φ i)).re := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [← sum_add_distrib, S.sum_norm_sq_eq hJ hc hτ hψ x (Φ i)]
  have h8 := sum_le_sum fun i (_ : i ∈ univ) ↦ S.sum_energy_le hJ hc hτ hψ hadj hinv hS m t (h1 x)
    (h2 x) (fun e he h ↦ hloop e (he.trans h.symm)) (Φ i)
  simp only [sum_add_distrib, mul_add, ← mul_sum] at h7 h8
  have h9 : ∀ {Θ : I → n → M}, 0 ≤ ∑ i, ∑ a, (basisInner b (Θ i a) (Θ i a)).re := fun {Θ} ↦
    sum_nonneg fun i _ ↦ sum_nonneg fun a _ ↦ re_basisInner_self_nonneg b _
  have h10 := mul_le_mul_of_nonneg_right (min_le_left A B)
    (h9 (Θ := fun i a ↦ S.jwCreation τ x a (Φ i)))
  have h11 := mul_le_mul_of_nonneg_right (min_le_right A B)
    (h9 (Θ := fun i a ↦ S.jwAnnihilation τ x a (Φ i)))
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hn
  have h12 : min A B * (Fintype.card n * ∑ i, (basisInner b (Φ i) (Φ i)).re) ≤
      Fintype.card n * ∑ i, (basisInner b (Φ i) (H (Φ i))).re +
        Fintype.card n * (screeningCost Λ m t x * ∑ i, (basisInner b (Φ i) (Φ i)).re) := by
    rw [← h7, mul_add]
    refine (add_le_add (h10.trans h5) (h11.trans h6)).trans h8
  linarith

/-- **External charges in a representation that is equivalent to its dual are screened** by the
fermions, at every coupling: one further charge at `x` costs at most the energy
`|m_x| + Σ_{e at x} |t_e|`. -/
theorem staticEnergy_kronecker_le [DecidableEq I] {C : Matrix n n ℂ} (hC : C * Cᴴ = 1)
    (hC' : Cᴴ * C = 1) (hD : ∀ g, (D g⁻¹)ᵀ * C = C * D g) (hR : S.HasStates b R T) :
    S.HasStates b (fun g ↦ R g ⊗ₖ D (g x)) T ∧
      S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T (fun g ↦ R g ⊗ₖ D (g x)) ≤
        S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T R +
          screeningCost Λ m t x := by
  have h3 : ((1 : Matrix I I ℂ) ⊗ₖ C) * ((1 : Matrix I I ℂ) ⊗ₖ C)ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hC, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
  have h4 : ((1 : Matrix I I ℂ) ⊗ₖ C)ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ C) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hC', conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
  have h5 : ∀ g : V → G, (R g ⊗ₖ (D (g x)⁻¹)ᵀ) * ((1 : Matrix I I ℂ) ⊗ₖ C) =
      ((1 : Matrix I I ℂ) ⊗ₖ C) * (R g ⊗ₖ D (g x)) := fun g ↦ by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hD, Matrix.mul_one, Matrix.one_mul]
  constructor
  · exact (hR.or_kronecker hinvt hJ hc hτ hψ (hcre x) (hann x)).elim id fun h ↦ h.intertwine h3 h5
  · have h6 := min_staticEnergy_le (x := x) hinvt hJ hc hτ hψ hadj hinv hS h1 h2 hloop hb hcre hann
      hR
    rwa [staticEnergy_congr h3 h4 h5, min_self] at h6

/-- **Two external charges in a representation that is equivalent to its dual are screened** by the
fermions: at every coupling and at every distance of `x` and `y` they cost at most the energy
`|m_x| + Σ_{e at x} |t_e| + |m_y| + Σ_{e at y} |t_e|` above the least energy of the gauge-invariant
states. -/
theorem staticEnergy_pair_le {C : Matrix n n ℂ} (hC : C * Cᴴ = 1) (hC' : Cᴴ * C = 1)
    (hD : ∀ g, (D g⁻¹)ᵀ * C = C * D g)
    (hR : S.HasStates b (fun _ ↦ (1 : Matrix Unit Unit ℂ)) T) (x y : V) :
    S.HasStates b (pairCharge D x y) T ∧
      S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T (pairCharge D x y) ≤
        S.staticEnergy b (S.fermionHamiltonian τ H₀ m t) T (fun _ ↦ (1 : Matrix Unit Unit ℂ)) +
          (screeningCost Λ m t x + screeningCost Λ m t y) := by
  obtain ⟨h3, h4⟩ := staticEnergy_kronecker_le (x := x) hinvt hJ hc hτ hψ hadj hinv hS h1 h2 hloop
    hb hcre hann hC hC' hD hR
  obtain ⟨h5, h6⟩ := staticEnergy_kronecker_le (x := y) hinvt hJ hc hτ hψ hadj hinv hS h1 h2 hloop
    hb hcre hann hC hC' hD h3
  have h7 : (fun g : V → G ↦ ((1 : Matrix Unit Unit ℂ) ⊗ₖ D (g x)) ⊗ₖ D (g y)) = fun g ↦
      (pairCharge D x y g).submatrix ((Equiv.punitProd n).prodCongr (Equiv.refl n))
        ((Equiv.punitProd n).prodCongr (Equiv.refl n)) := by
    funext g
    ext ⟨⟨_, i⟩, j⟩ ⟨⟨_, i'⟩, j'⟩
    simp [pairCharge]
  rw [h7] at h5 h6
  rw [staticEnergy_submatrix] at h6
  constructor
  · have h8 := h5.submatrix ((Equiv.punitProd n).prodCongr (Equiv.refl n)).symm
    simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h8
  · linarith

end Fermions

end GaugeSystem

end LGT
