/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonLine
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Dressing operators with a link variable

Attach to a link an auxiliary static charge `ℂⁿ` in the representation of the link variable, and
couple it to the link by the link variable itself, `U = Σ_{ab} U_{ab} ⊗ |a⟩⟨b|`. This is the
coupling by which Zohar, Cirac and collaborators move the electric field of a link with an
auxiliary system: the *stator* of arXiv:1607.03656, and the unitary with which matter is
eliminated in arXiv:1805.05347. For an untruncated link `U` is invertible, and conjugation by it,

`X ↦ U (X ⊗ 1) U⁻¹`,

is a homomorphism from the observables to the matrices of observables (`LGT.dress`,
`LGT.dress_mul`) with two properties:

* it fixes every observable that commutes with the entries of the link variable, in particular all
  magnetic terms, all gauge–matter terms and the electric terms of the other links
  (`LGT.dress_of_commute`);
* it adds the charge to the electric field: `E_a ↦ E_a + τ_a`, where `τ_a` are the generators of
  the representation of the link variable (`LGT.dress_gen`). This is the composition of two angular
  momenta for `SU(2)`, and `E ↦ E + 1` for `U(1)`.

Hence the electric energy `C = Σ_c E_c²` changes by `2 Σ_c E_c τ_c + Σ_c τ_c²`, exactly and without
an error that depends on the magnetic coupling. For the auxiliary charge in the state `a` this is

`(U (C ⊗ 1) U⁻¹)_{aa} = C + 2 V + c`, `V = Σ_c (τ_c)_{aa} E_c`, `c = Σ_c (τ_c²)_{aa}`

(`LGT.dressAt_sum_mul_self`), and `X ↦ (U (X ⊗ 1) U⁻¹)_{aa} = Σ_k U_{ak} X U⁻¹_{ka}`
(`LGT.dressAt`) is a unital completely positive map in a `*`-representation. After `k` charges in
the state `a`

`C ↦ C + 2 k V + k c + k (k - 1) ν`, `ν = Σ_c (τ_c)_{aa}²`

(`LGT.iterate_apply_of_shift`, `LGT.dressAt_iterate_add_smul`). The gauge group is arbitrary: only
the relation `[E_c, U_{ab}] = -Σ_k (τ_c)_{ak} U_{kb}` (arXiv:1409.3085v2, `generators`, lines
123–129) and the invertibility of the link variable are used.

The first part mentions no gauge theory and moves to QICLean once its interface is settled.

## Main definitions

* `LGT.dress` — `X ↦ U (X ⊗ 1) U'`.
* `LGT.dressAt` — its diagonal entry, `X ↦ Σ_k U_{ak} X U'_{ka}`.

## Main results

* `LGT.dress_mul`, `LGT.dress_of_commute`, `LGT.dress_gen` — the three properties.
* `LGT.dressAt_iterate_add_smul` — **the Hamiltonian after `k` charges**.
* `LGT.GaugeSystem.dressAt_matterEmb`, `LGT.GaugeSystem.dressAt_linkEmb` — matter operators and
  operators of the other links are fixed by the dressing.
-/

open Matrix

namespace LGT

section Ring

variable {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Dressing with a link variable**: `X ↦ U (X ⊗ 1) U'`, a matrix of operators indexed by the
states of the auxiliary charge. -/
def dress (U Urev : Matrix n n A) (X : A) : Matrix n n A :=
  U * scalar n X * Urev

omit [DecidableEq n] in
theorem dress_apply [DecidableEq n] (U Urev : Matrix n n A) (X : A) (a b : n) :
    dress U Urev X a b = ∑ k, U a k * X * Urev k b := by
  simp [dress, Matrix.mul_apply, diagonal_apply]

theorem dress_add (U Urev : Matrix n n A) (X Y : A) :
    dress U Urev (X + Y) = dress U Urev X + dress U Urev Y := by
  simp only [dress, map_add, Matrix.mul_add, Matrix.add_mul]

theorem dress_zero (U Urev : Matrix n n A) : dress U Urev 0 = 0 := by simp [dress]

theorem dress_sum {ι : Type*} (U Urev : Matrix n n A) (s : Finset ι) (X : ι → A) :
    dress U Urev (∑ i ∈ s, X i) = ∑ i ∈ s, dress U Urev (X i) := by
  simp only [dress, map_sum, Finset.mul_sum, Finset.sum_mul]

variable {U Urev : Matrix n n A}

theorem dress_one (hU : U * Urev = 1) : dress U Urev 1 = 1 := by
  rw [dress, map_one, Matrix.mul_one, hU]

/-- **Dressing is multiplicative**, for an invertible link variable. -/
theorem dress_mul (hU' : Urev * U = 1) (X Y : A) :
    dress U Urev (X * Y) = dress U Urev X * dress U Urev Y := by
  simp only [dress, map_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Urev U, hU', Matrix.one_mul]

/-- **Dressing fixes what commutes with the link variable.** -/
theorem dress_of_commute (hU : U * Urev = 1) {X : A} (h : ∀ a b, Commute X (U a b)) :
    dress U Urev X = scalar n X := by
  have : U * scalar n X = scalar n X * U := by
    ext a b
    simp [Matrix.mul_apply, scalar_apply, diagonal_apply, (h a b).eq]
  rw [dress, this, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **Dressing adds the charge to the electric field**: if
`[E, U_{ab}] = -Σ_k τ_{ak} U_{kb}` then `U (E ⊗ 1) U⁻¹ = E + τ`. -/
theorem dress_gen (hU : U * Urev = 1) {E : A} {τ : Matrix n n 𝕜}
    (h : ∀ a b, E * U a b - U a b * E = -∑ k, τ a k • U k b) :
    dress U Urev E = scalar n E + τ.map (algebraMap 𝕜 A) := by
  have h1 : U * scalar n E = (scalar n E + τ.map (algebraMap 𝕜 A)) * U := by
    ext a b
    have := h a b
    rw [sub_eq_iff_eq_add] at this
    rw [Matrix.add_mul, Matrix.add_apply]
    simp only [Matrix.mul_apply, scalar_apply, diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_apply,
      ← Algebra.smul_def]
    rw [this]
    abel
  rw [dress, h1, Matrix.mul_assoc, hU, Matrix.mul_one]

/-! ### A definite state of the auxiliary charge -/

variable (𝕜 U Urev) in
/-- **Dressing with the auxiliary charge in the state `a`**: the diagonal entry
`X ↦ Σ_k U_{ak} X U'_{ka}` of `LGT.dress`, a linear map on the observables. -/
def dressAt (a : n) : A →ₗ[𝕜] A where
  toFun X := dress U Urev X a a
  map_add' X Y := by rw [dress_add, Matrix.add_apply]
  map_smul' z X := by simp [dress_apply, Finset.smul_sum]

theorem dressAt_apply (a : n) (X : A) : dressAt 𝕜 U Urev a X = ∑ k, U a k * X * Urev k a :=
  dress_apply _ _ _ _ _

theorem dressAt_one (hU : U * Urev = 1) (a : n) : dressAt 𝕜 U Urev a 1 = 1 := by
  change dress U Urev 1 a a = 1
  rw [dress_one hU, one_apply_eq]

theorem dressAt_of_commute (hU : U * Urev = 1) {X : A} (h : ∀ a b, Commute X (U a b)) (a : n) :
    dressAt 𝕜 U Urev a X = X := by
  change dress U Urev X a a = X
  rw [dress_of_commute hU h, scalar_apply, diagonal_apply_eq]

theorem dressAt_gen (hU : U * Urev = 1) {E : A} {τ : Matrix n n 𝕜}
    (h : ∀ a b, E * U a b - U a b * E = -∑ k, τ a k • U k b) (a : n) :
    dressAt 𝕜 U Urev a E = E + τ a a • 1 := by
  change dress U Urev E a a = _
  rw [dress_gen hU h, Matrix.add_apply, scalar_apply, diagonal_apply_eq, map_apply,
    Algebra.smul_def, mul_one]

/-- The square of a generator: `E² ↦ E² + 2 τ_{aa} E + (τ²)_{aa}`. -/
theorem dressAt_gen_mul_self (hU : U * Urev = 1) (hU' : Urev * U = 1) {E : A} {τ : Matrix n n 𝕜}
    (h : ∀ a b, E * U a b - U a b * E = -∑ k, τ a k • U k b) (a : n) :
    dressAt 𝕜 U Urev a (E * E) = E * E + (2 : 𝕜) • τ a a • E + (τ * τ) a a • 1 := by
  change dress U Urev (E * E) a a = _
  have h1 : τ.map (algebraMap 𝕜 A) * τ.map (algebraMap 𝕜 A) = (τ * τ).map (algebraMap 𝕜 A) :=
    (Matrix.map_mul ..).symm
  rw [dress_mul hU', dress_gen hU h, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1,
    ← map_mul]
  simp only [Matrix.add_apply, scalar_apply, diagonal_apply_eq, diagonal_mul, mul_diagonal,
    map_apply, ← Algebra.commutes, Algebra.smul_def, mul_one, map_ofNat]
  noncomm_ring

/-- **The electric energy after one charge**: `C ↦ C + 2 V + c` for `C = Σ_c E_c²`, with
`V = Σ_c (τ_c)_{aa} E_c` and `c = Σ_c (τ_c²)_{aa}`. -/
theorem dressAt_sum_mul_self (hU : U * Urev = 1) (hU' : Urev * U = 1) {ι : Type*} [Fintype ι]
    {E : ι → A} {τ : ι → Matrix n n 𝕜}
    (h : ∀ c a b, E c * U a b - U a b * E c = -∑ k, τ c a k • U k b) (a : n) :
    dressAt 𝕜 U Urev a (∑ c, E c * E c) =
      ∑ c, E c * E c + (2 : 𝕜) • ∑ c, τ c a a • E c + (∑ c, (τ c * τ c) a a) • 1 := by
  rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ dressAt_gen_mul_self hU hU' (h c) a

/-- The field `V = Σ_c (τ_c)_{aa} E_c` grows by `ν = Σ_c (τ_c)_{aa}²` with every charge. -/
theorem dressAt_sum_smul (hU : U * Urev = 1) {ι : Type*} [Fintype ι] {E : ι → A}
    {τ : ι → Matrix n n 𝕜}
    (h : ∀ c a b, E c * U a b - U a b * E c = -∑ k, τ c a k • U k b) (a : n) :
    dressAt 𝕜 U Urev a (∑ c, τ c a a • E c) =
      ∑ c, τ c a a • E c + (∑ c, τ c a a * τ c a a) • 1 := by
  rw [map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, dressAt_gen hU (h c), smul_add, smul_smul]

/-- Iterating a unital linear map with `C ↦ C + 2 V + c` and `V ↦ V + ν`:
`C ↦ C + 2 k V + k c + k (k - 1) ν` after `k` steps. -/
theorem iterate_apply_of_shift {T : A →ₗ[𝕜] A} {C V : A} {c ν : 𝕜} (h1 : T 1 = 1)
    (hV : T V = V + ν • 1) (hC : T C = C + (2 : 𝕜) • V + c • 1) (k : ℕ) :
    T^[k] C = C + (2 * k : 𝕜) • V + (k * c + k * (k - 1) * ν) • 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_add, map_smul, map_smul, h1, hV, hC]
    push_cast
    module

/-- **The Hamiltonian after `k` charges in the state `a`.** Let `H = H₀ + γ Σ_c E_c²` with `H₀`
commuting with the entries of the link variable. Then
`H ↦ H + 2 k γ V + γ (k c + k (k - 1) ν)`: every term of `H` other than the electric energy of the
link drops out. -/
theorem dressAt_iterate_add_smul (hU : U * Urev = 1) (hU' : Urev * U = 1) {ι : Type*} [Fintype ι]
    {E : ι → A} {τ : ι → Matrix n n 𝕜}
    (h : ∀ c a b, E c * U a b - U a b * E c = -∑ k, τ c a k • U k b) {H₀ : A}
    (h₀ : ∀ a b, Commute H₀ (U a b)) (γ : 𝕜) (a : n) (k : ℕ) :
    (dressAt 𝕜 U Urev a)^[k] (H₀ + γ • ∑ c, E c * E c) =
      H₀ + γ • ∑ c, E c * E c + (2 * k * γ) • ∑ c, τ c a a • E c +
        (γ * (k * ∑ c, (τ c * τ c) a a + k * (k - 1) * ∑ c, τ c a a * τ c a a)) • 1 := by
  have h2 := iterate_apply_of_shift (dressAt_one (𝕜 := 𝕜) hU a) (dressAt_sum_smul hU h a)
    (dressAt_sum_mul_self hU hU' h a) k
  have h3 : ∀ X, (dressAt 𝕜 U Urev a)^[k] X = ((dressAt 𝕜 U Urev a) ^ k) X := fun X ↦ by
    rw [Module.End.coe_pow]
  have h4 : (dressAt 𝕜 U Urev a)^[k] H₀ = H₀ :=
    Function.iterate_fixed (dressAt_of_commute hU h₀ a) k
  rw [h3, map_add, map_smul, ← h3, ← h3, h2, h4]
  module

end Ring

/-! ### The terms of a gauge theory -/

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- Matter operators are fixed by the dressing with a link variable. -/
theorem dressAt_matterEmb {e : E} (h : (S.link e).IsInvertible) (v : V) (b : AM v) (a : n) :
    dressAt 𝕜 (S.U e) (S.Urev e) a (S.matterEmb v b) = S.matterEmb v b :=
  dressAt_of_commute (S.U_mul_Urev e h) (fun _ _ ↦ (S.link_matter_commute e v _ b).symm) a

/-- Operators of the other links are fixed by the dressing with a link variable. -/
theorem dressAt_linkEmb {e e' : E} (h : (S.link e).IsInvertible) (he : e' ≠ e) (x : AL e')
    (a : n) : dressAt 𝕜 (S.U e) (S.Urev e) a (S.linkEmb e' x) = S.linkEmb e' x :=
  dressAt_of_commute (S.U_mul_Urev e h) (fun _ _ ↦ S.link_commute he x _) a

end GaugeSystem

end LGT
