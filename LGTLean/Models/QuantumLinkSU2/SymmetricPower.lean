/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.NoLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The symmetric powers of the spinor representation

The spinor representation `{4}` of the `SO(5)` link algebra has the two spins one half of the ends
of the link as its states: `L_a` acts on the first, `R_a` on the second, and the link operators
exchange them (`LGT.QuantumLinkSU2.spinorL`, …). Its symmetric powers, `N` bosonic rishons on a
link, are representations of the link algebra for every `N` (`LGT.QuantumLinkSU2.rishonRep`), with
`j_L + j_R = N/2`: the spinor representation for `N = 1`, the adjoint representation `{10}` for
`N = 2`, and representations of growing dimension `(N+1)(N+2)(N+3)/6`.

For `N ≥ 1` no state of the link is without flux (`LGT.QuantumLinkSU2.hasFlux_rishonRep`), so the
Kogut–Susskind limit fails for this family
(`LGT.QuantumLinkSU2.not_forall_tendsto_groundEnergy_rishonRep`). On one plaquette there are
gauge-invariant states: `LGTLean/Models/QuantumLinkSU2/RishonPlaquette.lean`.
-/

open scoped InnerProductSpace
open Filter Topology

noncomputable section

namespace LGT.QuantumLinkSU2

/-! ### Operators of different links -/

section LinkOp

variable {E : Type*} [DecidableEq E] {ι : E → Type*}

theorem piSplitAt_symm_eq (e : E) (q : ∀ e, ι e) (j : ι e) :
    (Equiv.piSplitAt e ι).symm (j, (Equiv.piSplitAt e ι q).2) = Function.update q e j := by
  funext f
  rcases eq_or_ne f e with rfl | h
  · simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, h]

variable [∀ e, Fintype (ι e)]

/-- The operator of a matrix on the link `e`. -/
theorem linkOp_toEuclideanLin_apply [∀ e, DecidableEq (ι e)] (e : E)
    (A : Matrix (ι e) (ι e) ℂ) (ψ : LatticeSpace ι) (q : ∀ e, ι e) :
    linkOp e (Matrix.toEuclideanLin A) ψ q = ∑ j, A (q e) j * ψ (Function.update q e j) := by
  change Matrix.toEuclideanLin A _ (q e) = _
  rw [Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← piSplitAt_symm_eq]; rfl

end LinkOp

/-! ### Powers of a matrix representation -/

section Power

variable {N : ℕ}

/-- The states of `N` distinguishable particles with four states each. -/
abbrev TensorSpace (N : ℕ) : Type := LatticeSpace fun _ : Fin N ↦ Fin 4

private theorem sum_linkOp_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (ψ : TensorSpace N)
    (q : Fin N → Fin 4) : (∑ k, linkOp k (Matrix.toEuclideanLin A) : Module.End ℂ (TensorSpace N))
      ψ q = ∑ k, ∑ j, A (q k) j * ψ (Function.update q k j) := by
  simp [LinearMap.sum_apply, linkOp_toEuclideanLin_apply]

/-- The sum over the particles of the one-particle operator `A`. -/
def power (N : ℕ) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Module.End ℂ (TensorSpace N) where
  toFun A := ∑ k, linkOp k (Matrix.toEuclideanLin A)
  map_add' A B := by
    refine LinearMap.ext fun ψ ↦ ?_
    ext q
    rw [LinearMap.add_apply, PiLp.add_apply]
    simp only [sum_linkOp_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    refine LinearMap.ext fun ψ ↦ ?_
    ext q
    rw [LinearMap.smul_apply, PiLp.smul_apply]
    simp only [sum_linkOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
      RingHom.id_apply]

theorem power_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (ψ : TensorSpace N) (q : Fin N → Fin 4) :
    power N A ψ q = ∑ k, ∑ j, A (q k) j * ψ (Function.update q k j) :=
  sum_linkOp_apply A ψ q

/-- The part of a product of two sums that is symmetric in the two operators. -/
private def cross (A B : Matrix (Fin 4) (Fin 4) ℂ) (ψ : TensorSpace N) (q : Fin N → Fin 4) : ℂ :=
  ∑ k, ∑ l, if k = l then 0 else
    ∑ i, ∑ j, A (q k) i * B (q l) j * ψ (Function.update (Function.update q k i) l j)

private theorem cross_comm (A B : Matrix (Fin 4) (Fin 4) ℂ) (ψ : TensorSpace N)
    (q : Fin N → Fin 4) : cross A B ψ q = cross B A ψ q := by
  rw [cross, Finset.sum_comm, cross]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne k l with rfl | h
  · simp
  · rw [ite_eq_right h, ite_eq_right h.symm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.update_comm h.symm, mul_comm (A _ _)]

private theorem power_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℂ) (ψ : TensorSpace N)
    (q : Fin N → Fin 4) : (power N A * power N B) ψ q = power N (A * B) ψ q + cross A B ψ q := by
  rw [mul_apply_eq_comp, power_apply, power_apply, cross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : ∀ i, power N B ψ (Function.update q k i) =
      (∑ j, B i j * ψ (Function.update q k j)) + ∑ l, if k = l then 0 else
        ∑ j, B (q l) j * ψ (Function.update (Function.update q k i) l j) := fun i ↦ by
    rw [power_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp
    · rw [← Finset.sum_erase (a := k) Finset.univ (by simp)]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ k := (Finset.mem_erase.1 hl).1
      rw [ite_eq_right hl'.symm]
      simp [Function.update_of_ne hl']
  simp only [h, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hkl
    · simp
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

/-- **The sum over the particles respects commutators.** -/
theorem power_commutator (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    power N A * power N B - power N B * power N A = power N (A * B - B * A) := by
  refine LinearMap.ext fun ψ ↦ ?_
  ext q
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    power_mul_apply, power_mul_apply, cross_comm A B]
  ring

theorem power_isSymmetric {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian) :
    (power N A).IsSymmetric := fun φ ψ ↦ by
  change ⟪(∑ k, linkOp k (Matrix.toEuclideanLin A)) φ, ψ⟫_ℂ =
    ⟪φ, (∑ k, linkOp k (Matrix.toEuclideanLin A)) ψ⟫_ℂ
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_eq_sum_slice k, inner_eq_sum_slice k]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [slice_linkOp, slice_linkOp]
  exact Matrix.isSymmetric_toEuclideanLin_iff.2 hA _ _

variable (N) in
/-- The symmetric states of the `N` particles. -/
def symmetricStates : Submodule ℂ (TensorSpace N) where
  carrier := {ψ | ∀ (σ : Equiv.Perm (Fin N)) (q : Fin N → Fin 4), ψ (q ∘ σ) = ψ q}
  add_mem' h1 h2 σ q := by simp [h1 σ q, h2 σ q]
  zero_mem' _ _ := rfl
  smul_mem' c _ h σ q := by simp [h σ q]

theorem power_mem_symmetricStates (A : Matrix (Fin 4) (Fin 4) ℂ) {ψ : TensorSpace N}
    (hψ : ψ ∈ symmetricStates N) : power N A ψ ∈ symmetricStates N := fun σ q ↦ by
  rw [power_apply, power_apply,
    ← Equiv.sum_comp σ fun k ↦ ∑ j, A (q k) j * ψ (Function.update q k j)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have e : Function.update (q ∘ σ) k j = Function.update q (σ k) j ∘ σ := by
    funext l
    simp only [Function.comp_apply, Function.update_apply, σ.injective.eq_iff]
  rw [e, hψ σ]
  rfl

/-- A symmetric state annihilated by the operators that exchange `v` and `w` vanishes on the
configurations in which `v` occurs. -/
theorem eq_zero_of_power_single {ψ : TensorSpace N} (hψ : ψ ∈ symmetricStates N) {v w : Fin 4}
    (h : power N (Matrix.single w v 1) ψ = 0) {q : Fin N → Fin 4} {k₀ : Fin N}
    (hq : q k₀ = v) : ψ q = 0 := by
  set q' := Function.update q k₀ w with hq'
  have h1 : power N (Matrix.single w v 1) ψ q' = 0 := by rw [h]; rfl
  have h2 : ∀ k, ∑ j, Matrix.single w v (1 : ℂ) (q' k) j * ψ (Function.update q' k j) =
      if q' k = w then ψ q else 0 := fun k ↦ by
    split_ifs with hk
    · have e : Function.update q' k v = q ∘ Equiv.swap k₀ k := by
        funext l
        simp only [Function.comp_apply, Function.update_apply, hq']
        by_cases hl : l = k
        · subst hl; simp [hq]
        · by_cases hl' : l = k₀
          · subst hl'
            have hk' : q k = w := by
              simpa [hq', Function.update_apply, Ne.symm hl] using hk
            simp [hl, hk']
          · simp [hl, hl', Equiv.swap_apply_of_ne_of_ne hl' hl]
      rw [Finset.sum_eq_single v (fun j _ hj ↦ by simp [hj.symm]) (by simp),
        hk, Matrix.single_apply_same, one_mul, e, hψ]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk]
  rw [power_apply, Finset.sum_congr rfl fun k _ ↦ h2 k, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨k₀, ?_⟩))
  simp [hq']

end Power

/-! ### The restriction to an invariant subspace -/

section Restrict

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {W' : Type*}
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- Operators that an isometry `J` intertwines with a representation of the link algebra form a
representation of the link algebra. -/
theorem IsLinkAlgebra.of_isometry {L R U : Fin 3 → Module.End ℂ W} {U0 : Module.End ℂ W}
    (h : IsLinkAlgebra L R U U0) (J : W' →ₗᵢ[ℂ] W) {L' R' U' : Fin 3 → Module.End ℂ W'}
    {U0' : Module.End ℂ W'} (hL : ∀ a v, J (L' a v) = L a (J v))
    (hR : ∀ a v, J (R' a v) = R a (J v)) (hU : ∀ a v, J (U' a v) = U a (J v))
    (hU0 : ∀ v, J (U0' v) = U0 (J v)) : IsLinkAlgebra L' R' U' U0' := by
  have hs : ∀ {T : Module.End ℂ W} {T' : Module.End ℂ W'}, (∀ v, J (T' v) = T (J v)) →
      T.IsSymmetric → T'.IsSymmetric := fun hT h v w ↦ by
    rw [← J.inner_map_map, ← J.inner_map_map, hT, hT, h]
  have hc : ∀ {A B M : Module.End ℂ W} {A' B' M' : Module.End ℂ W'}, (∀ v, J (A' v) = A (J v)) →
      (∀ v, J (B' v) = B (J v)) → (∀ v, J (M' v) = M (J v)) → A * B - B * A = M →
      A' * B' - B' * A' = M' := fun hA hB hM h ↦ by
    refine LinearMap.ext fun v ↦ J.injective ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub, hA, hB, hB, hA, hM, ← h,
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  have hm : ∀ (c : ℂ) {T : Module.End ℂ W} {T' : Module.End ℂ W'}, (∀ v, J (T' v) = T (J v)) →
      ∀ v, J ((c • T') v) = (c • T) (J v) := fun c _ _ hT v ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hT]
  have ha : ∀ {S T : Module.End ℂ W} {S' T' : Module.End ℂ W'}, (∀ v, J (S' v) = S (J v)) →
      (∀ v, J (T' v) = T (J v)) → ∀ v, J ((S' + T') v) = (S + T) (J v) := fun hS hT v ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hS, hT]
  have hd : ∀ {S T : Module.End ℂ W} {S' T' : Module.End ℂ W'}, (∀ v, J (S' v) = S (J v)) →
      (∀ v, J (T' v) = T (J v)) → ∀ v, J ((S' - T') v) = (S - T) (J v) := fun hS hT v ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hS, hT]
  exact {
    left := ⟨fun a ↦ hs (hL a) (h.left.symm a), hc (hL _) (hL _) (hm _ (hL _)) h.left.comm01,
      hc (hL _) (hL _) (hm _ (hL _)) h.left.comm12, hc (hL _) (hL _) (hm _ (hL _)) h.left.comm20⟩
    right := ⟨fun a ↦ hs (hR a) (h.right.symm a), hc (hR _) (hR _) (hm _ (hR _)) h.right.comm01,
      hc (hR _) (hR _) (hm _ (hR _)) h.right.comm12,
      hc (hR _) (hR _) (hm _ (hR _)) h.right.comm20⟩
    symm_zero := hs hU0 h.symm_zero
    symm := fun a ↦ hs (hU a) (h.symm a)
    left_right := fun a b ↦ sub_eq_zero.1 (hc (M := 0) (hL a) (hR b) (by simp)
      (sub_eq_zero.2 (h.left_right a b)))
    left_zero := fun a ↦ hc (hL a) hU0 (hm _ (hU a)) (h.left_zero a)
    right_zero := fun a ↦ hc (hR a) hU0 (hm _ (hU a)) (h.right_zero a)
    left_same := fun a ↦ hc (hL a) (hU a) (hm _ hU0) (h.left_same a)
    left_next := fun a ↦ hc (hL a) (hU _) (hm _ (hU _)) (h.left_next a)
    left_prev := fun a ↦ hc (hL a) (hU _) (hm _ (hU _)) (h.left_prev a)
    right_same := fun a ↦ hc (hR a) (hU a) (hm _ hU0) (h.right_same a)
    right_next := fun a ↦ hc (hR a) (hU _) (hm _ (hU _)) (h.right_next a)
    right_prev := fun a ↦ hc (hR a) (hU _) (hm _ (hU _)) (h.right_prev a)
    zero_same := fun a ↦ hc hU0 (hU a) (hm _ (hd (hR a) (hL a))) (h.zero_same a)
    same_next := fun a ↦ hc (hU a) (hU _) (hm _ (ha (hR _) (hL _))) (h.same_next a) }

variable [FiniteDimensional ℂ W] (K : Submodule ℂ W)

/-- The coordinates of a subspace in an orthonormal basis. -/
def coordinates : EuclideanSpace ℂ (Fin (Module.finrank ℂ K)) →ₗᵢ[ℂ] W :=
  K.subtypeₗᵢ.comp (stdOrthonormalBasis ℂ K).repr.symm.toLinearIsometry

/-- An operator that preserves a subspace, in the coordinates of the subspace. -/
def inCoordinates (T : Module.End ℂ W) (hT : ∀ v ∈ K, T v ∈ K) :
    Module.End ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ K))) :=
  (stdOrthonormalBasis ℂ K).repr.toLinearEquiv.toLinearMap ∘ₗ T.restrict hT ∘ₗ
    (stdOrthonormalBasis ℂ K).repr.symm.toLinearEquiv.toLinearMap

theorem coordinates_mem (v) : coordinates K v ∈ K :=
  ((stdOrthonormalBasis ℂ K).repr.symm v).property

theorem coordinates_inCoordinates (T : Module.End ℂ W) (hT : ∀ v ∈ K, T v ∈ K) (v) :
    coordinates K (inCoordinates K T hT v) = T (coordinates K v) := by
  simp [coordinates, inCoordinates]

end Restrict

/-! ### The rishon representations -/

section Rishon

open Complex

/-- The left electric operators of the spinor representation, `σ_a/2` on the first two states. -/
def spinorL : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 1 / 2, 0, 0; 1 / 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, -I / 2, 0, 0; I / 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![1 / 2, 0, 0, 0; 0, -1 / 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

/-- The right electric operators of the spinor representation, `σ_a/2` on the last two states. -/
def spinorR : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1 / 2; 0, 0, 1 / 2, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -I / 2; 0, 0, I / 2, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, -1 / 2]]

/-- The link operators `U^a` of the spinor representation. -/
def spinorU : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, I / 2; 0, 0, I / 2, 0; 0, -I / 2, 0, 0; -I / 2, 0, 0, 0],
    !![0, 0, 0, 1 / 2; 0, 0, -1 / 2, 0; 0, -1 / 2, 0, 0; 1 / 2, 0, 0, 0],
    !![0, 0, I / 2, 0; 0, 0, 0, -I / 2; -I / 2, 0, 0, 0; 0, I / 2, 0, 0]]

/-- The link operator `U⁰` of the spinor representation. -/
def spinorU0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1 / 2, 0; 0, 0, 0, 1 / 2; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0]

private theorem power_eq {N : ℕ} {A B M : Matrix (Fin 4) (Fin 4) ℂ}
    {T : Module.End ℂ (TensorSpace N)} (h : A * B - B * A = M) (hT : power N M = T) :
    power N A * power N B - power N B * power N A = T := by
  rw [power_commutator, h, hT]

/-- Checks an identity of explicit `4 × 4` matrices entry by entry. -/
local macro "entries" : tactic => `(tactic|
  (ext i j
   fin_cases i <;> fin_cases j <;>
     simp [spinorL, spinorR, spinorU, spinorU0, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.conjTranspose_apply] <;> ring_nf <;> simp <;> ring_nf))

private theorem mLh : ∀ a, (spinorL a).IsHermitian := by
  intro a; fin_cases a <;> entries

private theorem mL01 : spinorL 0 * spinorL 1 - spinorL 1 * spinorL 0 =
    I • spinorL 2 := by
  entries

private theorem mL12 : spinorL 1 * spinorL 2 - spinorL 2 * spinorL 1 =
    I • spinorL 0 := by
  entries

private theorem mL20 : spinorL 2 * spinorL 0 - spinorL 0 * spinorL 2 =
    I • spinorL 1 := by
  entries

private theorem mRh : ∀ a, (spinorR a).IsHermitian := by
  intro a; fin_cases a <;> entries

private theorem mR01 : spinorR 0 * spinorR 1 - spinorR 1 * spinorR 0 =
    I • spinorR 2 := by
  entries

private theorem mR12 : spinorR 1 * spinorR 2 - spinorR 2 * spinorR 1 =
    I • spinorR 0 := by
  entries

private theorem mR20 : spinorR 2 * spinorR 0 - spinorR 0 * spinorR 2 =
    I • spinorR 1 := by
  entries

private theorem m0h : spinorU0.IsHermitian := by
  entries

private theorem mUh : ∀ a, (spinorU a).IsHermitian := by
  intro a; fin_cases a <;> entries

private theorem mLR : ∀ a b : Fin 3,
    spinorL a * spinorR b - spinorR b * spinorL a = 0 := by
  intro a b; fin_cases a <;> fin_cases b <;> entries

private theorem mL0 : ∀ a : Fin 3,
    spinorL a * spinorU0 - spinorU0 * spinorL a =
      -(I / 2) • spinorU a := by
  intro a; fin_cases a <;> entries

private theorem mLs : ∀ a : Fin 3,
    spinorL a * spinorU a - spinorU a * spinorL a =
      (I / 2) • spinorU0 := by
  intro a; fin_cases a <;> entries

private theorem mLn : ∀ a : Fin 3,
    spinorL a * spinorU (a + 1) - spinorU (a + 1) * spinorL a =
      (I / 2) • spinorU (a + 2) := by
  intro a; fin_cases a <;> entries

private theorem mLp : ∀ a : Fin 3,
    spinorL a * spinorU (a + 2) - spinorU (a + 2) * spinorL a =
      -(I / 2) • spinorU (a + 1) := by
  intro a; fin_cases a <;> entries

private theorem mR0 : ∀ a : Fin 3,
    spinorR a * spinorU0 - spinorU0 * spinorR a =
      (I / 2) • spinorU a := by
  intro a; fin_cases a <;> entries

private theorem mRs : ∀ a : Fin 3,
    spinorR a * spinorU a - spinorU a * spinorR a =
      -(I / 2) • spinorU0 := by
  intro a; fin_cases a <;> entries

private theorem mRn : ∀ a : Fin 3,
    spinorR a * spinorU (a + 1) - spinorU (a + 1) * spinorR a =
      (I / 2) • spinorU (a + 2) := by
  intro a; fin_cases a <;> entries

private theorem mRp : ∀ a : Fin 3,
    spinorR a * spinorU (a + 2) - spinorU (a + 2) * spinorR a =
      -(I / 2) • spinorU (a + 1) := by
  intro a; fin_cases a <;> entries

private theorem mZ : ∀ a : Fin 3,
    spinorU0 * spinorU a - spinorU a * spinorU0 =
      I • (spinorR a - spinorL a) := by
  intro a; fin_cases a <;> entries

private theorem mN : ∀ a : Fin 3,
    spinorU a * spinorU (a + 1) - spinorU (a + 1) * spinorU a =
      I • (spinorR (a + 2) + spinorL (a + 2)) := by
  intro a; fin_cases a <;> entries

/-- **The powers of the spinor representation are representations of the link algebra.** -/
theorem isLinkAlgebra_power (N : ℕ) : IsLinkAlgebra (fun a ↦ power N (spinorL a))
    (fun a ↦ power N (spinorR a)) (fun a ↦ power N (spinorU a)) (power N spinorU0) where
  left := ⟨fun a ↦ power_isSymmetric (mLh a), power_eq mL01 (map_smul _ _ _),
    power_eq mL12 (map_smul _ _ _), power_eq mL20 (map_smul _ _ _)⟩
  right := ⟨fun a ↦ power_isSymmetric (mRh a), power_eq mR01 (map_smul _ _ _),
    power_eq mR12 (map_smul _ _ _), power_eq mR20 (map_smul _ _ _)⟩
  symm_zero := power_isSymmetric m0h
  symm a := power_isSymmetric (mUh a)
  left_right a b := sub_eq_zero.1 (power_eq (mLR a b) (map_zero _))
  left_zero a := power_eq (mL0 a) (map_smul _ _ _)
  right_zero a := power_eq (mR0 a) (map_smul _ _ _)
  left_same a := power_eq (mLs a) (map_smul _ _ _)
  left_next a := power_eq (mLn a) (map_smul _ _ _)
  left_prev a := power_eq (mLp a) (map_smul _ _ _)
  right_same a := power_eq (mRs a) (map_smul _ _ _)
  right_next a := power_eq (mRn a) (map_smul _ _ _)
  right_prev a := power_eq (mRp a) (map_smul _ _ _)
  zero_same a := power_eq (mZ a) (by rw [map_smul, map_sub])
  same_next a := power_eq (mN a) (by rw [map_smul, map_add])

/-- **The representation of the link algebra with `N` bosonic rishons**: the `N`-th symmetric power
of the spinor representation, in the coordinates of an orthonormal basis. -/
def rishonRep (N : ℕ) : LinkRep (Fin (Module.finrank ℂ (symmetricStates N))) where
  L a := inCoordinates _ (power N (spinorL a)) fun _ ↦ power_mem_symmetricStates _
  R a := inCoordinates _ (power N (spinorR a)) fun _ ↦ power_mem_symmetricStates _
  U a := inCoordinates _ (power N (spinorU a)) fun _ ↦ power_mem_symmetricStates _
  U0 := inCoordinates _ (power N spinorU0) fun _ ↦ power_mem_symmetricStates _
  isLinkAlgebra := (isLinkAlgebra_power N).of_isometry (coordinates _)
    (fun _ _ ↦ coordinates_inCoordinates _ _ _ _) (fun _ _ ↦ coordinates_inCoordinates _ _ _ _)
    (fun _ _ ↦ coordinates_inCoordinates _ _ _ _) fun _ ↦ coordinates_inCoordinates _ _ _ _

/-- **With at least one rishon no state of the link is without flux.** -/
theorem hasFlux_rishonRep {N : ℕ} (hN : N ≠ 0) : (rishonRep N).HasFlux := fun v hL hR ↦ by
  set ψ := coordinates (symmetricStates N) v with hψ
  have hψS : ψ ∈ symmetricStates N := coordinates_mem _ v
  have h1 : ∀ a, power N (spinorL a) ψ = 0 := fun a ↦ by
    rw [hψ, ← coordinates_inCoordinates (symmetricStates N) _ fun _ ↦ power_mem_symmetricStates _]
    exact (congrArg _ (hL a)).trans (map_zero _)
  have h2 : ∀ a, power N (spinorR a) ψ = 0 := fun a ↦ by
    rw [hψ, ← coordinates_inCoordinates (symmetricStates N) _ fun _ ↦ power_mem_symmetricStates _]
    exact (congrArg _ (hR a)).trans (map_zero _)
  have h3 : ∀ {A B M : Matrix (Fin 4) (Fin 4) ℂ} (c : ℂ), power N A ψ = 0 → power N B ψ = 0 →
      A + c • B = M → power N M ψ = 0 := fun c hA hB h ↦ by
    rw [← h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hA, hB, smul_zero,
      add_zero]
  have hzero : ∀ q, ψ q = 0 := fun q ↦ by
    obtain ⟨k₀, x, hx⟩ : ∃ k₀ x, q k₀ = x := ⟨⟨0, Nat.pos_of_ne_zero hN⟩, _, rfl⟩
    fin_cases x
    · exact eq_zero_of_power_single hψS (w := 1)
        (h3 (-I) (h1 0) (h1 1) (by entries)) hx
    · exact eq_zero_of_power_single hψS (w := 0)
        (h3 I (h1 0) (h1 1) (by entries)) hx
    · exact eq_zero_of_power_single hψS (w := 3)
        (h3 (-I) (h2 0) (h2 1) (by entries)) hx
    · exact eq_zero_of_power_single hψS (w := 2)
        (h3 I (h2 0) (h2 1) (by entries)) hx
  have h0 : ψ = 0 := by ext q; exact hzero q
  exact (coordinates (symmetricStates N)).injective (h0.trans (map_zero _).symm)

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {P : Type*} [Fintype P] {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hD : ∀ g, (D g).det = 1) {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

/-- **Quantum links with a growing number of bosonic rishons do not have the Kogut–Susskind
limit**, for any magnetic term. The representations are the spinor representation, the adjoint
representation and the higher symmetric powers of the spinor representation. -/
theorem not_forall_tendsto_groundEnergy_rishonRep [Nonempty E]
    (B : ∀ N : ℕ, Module.End ℂ
      (LatticeSpace fun _ : E ↦ Fin (Module.finrank ℂ (symmetricStates (N + 1)))))
    {K : ∀ N : ℕ, Submodule ℂ
      (LatticeSpace fun _ : E ↦ Fin (Module.finrank ℂ (symmetricStates (N + 1))))}
    (hK : ∀ N, K N ≠ ⊥) :
    ¬∀ g : ℝ, 0 < g → Tendsto (fun N ↦ groundEnergy
      (quantumLinkHamiltonian (fun _ : E ↦ rishonRep (N + 1)) (B N) g) (K N)) atTop
        (𝓝 (kogutSusskindEnergy hD plaq g)) :=
  not_forall_tendsto_groundEnergy hD plaq (fun N (_ : E) ↦ rishonRep (N + 1))
    (fun N _ ↦ hasFlux_rishonRep N.succ_ne_zero) B hK

end Rishon

end LGT.QuantumLinkSU2
