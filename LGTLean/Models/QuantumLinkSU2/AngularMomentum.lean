/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.NoncommRing

/-!
# The gap of the square of an angular momentum

Let `L₁, L₂, L₃` be symmetric operators on a finite-dimensional complex inner product space with
`[L₁, L₂] = i L₃` and its cyclic permutations. An eigenvalue of `L² = ∑ L_a²` is zero or at least
`3/4` (`LGT.QuantumLinkSU2.IsAngularMomentum.casimir_eq_zero_or_le`): the spin is zero or at least
one half. The proof uses two steps down from a vector of highest weight and no classification of the
representations.
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumLinkSU2

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Symmetric operators with the commutation relations of an angular momentum. -/
structure IsAngularMomentum (L : Fin 3 → Module.End ℂ W) : Prop where
  symm : ∀ a, (L a).IsSymmetric
  comm01 : L 0 * L 1 - L 1 * L 0 = Complex.I • L 2
  comm12 : L 1 * L 2 - L 2 * L 1 = Complex.I • L 0
  comm20 : L 2 * L 0 - L 0 * L 2 = Complex.I • L 1

/-- The square of an angular momentum. -/
def casimir (L : Fin 3 → Module.End ℂ W) : Module.End ℂ W := L 0 * L 0 + L 1 * L 1 + L 2 * L 2

namespace IsAngularMomentum

variable {L : Fin 3 → Module.End ℂ W} (h : IsAngularMomentum L)
include h

theorem inner_casimir (v : W) :
    ⟪v, casimir L v⟫_ℂ = ((‖L 0 v‖ ^ 2 + ‖L 1 v‖ ^ 2 + ‖L 2 v‖ ^ 2 : ℝ) : ℂ) := by
  have e : ∀ a, ⟪v, (L a * L a) v⟫_ℂ = ((‖L a v‖ ^ 2 : ℝ) : ℂ) := fun a ↦ by
    rw [mul_apply_eq_comp, ← h.symm a v (L a v), inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [casimir, LinearMap.add_apply, inner_add_right, e]
  push_cast; ring

theorem casimir_isSymmetric : (casimir L).IsSymmetric := fun v u ↦ by
  have e : ∀ a, ⟪(L a * L a) v, u⟫_ℂ = ⟪v, (L a * L a) u⟫_ℂ := fun a ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h.symm a, h.symm a]
  simp only [casimir, LinearMap.add_apply, inner_add_left, inner_add_right, e]

/-- A vector on which the square vanishes is invariant. -/
theorem apply_eq_zero_of_casimir {v : W} (hv : casimir L v = 0) (a : Fin 3) : L a v = 0 := by
  have h1 := h.inner_casimir v
  rw [hv, inner_zero_right] at h1
  have h2 : ‖L 0 v‖ ^ 2 + ‖L 1 v‖ ^ 2 + ‖L 2 v‖ ^ 2 = 0 := by exact_mod_cast h1.symm
  have h0 : ‖L a v‖ ^ 2 = 0 := by
    have p0 := sq_nonneg ‖L 0 v‖; have p1 := sq_nonneg ‖L 1 v‖; have p2 := sq_nonneg ‖L 2 v‖
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem r10 : L 1 * L 0 = L 0 * L 1 - Complex.I • L 2 := by rw [← h.comm01]; abel
theorem r21 : L 2 * L 1 = L 1 * L 2 - Complex.I • L 0 := by rw [← h.comm12]; abel
theorem r20 : L 2 * L 0 = L 0 * L 2 + Complex.I • L 1 := by rw [← h.comm20]; abel

theorem r10' (x : Module.End ℂ W) : L 1 * (L 0 * x) = L 0 * (L 1 * x) - Complex.I • (L 2 * x) := by
  rw [← mul_assoc, h.r10, sub_mul, mul_assoc, smul_mul_assoc]
theorem r21' (x : Module.End ℂ W) : L 2 * (L 1 * x) = L 1 * (L 2 * x) - Complex.I • (L 0 * x) := by
  rw [← mul_assoc, h.r21, sub_mul, mul_assoc, smul_mul_assoc]
theorem r20' (x : Module.End ℂ W) : L 2 * (L 0 * x) = L 0 * (L 2 * x) + Complex.I • (L 1 * x) := by
  rw [← mul_assoc, h.r20, add_mul, mul_assoc, smul_mul_assoc]

/-- The square commutes with the components. -/
theorem casimir_mul (a : Fin 3) : casimir L * L a = L a * casimir L := by
  fin_cases a <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, casimir, add_mul, mul_add, mul_assoc,
      h.r10, h.r21, h.r20, h.r10', h.r21', h.r20', mul_sub, mul_smul_comm]
    module

omit h in
/-- The lowering operator. -/
def lower (L : Fin 3 → Module.End ℂ W) : Module.End ℂ W := L 0 - Complex.I • L 1

omit h in
/-- The raising operator. -/
def raise (L : Fin 3 → Module.End ℂ W) : Module.End ℂ W := L 0 + Complex.I • L 1

theorem inner_raise (v u : W) : ⟪raise L v, u⟫_ℂ = ⟪v, lower L u⟫_ℂ := by
  simp only [raise, lower, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, h.symm _ v u,
    Complex.conj_I]
  ring

theorem raise_mul_lower : raise L * lower L = casimir L - L 2 * L 2 + L 2 := by
  simp only [raise, lower, casimir, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.r10,
    smul_sub, smul_smul, Complex.I_mul_I]
  match_scalars <;> ring_nf
  simp

theorem lower_mul_raise : lower L * raise L = casimir L - L 2 * L 2 - L 2 := by
  simp only [raise, lower, casimir, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.r10,
    smul_sub, smul_smul, Complex.I_mul_I]
  module

theorem mul_raise : L 2 * raise L = raise L * L 2 + raise L := by
  simp only [raise, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.r20, h.r21, smul_sub,
    smul_smul, Complex.I_mul_I]
  module

theorem mul_lower : L 2 * lower L = lower L * L 2 - lower L := by
  simp only [lower, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.r20, h.r21, smul_sub,
    smul_smul, Complex.I_mul_I]
  module

theorem casimir_mul_lower : casimir L * lower L = lower L * casimir L := by
  rw [lower, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h.casimir_mul, h.casimir_mul]

theorem casimir_mul_raise : casimir L * raise L = raise L * casimir L := by
  rw [raise, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.casimir_mul, h.casimir_mul]

/-- The norm of a lowered weight vector. -/
theorem norm_lower_sq {v : W} {l m : ℝ} (h1 : casimir L v = (l : ℂ) • v)
    (h2 : L 2 v = (m : ℂ) • v) : ‖lower L v‖ ^ 2 = (l - m ^ 2 + m) * ‖v‖ ^ 2 := by
  have e : (raise L * lower L) v = ((l - m ^ 2 + m : ℝ) : ℂ) • v := by
    rw [h.raise_mul_lower]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, h1, h2, map_smul,
      smul_smul]
    push_cast; module
  have e2 : ⟪lower L v, lower L v⟫_ℂ = ((l - m ^ 2 + m : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
    rw [← h.inner_raise, ← mul_apply_eq_comp, e, inner_smul_left, Complex.conj_ofReal]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e2
  simp only [Complex.coe_algebraMap] at e2
  exact_mod_cast e2

variable [FiniteDimensional ℂ W]

/-- A weight vector in every eigenspace of the square. -/
theorem exists_weight {l : ℝ} {v : W} (hv : v ≠ 0) (h1 : casimir L v = (l : ℂ) • v) :
    ∃ (m : ℝ) (u : W), u ≠ 0 ∧ casimir L u = (l : ℂ) • u ∧ L 2 u = (m : ℂ) • u := by
  let F := Module.End.eigenspace (casimir L) (l : ℂ)
  have hF : ∀ x ∈ F, L 2 x ∈ F := fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← mul_apply_eq_comp, h.casimir_mul, mul_apply_eq_comp, hx, map_smul]
  have : Nontrivial F := ⟨⟨⟨v, Module.End.mem_eigenspace_iff.2 h1⟩, 0, fun h0 ↦
    hv (congrArg Subtype.val h0)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((L 2).restrict hF)
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have hu0 : (u : W) ≠ 0 := fun h0 ↦ hu.2 (Subtype.ext h0)
  have hu1 : L 2 u = c • (u : W) := congrArg Subtype.val hu.apply_eq_smul
  have hreal : (starRingEnd ℂ) c = c :=
    (h.symm 2).conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hu1, hu0⟩))
  obtain ⟨m, rfl⟩ := Complex.conj_eq_iff_real.1 hreal
  exact ⟨m, u, hu0, Module.End.mem_eigenspace_iff.1 u.property, hu1⟩

/-- **The gap of the square of an angular momentum**: an eigenvalue is zero or at least `3/4`. -/
theorem casimir_eq_zero_or_le {l : ℝ} {v : W} (hv : v ≠ 0) (h1 : casimir L v = (l : ℂ) • v) :
    l = 0 ∨ 3 / 4 ≤ l := by
  -- a vector of highest weight
  let S : Set ℝ := {m | ∃ u : W, u ≠ 0 ∧ casimir L u = (l : ℂ) • u ∧ L 2 u = (m : ℂ) • u}
  have hne : S.Nonempty := by
    obtain ⟨m, u, hu⟩ := h.exists_weight hv h1; exact ⟨m, u, hu⟩
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun m : ℝ ↦ (m : ℂ))
      ((Module.End.finite_hasEigenvalue (L 2)).subset ?_) Complex.ofReal_injective.injOn
    rintro _ ⟨m, ⟨u, hu0, -, hu⟩, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hu, hu0⟩)
  obtain ⟨m, ⟨u, hu0, hu1, hu2⟩, hmax⟩ := Set.exists_max_image S id hfin hne
  have hraise : raise L u = 0 := by
    by_contra hr
    have h3 : m + 1 ∈ S := ⟨raise L u, hr, by
      rw [← mul_apply_eq_comp, h.casimir_mul_raise, mul_apply_eq_comp, hu1, map_smul], by
      rw [← mul_apply_eq_comp, h.mul_raise, LinearMap.add_apply, mul_apply_eq_comp, hu2,
        map_smul]
      push_cast; module⟩
    have := hmax _ h3
    simp only [id] at this
    linarith
  have hl : l = m ^ 2 + m := by
    have e : (lower L * raise L) u = ((l - m ^ 2 - m : ℝ) : ℂ) • u := by
      rw [h.lower_mul_raise]
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hu1, hu2, map_smul, smul_smul]
      push_cast; module
    rw [mul_apply_eq_comp, hraise, map_zero] at e
    have h4 : ((l - m ^ 2 - m : ℝ) : ℂ) = 0 := (smul_eq_zero.1 e.symm).resolve_right hu0
    have h5 : l - m ^ 2 - m = 0 := by exact_mod_cast h4
    linarith
  have hu : 0 < ‖u‖ ^ 2 := by positivity
  have h6 := h.norm_lower_sq hu1 hu2
  have h7 : 0 ≤ m := by
    have h8 : 0 ≤ (l - m ^ 2 + m) * ‖u‖ ^ 2 := h6 ▸ sq_nonneg _
    have := nonneg_of_mul_nonneg_left h8 hu
    linarith
  rcases h7.eq_or_lt with h0 | h0
  · left; rw [hl, ← h0]; ring
  · right
    have hw : lower L u ≠ 0 := fun h8 ↦ by
      rw [h8, norm_zero] at h6
      have : 0 < (l - m ^ 2 + m) * ‖u‖ ^ 2 := mul_pos (by linarith) hu
      linarith
    have h9 := h.norm_lower_sq (v := lower L u) (l := l) (m := m - 1)
      (by rw [← mul_apply_eq_comp, h.casimir_mul_lower, mul_apply_eq_comp, hu1, map_smul])
      (by
        rw [← mul_apply_eq_comp, h.mul_lower, LinearMap.sub_apply, mul_apply_eq_comp, hu2,
          map_smul]
        push_cast; module)
    have hp : 0 < ‖lower L u‖ ^ 2 := by positivity
    have h10 : 0 ≤ (l - (m - 1) ^ 2 + (m - 1)) * ‖lower L u‖ ^ 2 := h9 ▸ sq_nonneg _
    have h11 := nonneg_of_mul_nonneg_left h10 hp
    nlinarith

end IsAngularMomentum

end LGT.QuantumLinkSU2
